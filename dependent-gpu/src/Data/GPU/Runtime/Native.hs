{-# LANGUAGE CPP #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ForeignFunctionInterface #-}
{-# LANGUAGE GADTs #-}

{- | Optional native compute imperative shell over @wgpu-native@, CUDA, and x86-64 AVX-512.

Enable native backends via Cabal flags @-f+wgpu@, @-f+cuda@, and/or @-f+avx512@.
When all flags are disabled (the default), this module still compiles with zero
C, Vulkan, CUDA, or OpenMP dependencies so Haddock and WebAssembly builds work cleanly.
-}
module Data.GPU.Runtime.Native (
    Backend (..),
    supportedBackends,
    GpuCtx,
    DVec (..),
    dVecLength,
    dVecFromList,
    dVecToList,
    withGpuCtx,
    runVecAdd,
    runSaxpy,
    runReduceSum,
    runAtomicCount,
    INetRunResult (..),
    runINetGPU,
    INetProg,
    INetRootResult (..),
    withINetProg,
    execINetRoots,
    DeltaVMProg,
    DeltaVMRunResult (..),
    withDeltaVMProg,
    execDeltaVMBatch,
    execDeltaVMBatchRaw,
    execDeltaVMBatchPtr,
) where

import Data.GPU.DeltaVM (DeltaVMState (..), DeltaVMWeights (..))
import Data.GPU.INet.Bridge (FlatINet (..))
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)
import Foreign.Ptr (Ptr)
import GHC.List (List)

#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
import Control.Exception (bracket)
import Data.GPU.DeltaVM (packDeltaVMBatch, unpackDeltaVMBatch)
import Data.GPU.INet.Bridge (epNone, tagFree)
import Data.GPU.Kernel.Dependent (
    BufferCtx,
    KernelSpec (..),
    atomicCountKernel,
    deltaLoopedVMKernel,
    inetGatherRootsKernel,
    inetLinkDiscoverKernel,
    inetRewriteKernel,
    inetStepPrepKernel,
    reduceSumKernel,
    saxpyKernel,
    vecAddKernel,
 )
#ifdef DEPENDENT_GPU_WGPU
import Data.GPU.Kernel.Dependent (inetSmallLoopKernel)
#endif
#ifdef DEPENDENT_GPU_CUDA
import Data.GPU.Kernel.Dependent (inetCoopLoopKernel)
#endif
import Data.Word (Word64)
import Foreign.C.String (CString, peekCString, withCString)
import Foreign.C.Types (CDouble (..), CInt (..), CSize (..))
import Foreign.Marshal.Alloc (alloca, allocaBytes)
import Foreign.Marshal.Array (peekArray, pokeArray, withArray)
import Foreign.Ptr (castPtr, nullPtr)
import Foreign.Storable (Storable, peek, sizeOf)
#endif

#ifdef DEPENDENT_GPU_WGPU
import Data.GPU.Emit.WGSL (emitWGSL)
#endif

#ifdef DEPENDENT_GPU_CUDA
import Data.GPU.Emit.CUDA (emitCUDA, emitDeltaVMWarpCUDA)
#endif

#ifdef DEPENDENT_GPU_AVX512
import Data.GPU.Emit.AVX512 (emitAVX512, emitDeltaVMAVX512)
#endif

-- | Native compute backend selected at runtime for the same pure @KernelSpec@.
data Backend = BackendWGSL | BackendCUDA | BackendAVX512
    deriving (Eq, Show)

-- | Backends compiled into this build via Cabal flags @wgpu@, @cuda@, and @avx512@.
supportedBackends :: List Backend
supportedBackends = wgpuBackendList ++ cudaBackendList ++ avx512BackendList

wgpuBackendList :: List Backend
#ifdef DEPENDENT_GPU_WGPU
wgpuBackendList = [BackendWGSL]
#else
wgpuBackendList = []
#endif

cudaBackendList :: List Backend
#ifdef DEPENDENT_GPU_CUDA
cudaBackendList = [BackendCUDA]
#else
cudaBackendList = []
#endif

avx512BackendList :: List Backend
#ifdef DEPENDENT_GPU_AVX512
avx512BackendList = [BackendAVX512]
#else
avx512BackendList = []
#endif

#ifdef DEPENDENT_GPU_WGPU
data WgpuCtx
data WgpuINetProg
data WgpuDeltaVMProg
#endif

#ifdef DEPENDENT_GPU_CUDA
data CudaCtx
data CudaINetProg
data CudaDeltaVMProg
#endif

#ifdef DEPENDENT_GPU_AVX512
data AvxCtx
data AvxINetProg
data AvxDeltaVMProg
#endif

-- | Active native compute handle tagged with its execution backend.
#if !defined(DEPENDENT_GPU_WGPU) && !defined(DEPENDENT_GPU_CUDA) && !defined(DEPENDENT_GPU_AVX512)
data GpuCtx

-- | Compiled reusable Interaction Calculus program handle.
data INetProg

-- | Compiled reusable DeltaNet Looped Transformer VM program handle.
data DeltaVMProg
#else
data GpuCtx
    = CtxDisabled
#ifdef DEPENDENT_GPU_WGPU
    | CtxWGSL (Ptr WgpuCtx)
#endif
#ifdef DEPENDENT_GPU_CUDA
    | CtxCUDA (Ptr CudaCtx)
#endif
#ifdef DEPENDENT_GPU_AVX512
    | CtxAVX512 (Ptr AvxCtx)
#endif

-- | Compiled reusable Interaction Calculus program handle.
data INetProg
    = ProgDisabled
#ifdef DEPENDENT_GPU_WGPU
    | ProgWGSL (Ptr WgpuINetProg)
#endif
#ifdef DEPENDENT_GPU_CUDA
    | ProgCUDA (Ptr CudaINetProg)
#endif
#ifdef DEPENDENT_GPU_AVX512
    | ProgAVX512 (Ptr AvxINetProg)
#endif

-- | Compiled reusable DeltaNet Looped Transformer VM program handle.
data DeltaVMProg
    = DvmDisabled
#ifdef DEPENDENT_GPU_WGPU
    | DvmWGSL (Ptr WgpuDeltaVMProg)
#endif
#ifdef DEPENDENT_GPU_CUDA
    | DvmCUDA (Ptr CudaDeltaVMProg)
#endif
#ifdef DEPENDENT_GPU_AVX512
    | DvmAVX512 (Ptr AvxDeltaVMProg)
#endif
#endif

-- | Length-indexed host buffer handle enforcing static shape agreement.
newtype DVec (n :: Nat) a = UnsafeDVec {unDVec :: List a}

-- | Runtime element count of a @DVec@.
dVecLength :: forall {n :: Nat} a. DVec n a -> Int
dVecLength (UnsafeDVec xs) = length xs

-- | Construct a length-indexed buffer from a host list.
dVecFromList :: forall {n :: Nat} a. List a -> DVec n a
dVecFromList = UnsafeDVec

-- | Extract the host list from a length-indexed buffer.
dVecToList :: forall {n :: Nat} a. DVec n a -> List a
dVecToList = unDVec

-- | Result of multi-superstep GPU Lafont Interaction Combinator reduction.
data INetRunResult = INetRunResult
    { irTags :: List Word32
    , irPorts :: List Word32
    , irFinalCells :: Int
    , irSupersteps :: Int
    , irInteractions :: Int
    , irReduceMs :: Double
    }
    deriving (Eq, Show)

-- | Result of reusable-arena GPU reduction returning only root tags and 32-bit payloads.
data INetRootResult = INetRootResult
    { irrRootTags :: List Word32
    , irrRootVals :: List Word32
    , irrFinalCells :: Int
    , irrSupersteps :: Int
    , irrInteractions :: Int
    , irrGpuMs :: Double
    , irrE2EMs :: Double
    }
    deriving (Eq, Show)

-- | Result of batched GPU @DeltaLoopedTP@ execution.
data DeltaVMRunResult = DeltaVMRunResult
    { dvrStates :: List DeltaVMState
    , dvrGpuMs :: Double
    , dvrE2EMs :: Double
    }
    deriving (Eq, Show)

#ifdef DEPENDENT_GPU_WGPU
foreign import ccall safe "wgpu_ctx_create"
    c_wgpu_ctx_create :: CString -> CSize -> IO (Ptr WgpuCtx)

foreign import ccall safe "wgpu_ctx_destroy"
    c_wgpu_ctx_destroy :: Ptr WgpuCtx -> IO ()

foreign import ccall safe "wgpu_run_compute"
    c_wgpu_run_compute ::
        Ptr WgpuCtx ->
        CString ->
        CString ->
        Word32 ->
        Word32 ->
        Ptr (Ptr ()) ->
        Ptr Word64 ->
        Ptr Word32 ->
        Word32 ->
        Ptr () ->
        Ptr CDouble ->
        IO CInt

foreign import ccall safe "wgpu_run_inet"
    c_wgpu_run_inet ::
        Ptr WgpuCtx ->
        CString ->
        CString ->
        CString ->
        CString ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr CDouble ->
        IO CInt

foreign import ccall safe "wgpu_inet_compile"
    c_wgpu_inet_compile :: Ptr WgpuCtx -> CString -> CString -> CString -> CString -> CString -> Ptr CDouble -> IO (Ptr WgpuINetProg)

foreign import ccall safe "wgpu_inet_destroy"
    c_wgpu_inet_destroy :: Ptr WgpuINetProg -> IO ()

foreign import ccall safe "wgpu_inet_exec_roots"
    c_wgpu_inet_exec_roots ::
        Ptr WgpuINetProg ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr CDouble ->
        Ptr CDouble ->
        IO CInt

foreign import ccall safe "wgpu_dvm_compile"
    c_wgpu_dvm_compile :: Ptr WgpuCtx -> CString -> CString -> Ptr CDouble -> IO (Ptr WgpuDeltaVMProg)

foreign import ccall safe "wgpu_dvm_destroy"
    c_wgpu_dvm_destroy :: Ptr WgpuDeltaVMProg -> IO ()

foreign import ccall safe "wgpu_dvm_exec"
    c_wgpu_dvm_exec ::
        Ptr WgpuDeltaVMProg ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr CDouble ->
        Ptr CDouble ->
        IO CInt
#endif

#ifdef DEPENDENT_GPU_CUDA
foreign import ccall safe "cuda_ctx_create"
    c_cuda_ctx_create :: CString -> CSize -> IO (Ptr CudaCtx)

foreign import ccall safe "cuda_ctx_destroy"
    c_cuda_ctx_destroy :: Ptr CudaCtx -> IO ()

foreign import ccall safe "cuda_run_compute"
    c_cuda_run_compute ::
        Ptr CudaCtx ->
        CString ->
        CString ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr (Ptr ()) ->
        Ptr Word64 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr () ->
        Ptr CDouble ->
        IO CInt

foreign import ccall safe "cuda_run_inet"
    c_cuda_run_inet ::
        Ptr CudaCtx ->
        CString ->
        CString ->
        CString ->
        CString ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr CDouble ->
        IO CInt

foreign import ccall safe "cuda_inet_compile"
    c_cuda_inet_compile :: Ptr CudaCtx -> CString -> CString -> CString -> CString -> CString -> Ptr CDouble -> IO (Ptr CudaINetProg)

foreign import ccall safe "cuda_inet_destroy"
    c_cuda_inet_destroy :: Ptr CudaINetProg -> IO ()

foreign import ccall safe "cuda_inet_exec_roots"
    c_cuda_inet_exec_roots ::
        Ptr CudaINetProg ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr CDouble ->
        Ptr CDouble ->
        IO CInt

foreign import ccall safe "cuda_dvm_compile"
    c_cuda_dvm_compile :: Ptr CudaCtx -> CString -> CString -> Ptr CDouble -> IO (Ptr CudaDeltaVMProg)

foreign import ccall safe "cuda_dvm_destroy"
    c_cuda_dvm_destroy :: Ptr CudaDeltaVMProg -> IO ()

foreign import ccall safe "cuda_dvm_exec"
    c_cuda_dvm_exec ::
        Ptr CudaDeltaVMProg ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr CDouble ->
        Ptr CDouble ->
        IO CInt
#endif

#ifdef DEPENDENT_GPU_AVX512
foreign import ccall safe "avx_ctx_create"
    c_avx_ctx_create :: CString -> CSize -> IO (Ptr AvxCtx)

foreign import ccall safe "avx_ctx_destroy"
    c_avx_ctx_destroy :: Ptr AvxCtx -> IO ()

foreign import ccall safe "avx_run_compute"
    c_avx_run_compute ::
        Ptr AvxCtx ->
        CString ->
        CString ->
        Word32 ->
        Word32 ->
        Ptr (Ptr ()) ->
        Ptr Word64 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr () ->
        Ptr CDouble ->
        IO CInt

foreign import ccall safe "avx_run_inet"
    c_avx_run_inet ::
        Ptr AvxCtx ->
        CString ->
        CString ->
        CString ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr CDouble ->
        IO CInt

foreign import ccall safe "avx_inet_compile"
    c_avx_inet_compile :: Ptr AvxCtx -> CString -> CString -> CString -> CString -> Ptr CDouble -> IO (Ptr AvxINetProg)

foreign import ccall safe "avx_inet_destroy"
    c_avx_inet_destroy :: Ptr AvxINetProg -> IO ()

foreign import ccall safe "avx_inet_exec_roots"
    c_avx_inet_exec_roots ::
        Ptr AvxINetProg ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr CDouble ->
        Ptr CDouble ->
        IO CInt

foreign import ccall safe "avx_dvm_compile"
    c_avx_dvm_compile :: Ptr AvxCtx -> CString -> CString -> Ptr CDouble -> IO (Ptr AvxDeltaVMProg)

foreign import ccall safe "avx_dvm_destroy"
    c_avx_dvm_destroy :: Ptr AvxDeltaVMProg -> IO ()

foreign import ccall safe "avx_dvm_exec"
    c_avx_dvm_exec ::
        Ptr AvxDeltaVMProg ->
        Word32 ->
        Word32 ->
        Word32 ->
        Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr Word32 ->
        Word32 ->
        Ptr CDouble ->
        Ptr CDouble ->
        IO CInt
#endif

withWgpuCtx :: (GpuCtx -> String -> IO a) -> IO a
#ifdef DEPENDENT_GPU_WGPU
withWgpuCtx action =
    allocaBytes 512 $ \infoBuf ->
        bracket
            ( do
                p <- c_wgpu_ctx_create infoBuf 512
                if p == nullPtr
                    then error "wgpu_ctx_create failed: no Vulkan/WebGPU adapter available"
                    else do
                        info <- peekCString infoBuf
                        pure (p, info)
            )
            (\(p, _) -> c_wgpu_ctx_destroy p)
            (\(p, info) -> action (CtxWGSL p) info)
#else
withWgpuCtx _ = error "dependent-gpu was built without -f+wgpu (BackendWGSL disabled)"
#endif

withCudaCtx :: (GpuCtx -> String -> IO a) -> IO a
#ifdef DEPENDENT_GPU_CUDA
withCudaCtx action =
    allocaBytes 512 $ \infoBuf ->
        bracket
            ( do
                p <- c_cuda_ctx_create infoBuf 512
                if p == nullPtr
                    then error "cuda_ctx_create failed: libcuda.so.1 unavailable"
                    else do
                        info <- peekCString infoBuf
                        pure (p, info)
            )
            (\(p, _) -> c_cuda_ctx_destroy p)
            (\(p, info) -> action (CtxCUDA p) info)
#else
withCudaCtx _ = error "dependent-gpu was built without -f+cuda (BackendCUDA disabled)"
#endif

withAvx512Ctx :: (GpuCtx -> String -> IO a) -> IO a
#ifdef DEPENDENT_GPU_AVX512
withAvx512Ctx action =
    allocaBytes 512 $ \infoBuf ->
        bracket
            ( do
                p <- c_avx_ctx_create infoBuf 512
                if p == nullPtr
                    then error "avx_ctx_create failed"
                    else do
                        info <- peekCString infoBuf
                        pure (p, info)
            )
            (\(p, _) -> c_avx_ctx_destroy p)
            (\(p, info) -> action (CtxAVX512 p) info)
#else
withAvx512Ctx _ = error "dependent-gpu was built without -f+avx512 (BackendAVX512 disabled)"
#endif

-- | Acquire a native compute context for the chosen backend and report adapter info.
withGpuCtx :: Backend -> (GpuCtx -> String -> IO a) -> IO a
withGpuCtx BackendWGSL = withWgpuCtx
withGpuCtx BackendCUDA = withCudaCtx
withGpuCtx BackendAVX512 = withAvx512Ctx

#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
natToInt :: Nat -> Int
natToInt Zero = 0
natToInt (Succ n) = 1 + natToInt n

runComputeRaw ::
    forall {wg :: Nat} {k :: Nat} {ctx :: BufferCtx k}.
    GpuCtx ->
    KernelSpec wg k ctx ->
    CString ->
    Word32 ->
    Word32 ->
    Word32 ->
    Ptr (Ptr ()) ->
    Ptr Word64 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Word32 ->
    Ptr () ->
    Ptr CDouble ->
    IO CInt
runComputeRaw CtxDisabled _ _ _ _ _ _ _ _ _ _ _ _ = error "backend disabled"
#ifdef DEPENDENT_GPU_WGPU
runComputeRaw (CtxWGSL pCtx) spec cEntry workgroups _wgSize numBufs pInPtrs pSizes _pElems pRw outIdx pOut pMs =
    withCString (emitWGSL spec) $ \cWgsl ->
        c_wgpu_run_compute pCtx cWgsl cEntry workgroups numBufs pInPtrs pSizes pRw outIdx pOut pMs
#endif
#ifdef DEPENDENT_GPU_CUDA
runComputeRaw (CtxCUDA pCtx) spec cEntry workgroups wgSize numBufs pInPtrs pSizes pElems pRw outIdx pOut pMs =
    withCString (emitCUDA spec) $ \cCuda ->
        c_cuda_run_compute pCtx cCuda cEntry workgroups wgSize numBufs pInPtrs pSizes pElems pRw outIdx pOut pMs
#endif
#ifdef DEPENDENT_GPU_AVX512
runComputeRaw (CtxAVX512 pCtx) spec cEntry workgroups _wgSize numBufs pInPtrs pSizes pElems pRw outIdx pOut pMs =
    withCString (emitAVX512 spec) $ \cAvx ->
        c_avx_run_compute pCtx cAvx cEntry workgroups numBufs pInPtrs pSizes pElems pRw outIdx pOut pMs
#endif

dispatchKernel ::
    forall {wg :: Nat} {k :: Nat} {ctx :: BufferCtx k} a.
    Storable a =>
    GpuCtx ->
    KernelSpec wg k ctx ->
    Int ->
    Int ->
    List (Ptr ()) ->
    List Word64 ->
    List Word32 ->
    List Word32 ->
    Int ->
    Int ->
    IO (List a, Double)
dispatchKernel ctx spec wgSize workgroups inPtrs byteSizes elemCounts rwFlags outIdx outElems = do
    let entry = kernelEntry spec
        numBufs = fromIntegral (length inPtrs) :: Word32
        outElemBytes = sizeOf (error "proxy" :: a)
    withCString entry $ \cEntry ->
        allocaBytes (outElems * outElemBytes) $ \pOut ->
            withArray inPtrs $ \pInPtrs ->
                withArray byteSizes $ \pSizes ->
                    withArray elemCounts $ \pElems ->
                        withArray rwFlags $ \pRw ->
                            alloca $ \pMs -> do
                                rc <-
                                    runComputeRaw
                                        ctx
                                        spec
                                        cEntry
                                        (fromIntegral workgroups)
                                        (fromIntegral wgSize)
                                        numBufs
                                        pInPtrs
                                        pSizes
                                        pElems
                                        pRw
                                        (fromIntegral outIdx)
                                        (castPtr pOut)
                                        pMs
                                if rc /= 0
                                    then error ("GPU dispatch failed with code " ++ show rc)
                                    else do
                                        out <- peekArray outElems pOut
                                        CDouble ms <- peek pMs
                                        pure (out, ms)

runBinaryKernel ::
    forall {wg :: Nat} {k :: Nat} {ctx :: BufferCtx k} a.
    Storable a =>
    GpuCtx ->
    KernelSpec wg k ctx ->
    Int ->
    Int ->
    List a ->
    List a ->
    IO (List a, Double)
runBinaryKernel ctx spec wgSize workgroups xs ys = do
    let n = length xs
        elemBytes = sizeOf (error "proxy" :: a)
        byteLen = fromIntegral (n * elemBytes) :: Word64
        nU32 = fromIntegral n :: Word32
    withArray xs $ \pX ->
        withArray ys $ \pY ->
            dispatchKernel
                ctx
                spec
                wgSize
                workgroups
                [castPtr pX, castPtr pY, nullPtr]
                [byteLen, byteLen, byteLen]
                [nU32, nU32, nU32]
                [0, 0, 1]
                2
                n

runINetRaw ::
    GpuCtx ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr CDouble ->
    IO CInt
runINetRaw CtxDisabled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = error "backend disabled"
#ifdef DEPENDENT_GPU_WGPU
runINetRaw (CtxWGSL pCtx) maxCells bookEnd initCells maxPairs initActive maxAlloc maxSteps pTags pPorts pAct pSc scLen pFC pSt pIn pMs =
    withCString (emitWGSL inetStepPrepKernel) $ \cPr ->
        withCString (emitWGSL inetRewriteKernel) $ \cRw ->
            withCString (emitWGSL inetLinkDiscoverKernel) $ \cLk ->
                withCString (emitWGSL inetSmallLoopKernel) $ \cLp ->
                    c_wgpu_run_inet pCtx cPr cRw cLk cLp maxCells bookEnd initCells maxPairs initActive maxAlloc maxSteps pTags pPorts pAct pSc scLen pFC pSt pIn pMs
#endif
#ifdef DEPENDENT_GPU_CUDA
runINetRaw (CtxCUDA pCtx) maxCells bookEnd initCells maxPairs initActive maxAlloc maxSteps pTags pPorts pAct pSc scLen pFC pSt pIn pMs =
    withCString (emitCUDA inetStepPrepKernel) $ \cPr ->
        withCString (emitCUDA inetRewriteKernel) $ \cRw ->
            withCString (emitCUDA inetLinkDiscoverKernel) $ \cLk ->
                withCString (emitCUDA inetCoopLoopKernel) $ \cLp ->
                    c_cuda_run_inet pCtx cPr cRw cLk cLp maxCells bookEnd initCells maxPairs initActive maxAlloc maxSteps pTags pPorts pAct pSc scLen pFC pSt pIn pMs
#endif
#ifdef DEPENDENT_GPU_AVX512
runINetRaw (CtxAVX512 pCtx) maxCells bookEnd initCells maxPairs initActive maxAlloc maxSteps pTags pPorts pAct pSc scLen pFC pSt pIn pMs =
    withCString (emitAVX512 inetStepPrepKernel) $ \cPr ->
        withCString (emitAVX512 inetRewriteKernel) $ \cRw ->
            withCString (emitAVX512 inetLinkDiscoverKernel) $ \cLk ->
                c_avx_run_inet pCtx cPr cRw cLk maxCells bookEnd initCells maxPairs initActive maxAlloc maxSteps pTags pPorts pAct pSc scLen pFC pSt pIn pMs
#endif

compileINetRaw :: GpuCtx -> IO (INetProg, Double)
compileINetRaw CtxDisabled = error "backend disabled"
#ifdef DEPENDENT_GPU_WGPU
compileINetRaw (CtxWGSL pCtx) =
    alloca $ \pMs ->
        withCString (emitWGSL inetStepPrepKernel) $ \cPr ->
            withCString (emitWGSL inetRewriteKernel) $ \cRw ->
                withCString (emitWGSL inetLinkDiscoverKernel) $ \cLk ->
                    withCString (emitWGSL inetSmallLoopKernel) $ \cLp ->
                        withCString (emitWGSL inetGatherRootsKernel) $ \cGt -> do
                            p <- c_wgpu_inet_compile pCtx cPr cRw cLk cLp cGt pMs
                            if p == nullPtr
                                then error "wgpu_inet_compile failed"
                                else do
                                    CDouble ms <- peek pMs
                                    pure (ProgWGSL p, ms)
#endif
#ifdef DEPENDENT_GPU_CUDA
compileINetRaw (CtxCUDA pCtx) =
    alloca $ \pMs ->
        withCString (emitCUDA inetStepPrepKernel) $ \cPr ->
            withCString (emitCUDA inetRewriteKernel) $ \cRw ->
                withCString (emitCUDA inetLinkDiscoverKernel) $ \cLk ->
                    withCString (emitCUDA inetCoopLoopKernel) $ \cLp ->
                        withCString (emitCUDA inetGatherRootsKernel) $ \cGt -> do
                            p <- c_cuda_inet_compile pCtx cPr cRw cLk cLp cGt pMs
                            if p == nullPtr
                                then error "cuda_inet_compile failed"
                                else do
                                    CDouble ms <- peek pMs
                                    pure (ProgCUDA p, ms)
#endif
#ifdef DEPENDENT_GPU_AVX512
compileINetRaw (CtxAVX512 pCtx) =
    alloca $ \pMs ->
        withCString (emitAVX512 inetStepPrepKernel) $ \cPr ->
            withCString (emitAVX512 inetRewriteKernel) $ \cRw ->
                withCString (emitAVX512 inetLinkDiscoverKernel) $ \cLk ->
                    withCString (emitAVX512 inetGatherRootsKernel) $ \cGt -> do
                        p <- c_avx_inet_compile pCtx cPr cRw cLk cGt pMs
                        if p == nullPtr
                            then error "avx_inet_compile failed"
                            else do
                                CDouble ms <- peek pMs
                                pure (ProgAVX512 p, ms)
#endif

destroyINetRaw :: INetProg -> IO ()
destroyINetRaw ProgDisabled = pure ()
#ifdef DEPENDENT_GPU_WGPU
destroyINetRaw (ProgWGSL p) = c_wgpu_inet_destroy p
#endif
#ifdef DEPENDENT_GPU_CUDA
destroyINetRaw (ProgCUDA p) = c_cuda_inet_destroy p
#endif
#ifdef DEPENDENT_GPU_AVX512
destroyINetRaw (ProgAVX512 p) = c_avx_inet_destroy p
#endif

execINetRootsRaw ::
    INetProg ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Word32 ->
    Ptr Word32 ->
    Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr Word32 ->
    Ptr CDouble ->
    Ptr CDouble ->
    IO CInt
execINetRootsRaw ProgDisabled = error "backend disabled"
#ifdef DEPENDENT_GPU_WGPU
execINetRootsRaw (ProgWGSL p) = c_wgpu_inet_exec_roots p
#endif
#ifdef DEPENDENT_GPU_CUDA
execINetRootsRaw (ProgCUDA p) = c_cuda_inet_exec_roots p
#endif
#ifdef DEPENDENT_GPU_AVX512
execINetRootsRaw (ProgAVX512 p) = c_avx_inet_exec_roots p
#endif
#endif

-- | Execute @vecAddKernel@ on two length-matched @DVec n Float@ buffers.
runVecAdd :: forall {n :: Nat}. GpuCtx -> DVec n Float -> DVec n Float -> IO (DVec n Float, Double)
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
runVecAdd ctx (UnsafeDVec xs) (UnsafeDVec ys) = do
    let wg = (length xs + 63) `div` 64
    (out, ms) <- runBinaryKernel ctx vecAddKernel 64 wg xs ys
    pure (UnsafeDVec out, ms)
#else
runVecAdd _ _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda)"
#endif

-- | Execute @saxpyKernel@ (@2.5 * x + y@) on two length-matched @DVec n Float@ buffers.
runSaxpy :: forall {n :: Nat}. GpuCtx -> DVec n Float -> DVec n Float -> IO (DVec n Float, Double)
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
runSaxpy ctx (UnsafeDVec xs) (UnsafeDVec ys) = do
    let wg = (length xs + 63) `div` 64
    (out, ms) <- runBinaryKernel ctx saxpyKernel 64 wg xs ys
    pure (UnsafeDVec out, ms)
#else
runSaxpy _ _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda)"
#endif

-- | Execute proof-checked @reduceSumKernel@ (64-element workgroup/block tree reduction).
runReduceSum :: forall {n :: Nat}. GpuCtx -> DVec n Float -> IO (List Float, Double)
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
runReduceSum ctx (UnsafeDVec xs) = do
    let n = length xs
        numGroups = (n + 63) `div` 64
        elemBytes = sizeOf (0.0 :: Float)
        inBytes = fromIntegral (n * elemBytes) :: Word64
        outBytes = fromIntegral (numGroups * elemBytes) :: Word64
    withArray xs $ \pIn ->
        dispatchKernel
            ctx
            reduceSumKernel
            64
            numGroups
            [castPtr pIn, nullPtr]
            [inBytes, outBytes]
            [fromIntegral n, fromIntegral numGroups]
            [0, 1]
            1
            numGroups
#else
runReduceSum _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda)"
#endif

-- | Execute @atomicCountKernel@ (32-bit unsigned atomicAdd into 8 histogram bins).
runAtomicCount :: forall {n :: Nat}. GpuCtx -> DVec n Word32 -> IO (List Word32, Double)
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
runAtomicCount ctx (UnsafeDVec xs) = do
    let n = length xs
        bins = 8 :: Int
        wg = (n + 63) `div` 64
        elemBytes = sizeOf (0 :: Word32)
        inBytes = fromIntegral (n * elemBytes) :: Word64
        outBytes = fromIntegral (bins * elemBytes) :: Word64
        zeros = replicate bins (0 :: Word32)
    withArray xs $ \pIn ->
        withArray zeros $ \pZero ->
            dispatchKernel
                ctx
                atomicCountKernel
                64
                wg
                [castPtr pIn, castPtr pZero]
                [inBytes, outBytes]
                [fromIntegral n, fromIntegral bins]
                [0, 1]
                1
                bins
#else
runAtomicCount _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda)"
#endif

{- | Run multi-superstep GPU Lafont reduction on a flat SoA net using
@inetRewriteKernel@ and @inetLinkDiscoverKernel@.
-}
runINetGPU :: GpuCtx -> FlatINet -> Int -> Int -> IO INetRunResult
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
runINetGPU ctx net maxCells maxSupersteps = do
    let bookEnd = natToInt (fiBookEnd net)
        maxAlloc = max 4 (natToInt (fiMaxTmpl net))
        initCells = natToInt (fiNumCells net)
        initActive = length (fiActive net) `div` 2
        maxPairs = maxCells
        scCode = fiScalarCode net
        scLen = length scCode
    allocaBytes (maxCells * 4) $ \pTags ->
        allocaBytes (maxCells * 16) $ \pPorts -> do
            pokeArray pTags (fiTags net ++ replicate (maxCells - initCells) tagFree)
            pokeArray pPorts (fiPorts net ++ replicate ((maxCells - initCells) * 4) epNone)
            withArray (if null (fiActive net) then [0, 0] else fiActive net) $ \pAct ->
                withArray (if null scCode then [0] else scCode) $ \pSc ->
                    alloca $ \pFinalCells ->
                        alloca $ \pSteps ->
                            alloca $ \pInters ->
                                alloca $ \pMs -> do
                                    rc <-
                                        runINetRaw
                                            ctx
                                            (fromIntegral maxCells)
                                            (fromIntegral bookEnd)
                                            (fromIntegral initCells)
                                            (fromIntegral maxPairs)
                                            (fromIntegral initActive)
                                            (fromIntegral maxAlloc)
                                            (fromIntegral maxSupersteps)
                                            pTags
                                            pPorts
                                            pAct
                                            pSc
                                            (fromIntegral scLen)
                                            pFinalCells
                                            pSteps
                                            pInters
                                            pMs
                                    if rc /= 0
                                        then error ("GPU INet reduction failed with code " ++ show rc)
                                        else do
                                            fc <- fromIntegral <$> peek pFinalCells
                                            st <- fromIntegral <$> peek pSteps
                                            ni <- fromIntegral <$> peek pInters
                                            CDouble ms <- peek pMs
                                            outTags <- peekArray fc pTags
                                            outPorts <- peekArray (fc * 4) pPorts
                                            pure
                                                INetRunResult
                                                    { irTags = outTags
                                                    , irPorts = outPorts
                                                    , irFinalCells = fc
                                                    , irSupersteps = st
                                                    , irInteractions = ni
                                                    , irReduceMs = ms
                                                    }
#else
runINetGPU _ _ _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda)"
#endif

{- | Compile the Interaction Calculus GPU kernels once and pass the reusable
handle plus one-time shader/PTX compilation time in milliseconds.
-}
withINetProg :: GpuCtx -> (INetProg -> Double -> IO a) -> IO a
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
withINetProg ctx action =
    bracket
        (compileINetRaw ctx)
        (\(p, _) -> destroyINetRaw p)
        (\(p, ms) -> action p ms)
#else
withINetProg _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda)"
#endif

{- | Execute a compiled @FlatINet@ on a reusable GPU arena, returning only the
reduced root tags and 32-bit payloads along with pure GPU and end-to-end times.
-}
execINetRoots :: INetProg -> FlatINet -> Int -> Int -> Int -> IO INetRootResult
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
execINetRoots prog net maxCells maxPairs maxSupersteps = do
    let bookEnd = natToInt (fiBookEnd net)
        maxAlloc = max 4 (natToInt (fiMaxTmpl net))
        initCells = natToInt (fiNumCells net)
        initActive = length (fiActive net) `div` 2
        roots = fiRootCells net
        numRoots = length roots
        scCode = fiScalarCode net
        scLen = length scCode
    withArray (if null (fiTags net) then [tagFree] else fiTags net) $ \pTags ->
        withArray (if null (fiPorts net) then [epNone, epNone, epNone, 0] else fiPorts net) $ \pPorts ->
            withArray (if null (fiActive net) then [0, 0] else fiActive net) $ \pAct ->
                withArray (if null scCode then [0] else scCode) $ \pSc ->
                    withArray (if null roots then [0] else roots) $ \pRoots ->
                        allocaBytes (max 1 numRoots * 4) $ \pOutTags ->
                            allocaBytes (max 1 numRoots * 4) $ \pOutVals ->
                                alloca $ \pFC ->
                                    alloca $ \pSteps ->
                                        alloca $ \pInters ->
                                            alloca $ \pGpuMs ->
                                                alloca $ \pE2EMs -> do
                                                    rc <-
                                                        execINetRootsRaw
                                                            prog
                                                            (fromIntegral maxCells)
                                                            (fromIntegral bookEnd)
                                                            (fromIntegral initCells)
                                                            (fromIntegral maxPairs)
                                                            (fromIntegral initActive)
                                                            (fromIntegral maxAlloc)
                                                            (fromIntegral maxSupersteps)
                                                            pTags
                                                            pPorts
                                                            pAct
                                                            pSc
                                                            (fromIntegral scLen)
                                                            pRoots
                                                            (fromIntegral numRoots)
                                                            pOutTags
                                                            pOutVals
                                                            pFC
                                                            pSteps
                                                            pInters
                                                            pGpuMs
                                                            pE2EMs
                                                    if rc /= 0
                                                        then error ("GPU INet root execution failed with code " ++ show rc)
                                                        else do
                                                            fc <- fromIntegral <$> peek pFC
                                                            st <- fromIntegral <$> peek pSteps
                                                            ni <- fromIntegral <$> peek pInters
                                                            CDouble gpuMs <- peek pGpuMs
                                                            CDouble e2eMs <- peek pE2EMs
                                                            rTags <- peekArray numRoots pOutTags
                                                            rVals <- peekArray numRoots pOutVals
                                                            pure
                                                                INetRootResult
                                                                    { irrRootTags = rTags
                                                                    , irrRootVals = rVals
                                                                    , irrFinalCells = fc
                                                                    , irrSupersteps = st
                                                                    , irrInteractions = ni
                                                                    , irrGpuMs = gpuMs
                                                                    , irrE2EMs = e2eMs
                                                                    }
#else
execINetRoots _ _ _ _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda)"
#endif

#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
compileDeltaVMRaw :: GpuCtx -> IO (DeltaVMProg, Double)
compileDeltaVMRaw CtxDisabled = error "backend disabled"
#ifdef DEPENDENT_GPU_WGPU
compileDeltaVMRaw (CtxWGSL pCtx) =
    withCString (emitWGSL deltaLoopedVMKernel) $ \cSrc ->
        withCString (kernelEntry deltaLoopedVMKernel) $ \cEntry ->
            alloca $ \pMs -> do
                p <- c_wgpu_dvm_compile pCtx cSrc cEntry pMs
                if p == nullPtr
                    then error "wgpu_dvm_compile failed for deltaLoopedVMKernel"
                    else do
                        CDouble ms <- peek pMs
                        pure (DvmWGSL p, ms)
#endif
#ifdef DEPENDENT_GPU_CUDA
compileDeltaVMRaw (CtxCUDA pCtx) =
    withCString (emitCUDA deltaLoopedVMKernel ++ "\n" ++ emitDeltaVMWarpCUDA) $ \cSrc ->
        withCString (kernelEntry deltaLoopedVMKernel) $ \cEntry ->
            alloca $ \pMs -> do
                p <- c_cuda_dvm_compile pCtx cSrc cEntry pMs
                if p == nullPtr
                    then error "cuda_dvm_compile failed for deltaLoopedVMKernel"
                    else do
                        CDouble ms <- peek pMs
                        pure (DvmCUDA p, ms)
#endif
#ifdef DEPENDENT_GPU_AVX512
compileDeltaVMRaw (CtxAVX512 pCtx) =
    withCString emitDeltaVMAVX512 $ \cSrc ->
        withCString "delta_looped_vm_avx512" $ \cEntry ->
            alloca $ \pMs -> do
                p <- c_avx_dvm_compile pCtx cSrc cEntry pMs
                if p == nullPtr
                    then error "avx_dvm_compile failed for delta_looped_vm_avx512"
                    else do
                        CDouble ms <- peek pMs
                        pure (DvmAVX512 p, ms)
#endif

destroyDeltaVMRaw :: DeltaVMProg -> IO ()
destroyDeltaVMRaw DvmDisabled = pure ()
#ifdef DEPENDENT_GPU_WGPU
destroyDeltaVMRaw (DvmWGSL p) = c_wgpu_dvm_destroy p
#endif
#ifdef DEPENDENT_GPU_CUDA
destroyDeltaVMRaw (DvmCUDA p) = c_cuda_dvm_destroy p
#endif
#ifdef DEPENDENT_GPU_AVX512
destroyDeltaVMRaw (DvmAVX512 p) = c_avx_dvm_destroy p
#endif

execDeltaVMRaw ::
    DeltaVMProg ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Ptr Word32 ->
    Word32 ->
    Ptr Word32 ->
    Word32 ->
    Ptr CDouble ->
    Ptr CDouble ->
    IO CInt
execDeltaVMRaw DvmDisabled = error "backend disabled"
#ifdef DEPENDENT_GPU_WGPU
execDeltaVMRaw (DvmWGSL p) = c_wgpu_dvm_exec p
#endif
#ifdef DEPENDENT_GPU_CUDA
execDeltaVMRaw (DvmCUDA p) = c_cuda_dvm_exec p
#endif
#ifdef DEPENDENT_GPU_AVX512
execDeltaVMRaw (DvmAVX512 p) = c_avx_dvm_exec p
#endif
#endif

{- | Compile 'deltaLoopedVMKernel' once and pass the reusable handle plus
one-time shader/PTX compilation time in milliseconds.
-}
withDeltaVMProg :: GpuCtx -> (DeltaVMProg -> Double -> IO a) -> IO a
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
withDeltaVMProg ctx action =
    bracket
        (compileDeltaVMRaw ctx)
        (\(p, _) -> destroyDeltaVMRaw p)
        (\(p, ms) -> action p ms)
#else
withDeltaVMProg _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda / -f+avx512)"
#endif

{- | Execute a pre-packed SoA batch buffer on 'DeltaVMProg', returning the
updated SoA buffer along with pure GPU kernel and end-to-end wall times.
-}
execDeltaVMBatchRaw ::
    DeltaVMProg ->
    Word32 ->
    DeltaVMWeights ->
    Word32 ->
    List Word32 ->
    IO (List Word32, Double, Double)
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
execDeltaVMBatchRaw prog batch weights ticks soaInit = do
    let dk = dwAlphabet weights
        wStride = dwTableStride weights
        wFlat = dwFlatWeights weights
        wLen = length wFlat
        sLen = length soaInit
    withArray wFlat $ \pWeights ->
        withArray soaInit $ \pState ->
            alloca $ \pGpuMs ->
                alloca $ \pE2EMs -> do
                    rc <-
                        execDeltaVMRaw
                            prog
                            batch
                            dk
                            ticks
                            wStride
                            pWeights
                            (fromIntegral wLen)
                            pState
                            (fromIntegral sLen)
                            pGpuMs
                            pE2EMs
                    if rc /= 0
                        then error ("GPU DeltaVM execution failed with code " ++ show rc)
                        else do
                            CDouble gpuMs <- peek pGpuMs
                            CDouble e2eMs <- peek pE2EMs
                            outFlat <- peekArray sLen pState
                            pure (outFlat, gpuMs, e2eMs)
#else
execDeltaVMBatchRaw _ _ _ _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda / -f+avx512)"
#endif

{- | Execute a pre-packed SoA batch buffer in-place from a raw 'Ptr' on
'DeltaVMProg' without list marshaling, returning @(gpuMs, e2eMs)@.
-}
execDeltaVMBatchPtr ::
    DeltaVMProg ->
    Word32 ->
    DeltaVMWeights ->
    Word32 ->
    Ptr Word32 ->
    Word32 ->
    IO (Double, Double)
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
execDeltaVMBatchPtr prog batch weights ticks pState sLen = do
    let dk = dwAlphabet weights
        wStride = dwTableStride weights
        wFlat = dwFlatWeights weights
        wLen = length wFlat
    withArray wFlat $ \pWeights ->
        alloca $ \pGpuMs ->
            alloca $ \pE2EMs -> do
                rc <-
                    execDeltaVMRaw
                        prog
                        batch
                        dk
                        ticks
                        wStride
                        pWeights
                        (fromIntegral wLen)
                        pState
                        sLen
                        pGpuMs
                        pE2EMs
                if rc /= 0
                    then error ("GPU DeltaVM pointer execution failed with code " ++ show rc)
                    else do
                        CDouble gpuMs <- peek pGpuMs
                        CDouble e2eMs <- peek pE2EMs
                        pure (gpuMs, e2eMs)
#else
execDeltaVMBatchPtr _ _ _ _ _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda / -f+avx512)"
#endif

{- | Execute a batch of @B@ independent 'DeltaVMState' instances in parallel on
GPU for @ticks@ iterations using the compiled 'DeltaVMProg' handle.
-}
execDeltaVMBatch ::
    DeltaVMProg ->
    DeltaVMWeights ->
    Word32 ->
    List DeltaVMState ->
    IO DeltaVMRunResult
#if defined(DEPENDENT_GPU_WGPU) || defined(DEPENDENT_GPU_CUDA) || defined(DEPENDENT_GPU_AVX512)
execDeltaVMBatch prog weights ticks states =
    case states of
        [] -> pure (DeltaVMRunResult [] 0 0)
        _ -> do
            let batch = fromIntegral (length states) :: Word32
                dk = dwAlphabet weights
                soaIn = packDeltaVMBatch states
            (soaOut, gpuMs, e2eMs) <- execDeltaVMBatchRaw prog batch weights ticks soaIn
            pure
                DeltaVMRunResult
                    { dvrStates = unpackDeltaVMBatch batch dk soaOut
                    , dvrGpuMs = gpuMs
                    , dvrE2EMs = e2eMs
                    }
#else
execDeltaVMBatch _ _ _ _ = error "dependent-gpu was built without native backends (-f+wgpu / -f+cuda)"
#endif
