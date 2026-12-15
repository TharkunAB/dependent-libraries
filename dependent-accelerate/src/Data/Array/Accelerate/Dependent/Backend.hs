{-# LANGUAGE CPP #-}
{-# LANGUAGE DependentTypes #-}

{- |
Module      : Data.Array.Accelerate.Dependent.Backend
Description : CPU (LLVM Native) and NVIDIA GPU (LLVM PTX) execution entrypoints
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Execution wrappers preserving static 'DVec', 'DMat', and 'DScalar' shapes across
@accelerate-llvm-native@ (multicore CPU) and @accelerate-llvm-ptx@ (NVIDIA GPU).
'isPtxAvailable' checks runtime CUDA availability without crashing on CPU-only
hosts.
-}
module Data.Array.Accelerate.Dependent.Backend (
    -- * Backend selection and probing
    Backend (..),
    isPtxAvailable,

    -- * Native CPU execution (accelerate-llvm-native)
    runDScalarNative,
    runDVecNative,
    runDMatNative,
    runDVecNative1,
    runDVecNative2,
    runDMatNative2,

    -- * NVIDIA GPU execution (accelerate-llvm-ptx)
    runDScalarPtx,
    runDVecPtx,
    runDMatPtx,
    runDVecPtx1,
    runDVecPtx2,
    runDMatPtx2,

    -- * Backend-dispatched execution
    runDScalarWith,
    runDVecWith,
    runDMatWith,
    runDVecAuto,
    runDMatAuto,
) where

import Data.Array.Accelerate qualified as A
import Data.Array.Accelerate.Dependent.Types (
    DMat (..),
    DScalar (..),
    DVec (..),
    HostMat (..),
    HostScalar (..),
    HostVec (..),
 )
import Data.Array.Accelerate.LLVM.Native qualified as Native
import Prelude (Bool (..), Eq, IO, Show, pure)

#ifdef DEPENDENT_ACCELERATE_PTX
import Control.Exception (SomeException, try)
import Data.Array.Accelerate.LLVM.PTX qualified as PTX
import Foreign.CUDA.Driver qualified as CUDA
import Prelude (Either (..), ($), (>))
#else
import Prelude (error)
#endif

-- | Target Accelerate execution backend.
data Backend
    = -- | Multicore CPU via @accelerate-llvm-native@.
      NativeCPU
    | -- | NVIDIA GPU via @accelerate-llvm-ptx@.
      PtxGPU
    deriving (Eq, Show)

{- | Probe whether a CUDA-capable NVIDIA GPU is available at runtime.
Returns 'False' on CPU-only hosts or when built with @-f-ptx@.
-}
isPtxAvailable :: IO Bool
#ifdef DEPENDENT_ACCELERATE_PTX
isPtxAvailable = do
    res <- try @SomeException $ do
        CUDA.initialise []
        n <- CUDA.count
        pure (n > 0)
    case res of
        Right ok -> pure ok
        Left _ -> pure False
#else
isPtxAvailable = pure False
#endif

--------------------------------------------------------------------------------
-- Native CPU execution (accelerate-llvm-native)
--------------------------------------------------------------------------------

-- | Execute a 'DScalar' computation on the host CPU.
runDScalarNative :: (A.Elt a) => DScalar a -> HostScalar a
runDScalarNative (UnsafeDScalar acc) = UnsafeHostScalar (Native.run acc)

-- | Execute a 'DVec' computation on the host CPU, preserving length @n@.
runDVecNative :: (A.Elt a) => DVec n a -> HostVec n a
runDVecNative (UnsafeDVec acc) = UnsafeHostVec (Native.run acc)

-- | Execute a 'DMat' computation on the host CPU, preserving shape @m x n@.
runDMatNative :: (A.Elt a) => DMat m n a -> HostMat m n a
runDMatNative (UnsafeDMat acc) = UnsafeHostMat (Native.run acc)

-- | Compile a unary 'DVec' kernel once for repeated CPU execution.
runDVecNative1 ::
    (A.Elt a, A.Elt b) =>
    (DVec n a -> DVec m b) ->
    HostVec n a ->
    HostVec m b
runDVecNative1 f =
    let compiled = Native.runN (\xs -> unDVec (f (UnsafeDVec xs)))
     in \(UnsafeHostVec v) -> UnsafeHostVec (compiled v)

-- | Compile a binary 'DVec' kernel once for repeated CPU execution.
runDVecNative2 ::
    (A.Elt a, A.Elt b, A.Elt c) =>
    (DVec n a -> DVec k b -> DVec m c) ->
    HostVec n a ->
    HostVec k b ->
    HostVec m c
runDVecNative2 f =
    let compiled = Native.runN (\xs ys -> unDVec (f (UnsafeDVec xs) (UnsafeDVec ys)))
     in \(UnsafeHostVec u) (UnsafeHostVec v) -> UnsafeHostVec (compiled u v)

-- | Compile a binary 'DMat' kernel once for repeated CPU execution.
runDMatNative2 ::
    (A.Elt a, A.Elt b, A.Elt c) =>
    (DMat m k a -> DMat k n b -> DMat m n c) ->
    HostMat m k a ->
    HostMat k n b ->
    HostMat m n c
runDMatNative2 f =
    let compiled = Native.runN (\a b -> unDMat (f (UnsafeDMat a) (UnsafeDMat b)))
     in \(UnsafeHostMat a) (UnsafeHostMat b) -> UnsafeHostMat (compiled a b)

--------------------------------------------------------------------------------
-- NVIDIA GPU execution (accelerate-llvm-ptx)
--------------------------------------------------------------------------------

-- | Execute a 'DScalar' computation on an NVIDIA GPU.
runDScalarPtx :: (A.Elt a) => DScalar a -> HostScalar a
#ifdef DEPENDENT_ACCELERATE_PTX
runDScalarPtx (UnsafeDScalar acc) = UnsafeHostScalar (PTX.run acc)
#else
runDScalarPtx _ = error "dependent-accelerate: built without PTX support (-f-ptx)"
#endif

-- | Execute a 'DVec' computation on an NVIDIA GPU, preserving length @n@.
runDVecPtx :: (A.Elt a) => DVec n a -> HostVec n a
#ifdef DEPENDENT_ACCELERATE_PTX
runDVecPtx (UnsafeDVec acc) = UnsafeHostVec (PTX.run acc)
#else
runDVecPtx _ = error "dependent-accelerate: built without PTX support (-f-ptx)"
#endif

-- | Execute a 'DMat' computation on an NVIDIA GPU, preserving shape @m x n@.
runDMatPtx :: (A.Elt a) => DMat m n a -> HostMat m n a
#ifdef DEPENDENT_ACCELERATE_PTX
runDMatPtx (UnsafeDMat acc) = UnsafeHostMat (PTX.run acc)
#else
runDMatPtx _ = error "dependent-accelerate: built without PTX support (-f-ptx)"
#endif

-- | Compile a unary 'DVec' kernel once for repeated GPU execution.
runDVecPtx1 ::
    (A.Elt a, A.Elt b) =>
    (DVec n a -> DVec m b) ->
    HostVec n a ->
    HostVec m b
#ifdef DEPENDENT_ACCELERATE_PTX
runDVecPtx1 f =
    let compiled = PTX.runN (\xs -> unDVec (f (UnsafeDVec xs)))
     in \(UnsafeHostVec v) -> UnsafeHostVec (compiled v)
#else
runDVecPtx1 _ _ = error "dependent-accelerate: built without PTX support (-f-ptx)"
#endif

-- | Compile a binary 'DVec' kernel once for repeated GPU execution.
runDVecPtx2 ::
    (A.Elt a, A.Elt b, A.Elt c) =>
    (DVec n a -> DVec k b -> DVec m c) ->
    HostVec n a ->
    HostVec k b ->
    HostVec m c
#ifdef DEPENDENT_ACCELERATE_PTX
runDVecPtx2 f =
    let compiled = PTX.runN (\xs ys -> unDVec (f (UnsafeDVec xs) (UnsafeDVec ys)))
     in \(UnsafeHostVec u) (UnsafeHostVec v) -> UnsafeHostVec (compiled u v)
#else
runDVecPtx2 _ _ _ = error "dependent-accelerate: built without PTX support (-f-ptx)"
#endif

-- | Compile a binary 'DMat' kernel once for repeated GPU execution.
runDMatPtx2 ::
    (A.Elt a, A.Elt b, A.Elt c) =>
    (DMat m k a -> DMat k n b -> DMat m n c) ->
    HostMat m k a ->
    HostMat k n b ->
    HostMat m n c
#ifdef DEPENDENT_ACCELERATE_PTX
runDMatPtx2 f =
    let compiled = PTX.runN (\a b -> unDMat (f (UnsafeDMat a) (UnsafeDMat b)))
     in \(UnsafeHostMat a) (UnsafeHostMat b) -> UnsafeHostMat (compiled a b)
#else
runDMatPtx2 _ _ _ = error "dependent-accelerate: built without PTX support (-f-ptx)"
#endif

--------------------------------------------------------------------------------
-- Backend-dispatched execution
--------------------------------------------------------------------------------

-- | Execute a 'DScalar' computation on the chosen 'Backend'.
runDScalarWith :: (A.Elt a) => Backend -> DScalar a -> HostScalar a
runDScalarWith NativeCPU = runDScalarNative
runDScalarWith PtxGPU = runDScalarPtx

-- | Execute a 'DVec' computation on the chosen 'Backend'.
runDVecWith :: (A.Elt a) => Backend -> DVec n a -> HostVec n a
runDVecWith NativeCPU = runDVecNative
runDVecWith PtxGPU = runDVecPtx

-- | Execute a 'DMat' computation on the chosen 'Backend'.
runDMatWith :: (A.Elt a) => Backend -> DMat m n a -> HostMat m n a
runDMatWith NativeCPU = runDMatNative
runDMatWith PtxGPU = runDMatPtx

{- | Execute a 'DVec' computation on the NVIDIA GPU when available, falling back
to the multicore CPU backend otherwise.
-}
runDVecAuto :: (A.Elt a) => DVec n a -> IO (HostVec n a)
runDVecAuto v = do
    hasGpu <- isPtxAvailable
    pure (runDVecWith (if hasGpu then PtxGPU else NativeCPU) v)

{- | Execute a 'DMat' computation on the NVIDIA GPU when available, falling back
to the multicore CPU backend otherwise.
-}
runDMatAuto :: (A.Elt a) => DMat m n a -> IO (HostMat m n a)
runDMatAuto m = do
    hasGpu <- isPtxAvailable
    pure (runDMatWith (if hasGpu then PtxGPU else NativeCPU) m)
