{-# LANGUAGE ForeignFunctionInterface #-}

module Main (main) where

import Control.Exception (bracket, evaluate)
import Control.Monad (forM_, unless)
import Data.Bits (xor)
import Data.GPU.Emit.AVX512 (emitAVX512)
import Data.GPU.INet.Bridge (
    CPUResult (..),
    FlatINet (..),
    ReadoutTree (RTNum),
    readoutAllRoots,
    reduceINetCPU,
 )
import Data.GPU.INet.Compile (FExpr (..), FOp (..), compileBatchPrograms)
import Data.GPU.Kernel.Dependent (
    inetGatherRootsKernel,
    inetLinkDiscoverKernel,
    inetRewriteKernel,
    inetStepPrepKernel,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)
import Foreign.C.String (CString, withCString)
import Foreign.C.Types (CInt (..))
import Foreign.Marshal.Array (withArray)
import Foreign.Ptr (Ptr, nullPtr)
import GHC.Clock (getMonotonicTimeNSec)
import System.Environment (getArgs)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import Text.Printf (printf)

data Bench

foreign import ccall safe "bench_create"
    create :: CString -> CString -> CString -> CString -> CString -> IO (Ptr Bench)

foreign import ccall safe "bench_destroy"
    destroy :: Ptr Bench -> IO ()

foreign import ccall safe "bench_net"
    benchNet ::
        Ptr Bench ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        Ptr Word32 ->
        IO CInt

timed :: String -> Int -> IO a -> IO a
timed stage roots action = do
    start <- getMonotonicTimeNSec
    result <- action
    stop <- getMonotonicTimeNSec
    printf "stage,%d,%s,%.6f\n" roots stage ((fromIntegral (stop - start) / 1e6) :: Double)
    pure result

nat :: Int -> Nat
nat n = foldr (const Succ) Zero [1 .. n]

natInt :: Nat -> Int
natInt Zero = 0
natInt (Succ n) = 1 + natInt n

runNet :: Ptr Bench -> Int -> IO ()
runNet kernels n = do
    let input i = 0x9E3779B9 * fromIntegral i :: Word32
        expected = [input i * 7 `xor` 0xA5A5A5A5 | i <- [0 .. n - 1]]
        body = FOp2 FXor (FOp2 FMul (FVar "x") (FNum 7)) (FNum 0xA5A5A5A5)
        defs = [("candidate", FLam "x" body)]
        net = compileBatchPrograms defs [FApp (FRef "candidate") (FNum (input i)) | i <- [0 .. n - 1]]
        lists = [fiTags net, fiPorts net, fiActive net, fiScalarCode net, fiRootCells net]
        sizes = map length lists
    _ <-
        timed "net_construction" n $
            evaluate (sum (map (foldr (\word acc -> word `seq` (acc + 1)) (0 :: Int)) lists))
    let cpu = reduceINetCPU (nat 32) net
        trees = readoutAllRoots (nat 8) (cpuTags cpu) (cpuPorts cpu) (fiRootCells net)
    agrees <- timed "cpu_model_and_readout" n $ evaluate (trees == map RTNum expected)
    unless (agrees && natInt (cpuSupersteps cpu) < 32 && natInt (cpuInteractions cpu) > 0) $
        fail "CPU reducer did not reach the expected numeric roots"
    printf "cpu,%d,%d,%d\n" n (natInt (cpuSupersteps cpu)) (natInt (cpuInteractions cpu))
    [ntags, nports, nactive, nscalar, nroots] <- pure sizes
    unless (nports == ntags * 4 && even nactive && nroots == n) $ fail "unexpected arena shape"
    let dimensions = map fromIntegral [ntags, natInt (fiBookEnd net), nactive `div` 2, nscalar, nroots]
    start <- getMonotonicTimeNSec
    withArray dimensions $ \dims ->
        withArray (fiTags net) $ \tags ->
            withArray (fiPorts net) $ \ports ->
                withArray (fiActive net) $ \active ->
                    withArray (fiScalarCode net) $ \scalar ->
                        withArray (fiRootCells net) $ \roots ->
                            withArray expected $ \values -> do
                                stop <- getMonotonicTimeNSec
                                printf
                                    "stage,%d,host_marshalling,%.6f\n"
                                    n
                                    ((fromIntegral (stop - start) / 1e6) :: Double)
                                rc <- benchNet kernels dims tags ports active scalar roots values
                                unless (rc == 0) $ fail "native parity check failed"

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    args <- getArgs
    (manualPath, output) <- case args of
        [manualPath, output] -> pure (manualPath, output)
        _ -> fail "Usage: inet-gather MANUAL_C OUTPUT_DIR"
    manual <- readFile manualPath
    let prep = emitAVX512 inetStepPrepKernel
        rewrite = emitAVX512 inetRewriteKernel
        link = emitAVX512 inetLinkDiscoverKernel
        gather = emitAVX512 inetGatherRootsKernel
    timed "emission_and_write" 0 $
        writeFile (output ++ "/generated.c") (unlines [prep, rewrite, link, gather])
    writeFile (output ++ "/handwritten.c") (unlines [prep, rewrite, link, manual])
    let acquire = withCString prep $ \p ->
            withCString rewrite $ \r ->
                withCString link $ \l ->
                    withCString gather $ \g ->
                        withCString manual (create p r l g)
    bracket acquire destroy $ \kernels -> do
        unless (kernels /= nullPtr) $ fail "native kernel compile or guard-page check failed"
        forM_ [17, 1024, 8192] (runNet kernels)
