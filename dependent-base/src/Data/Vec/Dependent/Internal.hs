{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}

-- | Internal shift witness for 'Data.Vec.Dependent.tabulateVec'.
module Data.Vec.Dependent.Internal (
    FinShift (..),
    finShiftDepth,
    applyFinShift,
) where

import Data.Fin.Dependent (Fin (..), finToInt)
import Data.Nat.Dependent (Nat (..))
import Prelude (Int, (+))

-- | Shift witness embedding @Fin m@ into @Fin n@ at a cached offset.
data FinShift (m :: Nat) (n :: Nat) where
    FShiftRefl :: FinShift n n
    FShiftStep :: !Int -> !(FinShift (Succ m) n) -> FinShift m n

-- | Return the cached offset of a 'FinShift' witness in O(1).
finShiftDepth :: FinShift m n -> Int
finShiftDepth FShiftRefl = 0
finShiftDepth (FShiftStep d _) = d

-- | Apply a 'FinShift' witness tail-recursively without wrapping closures.
{-# NOINLINE [1] applyFinShift #-}
applyFinShift :: FinShift m n -> Fin m -> Fin n
applyFinShift FShiftRefl i = i
applyFinShift (FShiftStep _ s) i = applyFinShift s (FS i)

{-# RULES
"finToInt/applyFinShift" forall sh i.
    finToInt (applyFinShift sh i) = finShiftDepth sh + finToInt i
#-}
