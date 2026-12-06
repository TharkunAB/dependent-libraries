{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

module LatticeFixtures (
    Tier (..),
    stepTier (..),
    slackTier (..),
    boolSlackUp (..),
    boolSlackDown (..),
    stepFlagsUp (..),
    stepFlagsDown (..),
    Flags2 (..),
    flags2ToList (..),
    stepFlags2 (..),
) where

import Data.Bool.Dependent (Bool (..), (&&) (..), (||) (..))
import Data.Nat.Dependent (Nat (..))
import Prelude (Eq, Show)

data Tier = Low | Mid | High
    deriving (Eq, Show)

stepTier :: Tier -> Tier
stepTier Low = Mid
stepTier Mid = High
stepTier High = High

slackTier :: Tier -> Nat
slackTier Low = Succ (Succ Zero)
slackTier Mid = Succ Zero
slackTier High = Zero

boolSlackUp :: Bool -> Nat
boolSlackUp False = Succ Zero
boolSlackUp True = Zero

boolSlackDown :: Bool -> Nat
boolSlackDown True = Succ Zero
boolSlackDown False = Zero

stepFlagsUp :: [Bool] -> [Bool]
stepFlagsUp [] = []
stepFlagsUp (_ : []) = True : []
stepFlagsUp (x : y : rest) = True : (x || y) : rest

stepFlagsDown :: [Bool] -> [Bool]
stepFlagsDown [] = []
stepFlagsDown (_ : []) = False : []
stepFlagsDown (x : y : rest) = False : (x && y) : rest

data Flags2 = MkFlags2 Bool Bool
    deriving (Eq, Show)

flags2ToList :: Flags2 -> [Bool]
flags2ToList (MkFlags2 x y) = x : y : []

stepFlags2 :: Flags2 -> Flags2
stepFlags2 (MkFlags2 x y) = MkFlags2 True (x || y)
