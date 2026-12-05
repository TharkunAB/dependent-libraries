{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

-- | Certified total operations on ordinary Haskell lists.
module Data.List.Dependent (
    size (..),
    (++) (..),
    map (..),
    List.foldr (..),
    zip (..),
    zipWith (..),
    reverse (..),
    shunt (..),
    reverseShunt (..),
    takeSize (..),
) where

import Data.Nat.Dependent (Nat (..))
import GHC.Internal.List qualified as List
import Prelude (map, reverse, zip, zipWith, (++))

-- | Count the cells of a list without inspecting its elements.
size :: forall a. [a] -> Nat
size [] = Zero
size (_ : xs) = Succ (size xs)

{- | Reverse a list onto an accumulator. Same as 'List.reverseOnto'.
See Note [Aliases keep their arguments].
-}
shunt :: forall a. [a] -> [a] -> [a]
shunt xs acc = List.reverseOnto xs acc

{- | Reverse a list. Same as 'reverse'.
See Note [Aliases keep their arguments].
-}
reverseShunt :: forall a. [a] -> [a]
reverseShunt xs = reverse xs

{- Note [Aliases keep their arguments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'shunt' and 'reverseShunt' are the same functions as 'List.reverseOnto' and
'reverse'. Their definitions keep the arguments. Then a call such as
@reverseShunt xs@ reduces in a type in an importing module that GHC compiles
separately, for example a module of a different package. A point-free alias,
for example @reverseShunt = reverse@, reduces there only when GHC compiles the
importing module in the same @--make@ invocation.
-}

-- | Take at most @n@ elements from the front of a list.
takeSize :: forall a. Nat -> [a] -> [a]
takeSize Zero _ = []
takeSize (Succ _) [] = []
takeSize (Succ n) (x : xs) = x : takeSize n xs
