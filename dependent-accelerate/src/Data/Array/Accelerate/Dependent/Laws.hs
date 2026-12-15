{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeOperators #-}

{- |
Module      : Data.Array.Accelerate.Dependent.Laws
Description : Erased algebraic law witnesses for parallel Accelerate reductions
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Parallel tree reductions and prefix scans in Accelerate regroup binary
operations across threads and blocks. Non-associative operations produce
unspecified results.

This module defines 'AssocOp' and 'MonoidOp' wrappers that pair an Accelerate
device operator with an erased associativity or monoid witness. The proof
witnesses have zero runtime representation in compiled kernels.
-}
module Data.Array.Accelerate.Dependent.Laws (
    -- * Erased algebraic law types
    Associative,
    LeftIdentity,
    RightIdentity,
    Commutative,

    -- * Certified Accelerate reduction operators
    AssocOp,
    MonoidOp,
    runAssocOp,
    monoidCombine,
    monoidIdentity,
    monoidToAssoc,

    -- * Proof-checked constructors (erased witnesses)
    mkVerifiedAssocOp,
    mkVerifiedMonoidOp,

    -- * Kernel-checked Boolean laws and operators
    andBool,
    orBool,
    xorBool,
    andBoolAssoc,
    orBoolAssoc,
    xorBoolAssoc,
    andBoolLeftId,
    andBoolRightId,
    orBoolLeftId,
    orBoolRightId,
    xorBoolLeftId,
    xorBoolRightId,
    boolAndAssoc,
    boolOrAssoc,
    boolXorAssoc,
    boolAndMonoid,
    boolOrMonoid,
    boolXorMonoid,

    -- * Exact fixed-width integer operators
    ExactIntRing,
    sumExactAssoc,
    prodExactAssoc,
    minExactAssoc,
    maxExactAssoc,
    sumExactMonoid,
    prodExactMonoid,
    bitAndExactMonoid,
    bitOrExactMonoid,
    bitXorExactMonoid,

    -- * Explicit opt-in IEEE-754 floating-point operators
    fastFloatAddAssoc,
    fastFloatMulAssoc,
    fastFloatAddMonoid,
    fastFloatMulMonoid,
    fastDoubleAddAssoc,
    fastDoubleMulAssoc,
    fastDoubleAddMonoid,
    fastDoubleMulMonoid,
    unsafeApproxAssocOp,
    unsafeApproxMonoidOp,
) where

import Data.Array.Accelerate qualified as A
import Data.Array.Accelerate.Data.Bits qualified as AB
import Data.Int (Int16, Int32, Int64, Int8)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Data.Word (Word16, Word32, Word64, Word8)
import GHC.Matchability (U)
import Prelude (Bool (..), Double, Float, Int, Word, (*), (+))

{- Note [Erased algebraic witnesses for parallel GPU reductions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Accelerate executes 'fold', 'fold1', 'scanl', and 'scanl1' as parallel tree
reductions. The backend regroups @(x `op` y) `op` z@ into @x `op` (y `op` z)@
according to warp size and block geometry.

'AssocOp' and 'MonoidOp' hide their raw constructors so callers cannot pass an
unchecked operator such as @(-)@ to a parallel reduction. 'mkVerifiedAssocOp'
and 'mkVerifiedMonoidOp' require Dependent Haskell law proofs ('Associative',
'LeftIdentity', 'RightIdentity') at compile time, discard the unused proof
arguments, and carry @INLINE@ pragmas so zero proof data reaches the Accelerate
AST or compiled GPU kernel.
-}

{- Note [Why IEEE-754 floating-point reduction requires explicit opt-in]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
IEEE-754 'Float' and 'Double' addition and multiplication are not strictly
associative because finite rounding depends on parenthesization:

  (1e20 + (-1e20)) + 1.0 == 1.0
  1e20 + ((-1e20) + 1.0) == 0.0

Pretending that floating-point addition has an exact 'Associative' proof would
be unsound. This module therefore restricts 'ExactIntRing' to exact
two's-complement machine integer types, where addition and multiplication form
a genuine associative ring modulo @2^w@. Floating-point reductions use explicit
opt-in witnesses ('fastFloatAddMonoid', 'fastDoubleAddMonoid',
'unsafeApproxAssocOp') that document the reassociation rounding trade-off.
-}

-- | Associativity law for a binary operation.
type Associative :: forall a. (a %U -> a %U -> a) -> Type
type Associative @a op =
    foreach (x :: a) -> foreach (y :: a) -> foreach (z :: a) -> op (op x y) z :~: op x (op y z)

-- | Left identity law for an identity element @e@ and binary operation @op@.
type LeftIdentity :: forall a. (a %U -> a %U -> a) -> a -> Type
type LeftIdentity @a op e = foreach (x :: a) -> op e x :~: x

-- | Right identity law for an identity element @e@ and binary operation @op@.
type RightIdentity :: forall a. (a %U -> a %U -> a) -> a -> Type
type RightIdentity @a op e = foreach (x :: a) -> op x e :~: x

-- | Commutativity law for a binary operation.
type Commutative :: forall a. (a %U -> a %U -> a) -> Type
type Commutative @a op = foreach (x :: a) -> foreach (y :: a) -> op x y :~: op y x

{- | An Accelerate binary operator certified as associative.
See Note [Erased algebraic witnesses for parallel GPU reductions].
-}
newtype AssocOp a = UnsafeAssocOp
    {runAssocOp :: A.Exp a -> A.Exp a -> A.Exp a}

{- | An Accelerate binary operator and identity element certified as a monoid.
See Note [Erased algebraic witnesses for parallel GPU reductions].
-}
data MonoidOp a = UnsafeMonoidOp
    { monoidCombine :: A.Exp a -> A.Exp a -> A.Exp a
    , monoidIdentity :: A.Exp a
    }

-- | Forget the identity element of a 'MonoidOp' and keep its associative operator.
monoidToAssoc :: MonoidOp a -> AssocOp a
monoidToAssoc m = UnsafeAssocOp (monoidCombine m)

{- | Construct a certified 'AssocOp' from an 'Associative' proof witness.
The proof argument is discarded and inlined away at compile time.
-}
{-# INLINE mkVerifiedAssocOp #-}
mkVerifiedAssocOp ::
    forall a (op :: a %U -> a %U -> a).
    Associative @a op ->
    (A.Exp a -> A.Exp a -> A.Exp a) ->
    AssocOp a
mkVerifiedAssocOp _ = UnsafeAssocOp

{- | Construct a certified 'MonoidOp' from 'Associative', 'LeftIdentity',
and 'RightIdentity' proof witnesses. All proof arguments are discarded and
inlined away at compile time.
-}
{-# INLINE mkVerifiedMonoidOp #-}
mkVerifiedMonoidOp ::
    forall a (op :: a %U -> a %U -> a) (e :: a).
    Associative @a op ->
    LeftIdentity @a op e ->
    RightIdentity @a op e ->
    (A.Exp a -> A.Exp a -> A.Exp a) ->
    A.Exp a ->
    MonoidOp a
mkVerifiedMonoidOp _ _ _ = UnsafeMonoidOp

--------------------------------------------------------------------------------
-- Kernel-checked Boolean laws and operators
--------------------------------------------------------------------------------

-- | Total Boolean conjunction for compile-time law proofs.
andBool :: Bool -> Bool -> Bool
andBool True y = y
andBool False _ = False

-- | Total Boolean disjunction for compile-time law proofs.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False y = y

-- | Total Boolean exclusive-or for compile-time law proofs.
xorBool :: Bool -> Bool -> Bool
xorBool False y = y
xorBool True False = True
xorBool True True = False

-- | Constructive associativity proof for 'andBool'.
andBoolAssoc :: Associative @Bool andBool
andBoolAssoc True _ _ = Refl
andBoolAssoc False _ _ = Refl

-- | Constructive associativity proof for 'orBool'.
orBoolAssoc :: Associative @Bool orBool
orBoolAssoc True _ _ = Refl
orBoolAssoc False _ _ = Refl

-- | Constructive associativity proof for 'xorBool'.
xorBoolAssoc :: Associative @Bool xorBool
xorBoolAssoc False _ _ = Refl
xorBoolAssoc True False _ = Refl
xorBoolAssoc True True False = Refl
xorBoolAssoc True True True = Refl

-- | Constructive left identity proof for 'andBool' with 'True'.
andBoolLeftId :: LeftIdentity @Bool andBool True
andBoolLeftId _ = Refl

-- | Constructive right identity proof for 'andBool' with 'True'.
andBoolRightId :: RightIdentity @Bool andBool True
andBoolRightId True = Refl
andBoolRightId False = Refl

-- | Constructive left identity proof for 'orBool' with 'False'.
orBoolLeftId :: LeftIdentity @Bool orBool False
orBoolLeftId _ = Refl

-- | Constructive right identity proof for 'orBool' with 'False'.
orBoolRightId :: RightIdentity @Bool orBool False
orBoolRightId True = Refl
orBoolRightId False = Refl

-- | Constructive left identity proof for 'xorBool' with 'False'.
xorBoolLeftId :: LeftIdentity @Bool xorBool False
xorBoolLeftId _ = Refl

-- | Constructive right identity proof for 'xorBool' with 'False'.
xorBoolRightId :: RightIdentity @Bool xorBool False
xorBoolRightId True = Refl
xorBoolRightId False = Refl

-- | Verified associative Boolean conjunction for Accelerate reductions.
boolAndAssoc :: AssocOp Bool
boolAndAssoc = mkVerifiedAssocOp @Bool @andBool andBoolAssoc (A.&&)

-- | Verified associative Boolean disjunction for Accelerate reductions.
boolOrAssoc :: AssocOp Bool
boolOrAssoc = mkVerifiedAssocOp @Bool @orBool orBoolAssoc (A.||)

-- | Verified associative Boolean exclusive-or for Accelerate reductions.
boolXorAssoc :: AssocOp Bool
boolXorAssoc = mkVerifiedAssocOp @Bool @xorBool xorBoolAssoc (A./=)

-- | Verified monoid @(A.&&, A.True_)@ for Accelerate reductions and scans.
boolAndMonoid :: MonoidOp Bool
boolAndMonoid =
    mkVerifiedMonoidOp @Bool @andBool @True
        andBoolAssoc
        andBoolLeftId
        andBoolRightId
        (A.&&)
        (A.constant True)

-- | Verified monoid @(A.||, A.False_)@ for Accelerate reductions and scans.
boolOrMonoid :: MonoidOp Bool
boolOrMonoid =
    mkVerifiedMonoidOp @Bool @orBool @False
        orBoolAssoc
        orBoolLeftId
        orBoolRightId
        (A.||)
        (A.constant False)

-- | Verified monoid @(A./=, A.False_)@ for Accelerate reductions and scans.
boolXorMonoid :: MonoidOp Bool
boolXorMonoid =
    mkVerifiedMonoidOp @Bool @xorBool @False
        xorBoolAssoc
        xorBoolLeftId
        xorBoolRightId
        (A./=)
        (A.constant False)

--------------------------------------------------------------------------------
-- Exact fixed-width machine integer operators
--------------------------------------------------------------------------------

{- | Fixed-width two's-complement integer types whose arithmetic, order, and
bitwise operations form exact associative algebras modulo @2^w@.

See Note [Why IEEE-754 floating-point reduction requires explicit opt-in].
-}
class (A.Num a, A.Ord a, AB.Bits a) => ExactIntRing a

instance ExactIntRing Int
instance ExactIntRing Int8
instance ExactIntRing Int16
instance ExactIntRing Int32
instance ExactIntRing Int64
instance ExactIntRing Word
instance ExactIntRing Word8
instance ExactIntRing Word16
instance ExactIntRing Word32
instance ExactIntRing Word64

-- | Exact associative modular addition on a fixed-width integer type.
sumExactAssoc :: (ExactIntRing a) => AssocOp a
sumExactAssoc = UnsafeAssocOp (+)

-- | Exact associative modular multiplication on a fixed-width integer type.
prodExactAssoc :: (ExactIntRing a) => AssocOp a
prodExactAssoc = UnsafeAssocOp (*)

-- | Exact associative minimum on a fixed-width integer type.
minExactAssoc :: (ExactIntRing a) => AssocOp a
minExactAssoc = UnsafeAssocOp A.min

-- | Exact associative maximum on a fixed-width integer type.
maxExactAssoc :: (ExactIntRing a) => AssocOp a
maxExactAssoc = UnsafeAssocOp A.max

-- | Exact additive monoid @(+, 0)@ on a fixed-width integer type.
sumExactMonoid :: (ExactIntRing a) => MonoidOp a
sumExactMonoid = UnsafeMonoidOp (+) 0

-- | Exact multiplicative monoid @(*, 1)@ on a fixed-width integer type.
prodExactMonoid :: (ExactIntRing a) => MonoidOp a
prodExactMonoid = UnsafeMonoidOp (*) 1

-- | Exact bitwise AND monoid @(.&., complement zeroBits)@ on a fixed-width integer type.
bitAndExactMonoid :: (ExactIntRing a) => MonoidOp a
bitAndExactMonoid = UnsafeMonoidOp (AB..&.) (AB.complement AB.zeroBits)

-- | Exact bitwise OR monoid @(.|., zeroBits)@ on a fixed-width integer type.
bitOrExactMonoid :: (ExactIntRing a) => MonoidOp a
bitOrExactMonoid = UnsafeMonoidOp (AB..|.) AB.zeroBits

-- | Exact bitwise XOR monoid @(xor, zeroBits)@ on a fixed-width integer type.
bitXorExactMonoid :: (ExactIntRing a) => MonoidOp a
bitXorExactMonoid = UnsafeMonoidOp AB.xor AB.zeroBits

--------------------------------------------------------------------------------
-- Explicit opt-in IEEE-754 floating-point operators
--------------------------------------------------------------------------------

{- | Opt-in floating-point addition operator for parallel 'Float' reductions.
See Note [Why IEEE-754 floating-point reduction requires explicit opt-in].
-}
fastFloatAddAssoc :: AssocOp Float
fastFloatAddAssoc = UnsafeAssocOp (+)

{- | Opt-in floating-point multiplication operator for parallel 'Float' reductions.
See Note [Why IEEE-754 floating-point reduction requires explicit opt-in].
-}
fastFloatMulAssoc :: AssocOp Float
fastFloatMulAssoc = UnsafeAssocOp (*)

{- | Opt-in floating-point additive monoid @(+, 0.0)@ for 'Float'.
See Note [Why IEEE-754 floating-point reduction requires explicit opt-in].
-}
fastFloatAddMonoid :: MonoidOp Float
fastFloatAddMonoid = UnsafeMonoidOp (+) 0.0

{- | Opt-in floating-point multiplicative monoid @(*, 1.0)@ for 'Float'.
See Note [Why IEEE-754 floating-point reduction requires explicit opt-in].
-}
fastFloatMulMonoid :: MonoidOp Float
fastFloatMulMonoid = UnsafeMonoidOp (*) 1.0

{- | Opt-in floating-point addition operator for parallel 'Double' reductions.
See Note [Why IEEE-754 floating-point reduction requires explicit opt-in].
-}
fastDoubleAddAssoc :: AssocOp Double
fastDoubleAddAssoc = UnsafeAssocOp (+)

{- | Opt-in floating-point multiplication operator for parallel 'Double' reductions.
See Note [Why IEEE-754 floating-point reduction requires explicit opt-in].
-}
fastDoubleMulAssoc :: AssocOp Double
fastDoubleMulAssoc = UnsafeAssocOp (*)

{- | Opt-in floating-point additive monoid @(+, 0.0)@ for 'Double'.
See Note [Why IEEE-754 floating-point reduction requires explicit opt-in].
-}
fastDoubleAddMonoid :: MonoidOp Double
fastDoubleAddMonoid = UnsafeMonoidOp (+) 0.0

{- | Opt-in floating-point multiplicative monoid @(*, 1.0)@ for 'Double'.
See Note [Why IEEE-754 floating-point reduction requires explicit opt-in].
-}
fastDoubleMulMonoid :: MonoidOp Double
fastDoubleMulMonoid = UnsafeMonoidOp (*) 1.0

{- | Escape hatch for an approximately associative custom Accelerate operator.
The caller assumes responsibility for parallel tree regrouping semantics.
-}
unsafeApproxAssocOp :: (A.Exp a -> A.Exp a -> A.Exp a) -> AssocOp a
unsafeApproxAssocOp = UnsafeAssocOp

{- | Escape hatch for an approximately associative custom Accelerate monoid.
The caller assumes responsibility for parallel tree regrouping semantics.
-}
unsafeApproxMonoidOp :: (A.Exp a -> A.Exp a -> A.Exp a) -> A.Exp a -> MonoidOp a
unsafeApproxMonoidOp = UnsafeMonoidOp
