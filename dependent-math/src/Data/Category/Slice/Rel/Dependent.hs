{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Objects ('SObj') and morphisms ('SHom') of the slice category over an
object @x@, with the laws as relation parameters.

See Note [Slices as a positivity workaround].

See Note [Slices by relations].
-}
module Data.Category.Slice.Rel.Dependent (
    SObj (..),
    SHom (..),
) where

import Data.Kind (Type)
import Data.Type.Equality.Dependent (Inspect (..))

{- Note [Slices as a positivity workaround]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The modules @Data.Category.Slice.Rel.*@ work around the strict positivity
rule for open type families. They provide slice categories compatible
with the totality checker alongside the @Category@ class in
"Data.Category.Dependent".

Without positivity modulo instances for open type families, datatypes
that store an open family such as @EqMor@ (wrapping @MorEq@) are not
strictly positive under the totality checker, so functions that build or
match @MkEqMor@ fail totality. Thus these modules use a relation-indexed
category interface: a slice object holds its domain and arrow through
'Inspect', the commuting triangle is a relation parameter, and the laws
use the bare family @MorEq@ (Note [Slices by relations]).

When GHC supports positivity modulo open type-family instances, or when
"Data.Category.Dependent" adopts a strictly positive category interface,
the slice library can move directly onto @Category@. Each module of the
slice library refers to this Note.
-}

{- Note [Slices by relations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This design follows the pattern of Note [Existentials in applicative
morphisms] in "Data.Algebra.Combinatory.Morphism.Dependent": the laws
are relation parameters, and retained values are existentials. Each
datatype is strictly positive, so each function can be total. Three
limits of the compiler shape it:

  * The laws of @GenCat@ in "Data.Category.Functor.Dependent" use the newtype @EqMor@ over
    the open family @MorEq@. A constructor field that mentions an open
    family at a generic @hom@, where the family does not reduce, counts
    as an occurrence of each type constructor. Thus @EqMor@ is not
    positive, and a function that builds or matches @MkEqMor@ is not
    total. No generic datatype here mentions @MorEq@ or @EqMor@. A class
    method can state a law with the bare family @MorEq@ (see
    "Data.Category.Slice.Rel.Bare.Dependent"). At a concrete category
    where @MorEq@ reduces (for example to @ThinEq@ at @NatLECat@), a
    field with @MorEq@ is positive.

  * A constructor cannot retain a field @foreach (p :: hom a x)@ when
    @hom@ is a parameter (GHC-83605). Thus an object holds its domain and
    its arrow through 'Inspect', and a morphism holds its arrow in the
    same way.

  * A term function cannot be an unapplied type argument (GHC-45510).
    Thus the composition of the base category is not a type parameter.
    It is a graph relation and an evaluator that returns 'Exists' (see
    "Data.Category.Slice.Rel.Composite.Dependent").

An object of the slice over @x@ is an arrow @p : a -> x@. A morphism from
@p : a -> x@ to @q : b -> x@ is an arrow @m : a -> b@ with a proof of
@tri p q m@: the triangle @q . m = p@ commutes. The relation @tri@ is a
parameter. A thin category can use a relation without fields.
-}

{- | An object of the slice over @x@: a domain @a@ and an arrow
@p : a -> x@, both retained through 'Inspect'.
See Note [Slices by relations].
-}
type SObj :: forall {obj :: Type}. (obj -> obj -> Type) -> obj -> Type
data SObj hom x where
    MkSObj ::
        forall {obj :: Type} (hom :: obj -> obj -> Type) (x :: obj) (a :: obj) (p :: hom a x).
        Inspect a ->
        Inspect p ->
        SObj hom x

{- | A morphism of the slice over @x@: an arrow @m@ between the domains,
retained through 'Inspect', with a proof of the triangle relation @tri@.
See Note [Slices by relations].
-}
type SHom ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) (x :: obj) ->
    (forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type) ->
    SObj hom x ->
    SObj hom x ->
    Type
data SHom hom x tri s t where
    MkSHom ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (x :: obj)
            (tri :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type)
            (a :: obj)
            (b :: obj)
            (p :: hom a x)
            (q :: hom b x)
            (ea :: Inspect a)
            (ep :: Inspect p)
            (eb :: Inspect b)
            (eq :: Inspect q)
            (m :: hom a b).
        Inspect m ->
        tri p q m ->
        SHom hom x tri (MkSObj ea ep) (MkSObj eb eq)
