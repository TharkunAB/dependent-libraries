{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}

module Main (main) where

import Control.Monad.Error.Class.Dependent (
    ErrorThrowOp,
    LawfulMonadError (..),
    LawfulMonadErrorCore (..),
 )
import Control.Monad.Lawful.Dependent (
    Identity (..),
    LawfulMonad (mPureW),
    LawfulMonadCore (..),
    MonadSpec,
    PureFun,
    PureOp,
    mSeq,
    runIdentity,
 )
import Control.Monad.Reader.Class.Dependent (
    LawfulMonadReader (..),
    LawfulMonadReaderCore (..),
    mAsk,
    mrAskBindDrop,
    mrAskLocal,
 )
import Control.Monad.State.Class.Dependent (
    LawfulMonadState (..),
    LawfulMonadStateCore (..),
    mModify,
 )
import Control.Monad.Trans.Except.Dependent (
    ExceptT (..),
    ExceptTEq (..),
    runExceptT,
 )
import Control.Monad.Trans.Reader.Dependent (
    ReaderT (..),
    ReaderTEq (..),
    runReaderT,
 )
import Control.Monad.Trans.State.Dependent (
    StateT (..),
    StateTEq (..),
    runStateT,
 )
import Control.Monad.Trans.Writer.Dependent (
    WriterT (..),
    WriterTEq (..),
    runWriterT,
 )
import Control.Monad.Writer.Class.Dependent (
    LawfulMonadWriter (..),
    LawfulMonadWriterCore (..),
    mTell,
    mwListenPure,
    mwListenTell,
    mwTellAppend,
    mwTellMempty,
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Prelude (Bool (..), Either (..), IO, String, error, pure, putStrLn, ($), (<>), (==))

assertBool :: String -> Bool -> IO ()
assertBool _ True = pure ()
assertBool label False = error ("Assertion failed: " <> label)

-- | Polymorphic mtl computation using all four lawful capabilities simultaneously.
polyProgram ::
    forall m.
    ( LawfulMonadReaderCore Nat m
    , LawfulMonadStateCore Nat m
    , LawfulMonadErrorCore Bool m
    , LawfulMonadWriterCore [Nat] m
    ) =>
    m (Nat, [Nat])
polyProgram =
    mBind (mLocal Succ mAsk) $ \env ->
        mBind mGet $ \st0 ->
            mSeq (mPut (plus st0 env))
                $ mBind
                    ( mListen
                        ( mSeq (mTell [env]) $
                            mCatchError
                                (mSeq (mThrowError True) (mPure Zero))
                                (\b -> mSeq (mTell [st0]) (mPure (case b of True -> Succ Zero; False -> Zero)))
                        )
                    )
                $ \(delta, localLog) ->
                    mSeq (mModify (plus delta)) $
                        mBind mGet (\finalSt -> mPure (finalSt, localLog))

-- | Stack A: Reader -> State -> Except -> Writer -> Identity.
type StackA = ReaderT Nat (StateT Nat (ExceptT Bool (WriterT [Nat] Identity)))

runStackA :: StackA a -> Nat -> Nat -> (Either Bool (a, Nat), [Nat])
runStackA comp env st0 =
    runIdentity (runWriterT (runExceptT (runStateT (runReaderT comp env) st0)))

-- | Stack B: Writer -> Except -> State -> Reader -> Identity (reversed layering).
type StackB = WriterT [Nat] (ExceptT Bool (StateT Nat (ReaderT Nat Identity)))

runStackB :: StackB a -> Nat -> Nat -> (Either Bool (a, [Nat]), Nat)
runStackB comp env st0 =
    runIdentity (runReaderT (runStateT (runExceptT (runWriterT comp)) st0) env)

-- | Read state after handling a failure that followed a state write and a log entry.
rollbackProgram ::
    forall m.
    (LawfulMonadStateCore Nat m, LawfulMonadErrorCore Bool m, LawfulMonadWriterCore [Nat] m) =>
    Nat ->
    m Nat
rollbackProgram st =
    mCatchError
        (mSeq (mPut st) (mSeq (mTell [st]) (mThrowError True)))
        (\_ -> mGet)

-- | Witness equality in StackA at concrete inputs.
checkEqA ::
    forall a (x :: MonadSpec StackA a) (y :: MonadSpec StackA a).
    ReaderTEq Nat (StateT Nat (ExceptT Bool (WriterT [Nat] Identity))) a x y ->
    Nat ->
    Nat ->
    [Nat] ->
    IO ()
checkEqA (MkReaderTEq r) env st acc =
    case r env of
        MkStateTEq s -> case s st of
            MkExceptTEq (MkWriterTEq w) -> case w acc of
                Refl -> pure ()

-- | Witness equality in StackB at concrete inputs.
checkEqB ::
    forall a (x :: MonadSpec StackB a) (y :: MonadSpec StackB a).
    WriterTEq [Nat] (ExceptT Bool (StateT Nat (ReaderT Nat Identity))) a x y ->
    Nat ->
    Nat ->
    [Nat] ->
    IO ()
checkEqB (MkWriterTEq w) env st acc =
    case w acc of
        MkExceptTEq (MkStateTEq s) -> case s st of
            MkReaderTEq r -> case r env of
                Refl -> pure ()

main :: IO ()
main = do
    let one = Succ Zero
        two = Succ one
        three = Succ two
        four = Succ three
        five = Succ four
        nilNat :: [Nat]
        nilNat = []
        l1 :: [Nat]
        l1 = [one]
        l2 :: [Nat]
        l2 = [two]

    -- Run the exact same polymorphic program on both 5-layer stack permutations
    assertBool
        "StackA polymorphic execution"
        (runStackA polyProgram two one == (Right ((five, [three, one]), five), [three, one]))
    assertBool
        "StackB polymorphic execution"
        (runStackB polyProgram two one == (Right ((five, [three, one]), [three, one]), five))

    let passProgram :: StackA Nat
        passProgram =
            mSeq (mTell [three, one]) $
                mPass (mSeq (mPut two) (mSeq (mTell [one]) (mPure (four, \_ -> [two]))))
    assertBool
        "StackA pass changes only the local log and preserves the state write"
        (runStackA passProgram three one == (Right (four, two), [three, one, two]))
    assertBool
        "StackA catch restores state and keeps the log entry"
        (runStackA (rollbackProgram two) three one == (Right (one, one), [two]))
    assertBool
        "StackB catch keeps state and restores the log"
        (runStackB (rollbackProgram two) three one == (Right (two, []), two))

    -- Verify all four capability law families on StackA (Reader outer, Writer deepest)
    checkEqA (mrLocalId @Nat @StackA (type (PureOp StackA Nat two))) two one nilNat
    checkEqA (mrLocalComp @Nat @StackA (type Succ) (type Succ) (type (PureOp StackA Nat two))) two one nilNat
    checkEqA (mrAskLocal @Nat @StackA @Succ) two one nilNat
    checkEqA (mrAskBindDrop @Nat @StackA @Nat @(PureOp StackA Nat two)) two one nilNat
    checkEqA (msPutPut @Nat @StackA one two) two one nilNat
    checkEqA (msPutGet @Nat @StackA two) two one nilNat
    checkEqA (msGetPut @Nat @StackA) two one nilNat
    checkEqA (msGetGet (type (\a b -> PureOp StackA Nat (plus a b)))) two one nilNat
    checkEqA (meThrowBind (type (PureFun StackA Nat)) True) two one nilNat
    checkEqA (meCatchPure (type (\_ -> PureOp StackA Nat Zero)) two) two one nilNat
    checkEqA (meCatchThrow (type (\_ -> PureOp StackA Nat one)) True) two one nilNat
    checkEqA
        (meCatchAssoc (type (\_ -> ErrorThrowOp Bool StackA Nat False)) (type (\_ -> PureOp StackA Nat three)) (type (PureOp StackA Nat two)) (mPureW @StackA two))
        two
        one
        nilNat
    checkEqA (mwTellMempty @[Nat] @StackA) two one nilNat
    checkEqA (mwTellAppend @[Nat] @StackA l1 l2) two one nilNat
    checkEqA (mwListenPure @[Nat] @StackA @Nat @two) two one nilNat
    checkEqA (mwListenTell @[Nat] @StackA l1) two one nilNat
    checkEqA (mwPassPureId @[Nat] @StackA two) two one nilNat

    -- Verify all four capability law families on StackB (Writer outer, Reader deepest)
    checkEqB (mrLocalId @Nat @StackB (type (PureOp StackB Nat two))) two one nilNat
    checkEqB (mrLocalComp @Nat @StackB (type Succ) (type Succ) (type (PureOp StackB Nat two))) two one nilNat
    checkEqB (mrAskLocal @Nat @StackB @Succ) two one nilNat
    checkEqB (mrAskBindDrop @Nat @StackB @Nat @(PureOp StackB Nat two)) two one nilNat
    checkEqB (msPutPut @Nat @StackB one two) two one nilNat
    checkEqB (msPutGet @Nat @StackB two) two one nilNat
    checkEqB (msGetPut @Nat @StackB) two one nilNat
    checkEqB (msGetGet (type (\a b -> PureOp StackB Nat (plus a b)))) two one nilNat
    checkEqB (meThrowBind (type (PureFun StackB Nat)) True) two one nilNat
    checkEqB (meCatchPure (type (\_ -> PureOp StackB Nat Zero)) two) two one nilNat
    checkEqB (meCatchThrow (type (\_ -> PureOp StackB Nat one)) True) two one nilNat
    checkEqB
        (meCatchAssoc (type (\_ -> ErrorThrowOp Bool StackB Nat False)) (type (\_ -> PureOp StackB Nat three)) (type (PureOp StackB Nat two)) (mPureW @StackB two))
        two
        one
        nilNat
    checkEqB (mwTellMempty @[Nat] @StackB) two one nilNat
    checkEqB (mwTellAppend @[Nat] @StackB l1 l2) two one nilNat
    checkEqB (mwListenPure @[Nat] @StackB @Nat @two) two one nilNat
    checkEqB (mwListenTell @[Nat] @StackB l1) two one nilNat
    checkEqB (mwPassPureId @[Nat] @StackB two) two one nilNat

    putStrLn "dependent-mtl-laws: ok"
