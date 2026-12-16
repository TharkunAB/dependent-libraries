{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}

module Main (main) where

import Control.Monad.Chain.Dependent (
    bindDecEither,
    bindDecMaybe,
    bindEitherDep2,
    bindExceptTDep,
    bindMaybeDep2,
    bindSigmaEitherDep,
    bindSigmaMaybeDep,
    decToEither,
    decToMaybe,
    guardEither,
    guardMaybe,
    mapErrorEither,
    noteMaybe,
    withEitherDep,
    withMaybeDep,
    withSigmaMaybeDep,
    (>>=!),
    (>>=?),
 )
import Control.Monad.Lawful.Dependent (
    BindOp,
    EitherWitness (..),
    Identity (..),
    IdentitySpec (..),
    IdentityWitness (..),
    LawfulMonad (..),
    LawfulMonadCore (..),
    LawfulMonadTrans (..),
    LawfulMonadTransCore (..),
    MaybeWitness (..),
    PureFun,
    PureOp,
    mSeq,
    runIdentity,
 )
import Control.Monad.Trans.Except.Dependent (
    ExceptT (..),
    ExceptTEq (..),
    ExceptTSpec (..),
    ExceptTWitness (..),
    catchAssoc,
    catchE,
    catchPure,
    catchThrow,
    decExceptT,
    exceptT,
    guardExceptT,
    hoistEither,
    hoistEitherLeft,
    hoistEitherRight,
    noteExceptJust,
    noteExceptNothing,
    noteExceptT,
    runExceptT,
    throwBind,
    throwE,
    withExceptComp,
    withExceptId,
    withExceptPure,
    withExceptT,
    withExceptThrow,
 )
import Control.Monad.Trans.Identity.Dependent (
    IdentityT (..),
    IdentityTEq (..),
    IdentityTSpec (..),
    IdentityTWitness (..),
    runIdentityT,
 )
import Control.Monad.Trans.Reader.Dependent (
    ReaderT (..),
    ReaderTEq (..),
    ReaderTSpec (..),
    ReaderTWitness (..),
    ask,
    askBindDrop,
    askLocal,
    local,
    localComp,
    localId,
    runReaderT,
 )
import Control.Monad.Trans.State.Dependent (
    StateT (..),
    StateTEq (..),
    StateTSpec (..),
    StateTWitness (..),
    get,
    getGet,
    getPut,
    modify,
    put,
    putGet,
    putPut,
    runStateT,
 )
import Control.Monad.Trans.Writer.Dependent (
    MappendOp,
    PassAccPair,
    PassOp,
    TellOp,
    TellSeq,
    UnWriterTSpec,
    WriterT (..),
    WriterTEq (..),
    WriterTSpec,
    WriterTWitness (..),
    execWriterT,
    listen,
    listenPure,
    listenTell,
    pass,
    passPureId,
    runWriterT,
    tell,
    tellAppend,
    tellMempty,
 )
import Data.Bool.Dependent (not (..))
import Data.Decision (DecEq (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Data.Vec.Dependent (SomeVec, Vec (..), replicateVec, toListVec)
import Prelude (Bool (..), Either (..), IO, Maybe (..), String, error, id, pure, putStrLn, ($), (&&), (<>), (==))

assertBool :: String -> Bool -> IO ()
assertBool _ True = pure ()
assertBool label False = error ("Assertion failed: " <> label)

type Stack = StateT Nat (ExceptT Bool (ReaderT Nat Identity))

-- | Run a 4-layer stacked computation reading environment, updating state, and catching an error.
runStack :: Stack a -> Nat -> Nat -> Either Bool (a, Nat)
runStack comp st0 env =
    runIdentity (runReaderT (runExceptT (runStateT comp st0)) env)

sampleStack :: Stack Nat
sampleStack =
    mBind (tLift (tLift ask)) $ \env ->
        mBind get $ \st0 ->
            mSeq (put (plus st0 env))
                $ mBind
                    ( tLift
                        ( catchE
                            (mSeq (throwE True) (mPure Zero))
                            (\b -> mPure (case b of True -> Succ Zero; False -> Zero))
                        )
                    )
                $ \delta ->
                    mSeq (modify (plus delta)) get

type RCompSpec :: ReaderTSpec Nat Identity Nat
type RCompSpec = MkReaderTSpec (\env -> MkIdentitySpec (plus env (Succ Zero)))

rCompSpecW :: ReaderTWitness Nat Identity Nat RCompSpec
rCompSpecW = ReaderTW (\env -> IdW (plus env (Succ Zero)))

type SCompSpec :: StateTSpec Nat Identity Nat
type SCompSpec = MkStateTSpec (\st -> MkIdentitySpec '(st, Succ st))

sCompSpecW :: StateTWitness Nat Identity Nat SCompSpec
sCompSpecW = StateTW (\st -> IdW (st, Succ st))

-- | Replace the local log with a single False entry.
type ReplacePassLog :: [Bool] %U -> [Bool]
type ReplacePassLog = \_ -> '[False]

-- | Emit a log entry before returning the given result.
type EmitSpec :: forall a -> [Bool] -> a -> WriterTSpec [Bool] Identity a
type EmitSpec a w x =
    BindOp (WriterT [Bool] Identity) () a
        (TellOp @[Bool] @Identity w)
        (TellSeq @[Bool] @Identity @a (PureOp (WriterT [Bool] Identity) a x))

-- | Transform the local log and keep the prefix in the result of the pass step.
passLocalLog ::
    foreach (acc :: [Bool]) ->
    PureOp Identity (Bool, [Bool]) (PassAccPair [Bool] Bool acc '( '(True, ReplacePassLog), '[True]))
        :~: PureOp Identity (Bool, [Bool]) '(True, MappendOp [Bool] acc '[False])
passLocalLog _ = Refl

main :: IO ()
main = do
    let one = Succ Zero
        two = Succ one
        three = Succ two

    -- Base monads: Identity, Maybe, Either
    case ( mLeftId two (type (PureFun Identity Nat))
         , mRightId @Identity @Nat (type (MkIdentitySpec two)) (IdW two)
         , mAssoc (type (PureFun Identity Nat)) (type (PureFun Identity Nat)) (type (MkIdentitySpec two)) (IdW two)
         , mLeftId two (type (PureFun Maybe Nat))
         , mRightId @Maybe @Nat (type (Just two)) (JustW two)
         , mRightId @Maybe @Nat (type (Nothing :: Maybe Nat)) NothingW
         , mLeftId two (type (PureFun (Either Bool) Nat))
         , mRightId @(Either Bool) @Nat (type (Left True :: Either Bool Nat)) (LeftW True)
         , mRightId @(Either Bool) @Nat (type (Right two :: Either Bool Nat)) (RightW two)
         ) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()

    -- IdentityT monad and transformer laws
    let idTComp = MkIdentityT (Just two)
    case ( mLeftId two (type (PureFun (IdentityT Maybe) Nat))
         , mRightId @(IdentityT Maybe) @Nat (type (MkIdentityTSpec (Just two))) (IdentityTW (JustW two))
         , liftReturn @IdentityT @Maybe two
         , liftBind @IdentityT (type (PureFun Maybe Nat)) (type (Just two)) (JustW two)
         ) of
        (MkIdentityTEq Refl, MkIdentityTEq Refl, MkIdentityTEq Refl, MkIdentityTEq Refl) -> pure ()
    assertBool "IdentityT run" (runIdentityT (mBind idTComp (\n -> mPure (Succ n))) == Just three)

    -- ReaderT monad, transformer, and Reader algebraic laws
    case ( mLeftId two (type (PureFun (ReaderT Nat Identity) Nat))
         , mRightId @(ReaderT Nat Identity) @Nat (type RCompSpec) rCompSpecW
         , liftReturn @(ReaderT Nat) @Identity two
         , liftBind @(ReaderT Nat) (type (PureFun Identity Nat)) (type (MkIdentitySpec two)) (IdW two)
         , localId @Nat @Identity @Nat @RCompSpec
         , localComp @Nat @Identity @Nat @Succ @Succ @RCompSpec
         , askBindDrop @Nat @Identity @Nat @RCompSpec
         ) of
        ( MkReaderTEq f1
            , MkReaderTEq f2
            , MkReaderTEq f3
            , MkReaderTEq f4
            , MkReaderTEq f5
            , MkReaderTEq f6
            , MkReaderTEq f8
            ) ->
                case (f1 two, f2 two, f3 two, f4 two, f5 two, f6 two, f8 two) of
                    (Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()
    case askLocal @Nat @Identity @Succ of
        MkReaderTEq f7 -> case f7 two of Refl -> pure ()
    assertBool "ReaderT local ask" (runIdentity (runReaderT (local Succ ask) two) == three)

    -- StateT monad, transformer, and Put-Get laws
    case ( mLeftId two (type (PureFun (StateT Nat Identity) Nat))
         , mRightId @(StateT Nat Identity) @Nat (type SCompSpec) sCompSpecW
         , liftReturn @(StateT Nat) @Identity two
         , liftBind @(StateT Nat) (type (PureFun Identity Nat)) (type (MkIdentitySpec two)) (IdW two)
         , putPut @Nat @Identity one two
         , putGet @Nat @Identity two
         , getPut @Nat @Identity
         , getGet @Nat @Identity @Nat @(\a b -> MkStateTSpec (\st -> MkIdentitySpec '(plus a b, st)))
         ) of
        ( MkStateTEq g1
            , MkStateTEq g2
            , MkStateTEq g3
            , MkStateTEq g4
            , MkStateTEq g5
            , MkStateTEq g6
            , MkStateTEq g7
            , MkStateTEq g8
            ) ->
                case (g1 one, g2 one, g3 one, g4 one, g5 one, g6 one, g7 one, g8 one) of
                    (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()
    assertBool
        "StateT put+get"
        (runIdentity (runStateT (mSeq (put two) get) Zero) == (two, two))

    -- ExceptT monad, transformer, and Exception algebraic laws
    let eComp :: ExceptT Bool Identity Nat
        eComp = MkExceptT (MkIdentity (Right two))
        eCompW :: ExceptTWitness Bool Identity Nat (MkExceptTSpec (MkIdentitySpec (Right two)))
        eCompW = ExceptTW (IdW (Right two))
    case ( mLeftId two (type (PureFun (ExceptT Bool Identity) Nat))
         , mRightId @(ExceptT Bool Identity) @Nat (type (MkExceptTSpec (MkIdentitySpec (Right two)))) eCompW
         , liftReturn @(ExceptT Bool) @Identity two
         , liftBind @(ExceptT Bool) (type (PureFun Identity Nat)) (type (MkIdentitySpec two)) (IdW two)
         , throwBind @Bool @Identity @Nat @Nat @(PureFun (ExceptT Bool Identity) Nat) True
         , catchPure @Bool @Identity @Nat @(\_ -> MkExceptTSpec (MkIdentitySpec (Right Zero))) two
         , catchThrow @Bool @Identity @Nat @(\_ -> MkExceptTSpec (MkIdentitySpec (Right one))) True
         , catchAssoc
            @Bool
            @Identity
            @Nat
            @(\_ -> MkExceptTSpec (MkIdentitySpec (Left False)))
            @(\_ -> MkExceptTSpec (MkIdentitySpec (Right three)))
            @(MkExceptTSpec (MkIdentitySpec (Right two)))
            eCompW
         ) of
        ( MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            ) -> pure ()
    -- Structured-error ExceptT laws (withExceptT, noteExceptT, hoistEither)
    case ( withExceptPure @Bool @Bool @Identity @Nat @not two
         , withExceptThrow @Bool @Bool @Identity @Nat @not True
         , withExceptId @Bool @Identity @Nat @(MkExceptTSpec (MkIdentitySpec (Right two))) eCompW
         , withExceptComp @Bool @Bool @Bool @Identity @Nat @not @not @(MkExceptTSpec (MkIdentitySpec (Right two))) eCompW
         , noteExceptNothing @Bool @Identity @Nat True
         , noteExceptJust @Bool @Identity @Nat True two
         , hoistEitherLeft @Bool @Identity @Nat True
         , hoistEitherRight @Bool @Identity @Nat two
         ) of
        ( MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            ) -> pure ()
    assertBool
        "withExceptT/noteExceptT/hoistEither/decExceptT/guardExceptT/exceptT"
        ( runIdentity (runExceptT (withExceptT not (noteExceptT True (Nothing :: Maybe Nat)))) == Left False
            && runIdentity (runExceptT (hoistEither (Right two :: Either Bool Nat))) == Right two
            && runIdentity (runExceptT (decExceptT True (decEq two two))) == Right Refl
            && runIdentity (runExceptT (guardExceptT True False)) == Left True
            && runIdentity (exceptT (\_ -> MkIdentity Zero) (\n -> MkIdentity (Succ n)) eComp) == three
        )

    -- Retained-argument-friendly Maybe / Either / Sigma / Dec / ExceptT chaining
    let maybeChain :: Maybe [Nat]
        maybeChain =
            Just two >>=? \n ->
                Just one >>=? \k ->
                    bindDecMaybe (decEq (plus n k) three) $ \Refl ->
                        Just (toListVec (replicateVec n k))
        eitherChain :: Either String [Nat]
        eitherChain =
            noteMaybe "missing n" (Just two) >>=! \n ->
                noteMaybe "missing k" (Just one) >>=! \k ->
                    bindDecEither "sum mismatch" (decEq (plus n k) three) $ \Refl ->
                        Right (toListVec (replicateVec n k))
        sigmaMaybe :: Maybe (SomeVec Nat)
        sigmaMaybe = Just (Pair two (VCons one (VCons two VNil)))
        sigmaEither :: Either String (SomeVec Nat)
        sigmaEither = Right (Pair two (VCons one (VCons two VNil)))
        exceptChain :: ExceptT String Identity [Nat]
        exceptChain =
            bindExceptTDep (noteExceptT "missing" (Just two)) $ \n ->
                bindExceptTDep (decExceptT "neq" (decEq n two)) $ \Refl ->
                    mPure (toListVec (replicateVec n one))
    assertBool "bindMaybeDep chain" (maybeChain == Just [one, one])
    assertBool "bindMaybeDep2" (bindMaybeDep2 (Just two) (Just one) (\n k -> Just (toListVec (replicateVec n k))) == Just [one, one])
    assertBool "withMaybeDep" (withMaybeDep (Just two) [] (\n -> toListVec (replicateVec n Zero)) == [Zero, Zero])
    assertBool "guardMaybe / decToMaybe" (guardMaybe True == Just () && decToMaybe (decEq two two) == Just Refl)
    assertBool "bindEitherDep chain" (eitherChain == Right [one, one])
    assertBool "bindEitherDep2" (bindEitherDep2 (Right two :: Either String Nat) (Right one) (\n k -> Right (toListVec (replicateVec n k))) == Right [one, one])
    assertBool "withEitherDep / mapErrorEither" (withEitherDep (mapErrorEither (<> "!") (Left "err" :: Either String Nat)) (\e -> e) (\_ -> "") == "err!")
    assertBool "guardEither / decToEither" (guardEither "bad" False == Left "bad" && decToEither "neq" (decEq one two) == Left "neq")
    assertBool "withSigmaMaybeDep" (withSigmaMaybeDep sigmaMaybe [] (\n v -> toListVec (replicateVec n (case v of VCons x _ -> x; VNil -> Zero))) == [one, one])
    assertBool "bindSigmaMaybeDep" (bindSigmaMaybeDep sigmaMaybe (\n v -> Just (toListVec (replicateVec n (case v of VCons x _ -> x; VNil -> Zero)))) == Just [one, one])
    assertBool "bindSigmaEitherDep" (bindSigmaEitherDep sigmaEither (\n v -> Right (toListVec (replicateVec n (case v of VCons x _ -> x; VNil -> Zero)))) == Right [one, one])
    assertBool "bindExceptTDep" (runIdentity (runExceptT exceptChain) == Right [one, one])

    -- 4-layer composed stack: StateT Nat (ExceptT Bool (ReaderT Nat Identity))
    assertBool "4-layer stack execution" (runStack sampleStack one two == Right (Succ three, Succ three))
    case ( mRightId @Stack @Nat (type (PureOp Stack Nat two)) (mPureW @Stack two)
         , putGet @Nat @(ExceptT Bool (ReaderT Nat Identity)) two
         , getPut @Nat @(ExceptT Bool (ReaderT Nat Identity))
         ) of
        (MkStateTEq s1, MkStateTEq s2, MkStateTEq s3) ->
            case (s1 one, s2 one, s3 one) of
                (MkExceptTEq (MkReaderTEq r1), MkExceptTEq (MkReaderTEq r2), MkExceptTEq (MkReaderTEq r3)) ->
                    case (r1 two, r2 two, r3 two) of
                        (Refl, Refl, Refl) -> pure ()

    -- WriterT monad, transformer, and Writer algebraic laws
    let nilNat :: [Nat]
        nilNat = []
        l1 :: [Nat]
        l1 = [one]
        l2 :: [Nat]
        l2 = [two]
        l3 :: [Nat]
        l3 = [three]
        wCompW :: WriterTWitness [Nat] Identity Nat (PureOp (WriterT [Nat] Identity) Nat two)
        wCompW = mPureW @(WriterT [Nat] Identity) two
    case ( mLeftId two (type (PureFun (WriterT [Nat] Identity) Nat))
         , mRightId @(WriterT [Nat] Identity) @Nat (type (PureOp (WriterT [Nat] Identity) Nat two)) wCompW
         , mAssoc
            (type (PureFun (WriterT [Nat] Identity) Nat))
            (type (PureFun (WriterT [Nat] Identity) Nat))
            (type (PureOp (WriterT [Nat] Identity) Nat two))
            wCompW
         , liftReturn @(WriterT [Nat]) @Identity two
         , liftBind @(WriterT [Nat]) (type (PureFun Identity Nat)) (type (MkIdentitySpec two)) (IdW two)
         , tellMempty @[Nat] @Identity
         , tellAppend @[Nat] @Identity l1 l2
         , listenPure @[Nat] @Identity @Nat @two
         , listenTell @[Nat] @Identity l1
         , passPureId @[Nat] @Identity @Nat @two
         , tellAppend @Nat @Identity one two
         ) of
        ( MkWriterTEq w1
            , MkWriterTEq w2
            , MkWriterTEq w3
            , MkWriterTEq w4
            , MkWriterTEq w5
            , MkWriterTEq w6
            , MkWriterTEq w7
            , MkWriterTEq w8
            , MkWriterTEq w9
            , MkWriterTEq w10
            , MkWriterTEq w11
            ) ->
                case ( w1 nilNat
                     , w2 nilNat
                     , w3 nilNat
                     , w4 nilNat
                     , w5 nilNat
                     , w6 nilNat
                     , w7 l3
                     , w8 l3
                     , w9 l3
                     , w10 l3
                     , w11 three
                     ) of
                    (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()
    assertBool
        "WriterT tell+listen"
        (runIdentity (runWriterT (listen (mSeq (tell l1) (mSeq (tell l2) (mPure three))))) == ((three, [one, two]), [one, two]))
    assertBool
        "WriterT execWriterT"
        (runIdentity (execWriterT (mSeq (tell one) (tell two))) == three)
    assertBool
        "WriterT pass"
        (runIdentity (runWriterT (pass (mSeq (tell l1) (mPure (two, id))))) == (two, [one]))

    case
        ( passLocalLog ::
            foreach (acc :: [Bool]) ->
            UnWriterTSpec
                (PassOp @[Bool] @Identity @Bool (EmitSpec (Bool, [Bool] %U -> [Bool]) '[True] '(True, ReplacePassLog)))
                acc
                :~: UnWriterTSpec (EmitSpec Bool '[False] True) acc
        )
            [True, False]
      of
        Refl -> pure ()
    let localAction = mSeq (tell [True]) (mPure (True, \_ -> [False]))
    assertBool
        "WriterT pass changes only the local log"
        (runIdentity (runWriterT (mSeq (tell [True, False]) (pass localAction))) == (True, [True, False, False]))

    -- 5-layer stack with WriterT over Stack
    let wStack :: WriterT [Nat] Stack Nat
        wStack = mSeq (tell l1) (mBind (tLift sampleStack) (\r -> mSeq (tell [r]) (mPure r)))
    assertBool
        "5-layer stack execution"
        (runStack (runWriterT wStack) one two == Right ((Succ three, [one, Succ three]), Succ three))
    case tellAppend @[Nat] @Stack l1 l2 of
        MkWriterTEq wf -> case wf l3 of
            MkStateTEq sf -> case sf one of
                MkExceptTEq (MkReaderTEq rf) -> case rf two of
                    Refl -> pure ()

    putStrLn "dependent-transformers-laws: ok"
