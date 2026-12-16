{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}

module ZetaObservationProperties (zetaObservationProperties) where

import Data.Logic.Adjoint.DependentLNL.Dependent
import Data.Logic.Adjoint.Herbelin.Dependent (Env (..))
import Data.Nat.Dependent (Nat (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.QuickCheck qualified as QC

-- | The current exit and two distinguishable ambient exits.
data Exit = Here | External0 | External1
    deriving (Eq, Show)

-- | The proof values in the test fragment.
data Proof = Unit | Pair Bool Proof
    deriving (Eq, Show)

-- | The selected exit and the proof it received.
data Observation = Observed Exit Proof
    deriving (Eq, Show)

-- | An observation or an explicit error in the test model.
type Answer = Either String Observation

-- | A continuation in the test model.
type Kont = Value -> Answer

-- | The values needed by the two lets and first-class refutation.
data Value = Domain Bool | ProofValue Proof | Refutation Kont

{- | Evaluate the test fragment with three independent lexical environments.
Looking up a value at runtime does not rename any syntax.
-}
eval :: [Bool] -> [Proof] -> [Kont] -> CComp -> Kont -> Answer
eval ds ps ks term k = case term of
    CReturn p -> evalProof ds ps p >>= k . ProofValue
    CRetDom t -> evalDomain ds t >>= k . Domain
    CLet input body ->
        eval ds ps ks input $ \v -> case v of
            ProofValue proof -> eval ds (proof : ps) ks body k
            _ -> Left "proof let received another kind of value"
    CLetDom input body ->
        eval ds ps ks input $ \v -> case v of
            Domain b -> eval (b : ds) ps ks body k
            _ -> Left "domain let received another kind of value"
    CCallCC body -> eval ds ps (k : ks) body k
    CThrow i input -> at "continuation" i ks >>= eval ds ps ks input
    CRefute i -> at "continuation" i ks >>= k . Refutation
    CApplyNeg neg input ->
        eval ds ps ks neg $ \v -> case v of
            Refutation resume -> eval ds ps ks input resume
            _ -> Left "negative application received another kind of value"
    _ -> Left "computation outside the test fragment"

-- | Read a proof from the proof environment.
evalProof :: [Bool] -> [Proof] -> UPrf -> Either String Proof
evalProof _ ps (UPVar i) = at "proof" i ps
evalProof ds ps (UPPair t p) = Pair <$> evalDomain ds t <*> evalProof ds ps p
evalProof _ _ UPUnit = Right Unit
evalProof _ _ _ = Left "proof outside the test fragment"

-- | Read a Boolean from the domain environment.
evalDomain :: [Bool] -> UTerm -> Either String Bool
evalDomain ds (UVar i) = at "domain" i ds
evalDomain _ (UBool b) = Right b
evalDomain _ _ = Left "domain term outside the test fragment"

-- | Read a lexical slot and report unbound references.
at :: String -> Nat -> [a] -> Either String a
at scope _ [] = Left ("unbound " ++ scope ++ " variable")
at _ Zero (x : _) = Right x
at scope (Succ i) (_ : xs) = at scope i xs

-- | Observe a proof at the selected exit.
exit :: Exit -> Kont
exit tag (ProofValue v) = Right (Observed tag v)
exit _ _ = Left "exit received another kind of value"

-- | Exercise matched and unmatched uses of captured continuations.
data Route = ThrowToCapture | RefuteCapture | RefuteLocal | LocalThrowOfCapturedOperand
    deriving (Eq, Show)

-- | A route, three binder depths, and the ambient and local inputs.
data Example = Example Route Int Int Int Bool Bool Bool Bool
    deriving (Show)

-- | Generate only scoped examples.
genExample :: QC.Gen Example
genExample =
    Example
        <$> QC.elements [ThrowToCapture, RefuteCapture, RefuteLocal, LocalThrowOfCapturedOperand]
        <*> depth
        <*> depth
        <*> depth
        <*> QC.arbitrary
        <*> QC.arbitrary
        <*> QC.arbitrary
        <*> QC.arbitrary
  where
    depth = QC.chooseInt (1, 3)

-- | Remove binders and let the fixture rebuild each reference.
shrinkExample :: Example -> [Example]
shrinkExample (Example route nd np nk d p z q) =
    [Example route n np nk d p z q | n <- [1 .. nd - 1]]
        ++ [Example route nd n nk d p z q | n <- [1 .. np - 1]]
        ++ [Example route nd np n d p z q | n <- [1 .. nk - 1]]

-- | Convert a nonnegative fixture index.
nat :: Int -> Nat
nat n
    | n <= 0 = Zero
    | otherwise = Succ (nat (n - 1))

-- | Return a Boolean witness and its proof.
returnPair :: UTerm -> UPrf -> CComp
returnPair t p = CReturn (UPPair t p)

{- | Scope of the program at the leaf: local captures, zeta capture,
then the two external exits. The next let body has no local capture.
-}
rawTerms :: Example -> (CComp, CComp, Observation)
rawTerms (Example route nd np nk d p z q) =
    ( CLet (CCallCC captured) moved
    , CCallCC (CLet (wrapLetC Zero lifted captured) lifted)
    , expected
    )
  where
    moved = CThrow Zero (returnPair (UVar Zero) (UPVar (Succ Zero)))
    lifted = shiftKCComp Zero moved
    captured =
        foldr
            (\_ -> CLetDom (CRetDom (UBool z)))
            (foldr (\_ -> CLet (returnPair (UBool q) UPUnit)) inside [1 .. np])
            [1 .. nd]
    inside =
        CLet
            (foldr (\_ -> CCallCC) leaf [1 .. nk])
            (CThrow (Succ (Succ Zero)) (returnPair (UBool False) (UPVar Zero)))
    payload = returnPair (UVar (nat nd)) UPUnit
    atCapture = CApplyNeg (CRefute (nat nk)) payload
    leaf = case route of
        ThrowToCapture -> CThrow (nat nk) payload
        RefuteCapture -> atCapture
        RefuteLocal -> CApplyNeg (CRefute Zero) payload
        LocalThrowOfCapturedOperand -> CThrow Zero atCapture
    expected = case route of
        RefuteLocal -> Observed External1 (Pair False (Pair d Unit))
        _ -> Observed External0 (Pair d (Pair p Unit))

-- | Supply the ambient inputs and tagged continuation environment.
observeRaw :: Example -> CComp -> Answer
observeRaw (Example _ _ _ _ d p _ _) c =
    eval [d] [Pair p Unit] [exit External0, exit External1] c (exit Here)

-- | Compare both raw terms with the expected observation.
rawProperty :: QC.Property
rawProperty = QC.checkCoverage $
    QC.forAllShrink genExample shrinkExample $ \example@(Example route nd np nk d p z q) ->
        let (before, after, expected) = rawTerms example
         in QC.cover 15 (route == RefuteCapture) "captured refutation"
                $ QC.cover 15 (route == ThrowToCapture) "captured throw"
                $ QC.cover 15 (route == RefuteLocal) "nonmatching refutation"
                $ QC.cover 15 (route == LocalThrowOfCapturedOperand) "matching use inside nonmatching throw"
                $ QC.cover 15 (nd > 1 && np > 1 && nk > 1) "multiple binders in every scope"
                $ QC.cover 15 (d /= z && p /= q) "ambient and local inputs differ in both scopes"
                $ QC.conjoin [observeRaw example before QC.=== Right expected, observeRaw example after QC.=== Right expected]

{- | Change only the moved throw in the fixed nested refutation.
Its copy below the outer let has different indices.
-}
changeMovedThrow :: CComp -> CComp -> CComp
changeMovedThrow replacement term = case term of
    CLet a b -> CLet (go a) (go b)
    CLetDom a b -> CLetDom (go a) (go b)
    CCallCC body -> CCallCC (go body)
    CApplyNeg neg a -> CApplyNeg (go neg) (go a)
    CThrow (Succ (Succ (Succ Zero))) (CReturn (UPPair (UVar (Succ Zero)) (UPVar (Succ (Succ Zero))))) ->
        replacement
    CThrow i a -> CThrow i (go a)
    _ -> term
  where
    go = changeMovedThrow replacement

-- | Check that each wrong index changes a distinct part of the observation.
captureControls :: QC.Property
captureControls =
    QC.once $
        QC.conjoin
            [ observeRaw example after QC.=== Right expected
            , control "domain captured by local let" External0 False True 3 0 2
            , control "proof captured by local let" External0 True False 3 1 1
            , control "missing receiver slot" Here True True 2 1 2
            , control "extra receiver slot" External1 True True 4 1 2
            ]
  where
    example = Example RefuteCapture 1 1 1 True True False False
    (_, after, expected) = rawTerms example
    control label tag d p kIndex dIndex proofIndex =
        let moved = CThrow (nat kIndex) (returnPair (UVar (nat dIndex)) (UPVar (nat proofIndex)))
         in QC.counterexample label $
                observeRaw example (changeMovedThrow moved after) QC.=== Right (Observed tag (Pair d (Pair p Unit)))

-- | The proof type with a Boolean witness.
type Witness = UFSigma UFTop

-- | The computation type that returns a proof with a Boolean witness.
type Result = CFF Witness

-- | Type a proof return with the supplied domain term.
returnWitness ::
    foreach (t :: UTerm) ->
    HasTypeC g d (CReturn (UPPair t UPUnit)) Result
returnWitness t = HTCReturn (UFSigma UFTop) (UPPair t UPUnit) (HTUPair UFTop t UPUnit HTUUnit)

-- | Run a typed computation with explicit satisfaction evidence.
observeTyped ::
    Bool ->
    Bool ->
    HasTypeC '[Witness] '[Result, Result] c Result ->
    Observation
observeTyped domain ambient h =
    soundC
        @Observation
        [UFSigma UFTop]
        [CFF (UFSigma UFTop), CFF (UFSigma UFTop)]
        h
        (EnvCons domain (EnvInit Zero))
        (ValEnvCons (SVPair ambient SVUnit) ValEnvNil)
        (VESCons () VESNil)
        (KESCons (readWitness External0) (KESCons (readWitness External1) KESNil))
        (readWitness Here)
  where
    readWitness tag (Left ()) = Observed tag (Pair False Unit)
    readWitness tag (Right ()) = Observed tag (Pair True Unit)

-- | Choose the moved let input or the ambient hypothesis.
data ReturnSource = Ambient | Bound
    deriving (Show)

{- | Keep the local continuation distinct from the captured continuation.
The local one proceeds to External1. The captured one runs the moved let.
-}
typedEndpoints ::
    foreach (localDomain :: Bool) (localProof :: Bool) ->
    Bool -> Bool -> ReturnSource -> (Observation, Observation)
typedEndpoints localDomain localProof domain ambient source =
    case source of
        Ambient -> check (UPVar (Succ Zero)) (ZetaAmbient Zero ULZero)
        Bound -> check (UPVar Zero) ZetaBound
  where
    a = UFSigma UFTop
    x = CFF (UFSigma UFTop)
    check :: foreach (p :: UPrf) -> ZetaReturn '[Witness] Witness Witness p -> (Observation, Observation)
    check p evidence =
        case openZetaLet a a a p ZetaRefl evidence captured of
            (before, SCZetaLet, after) -> (observeTyped domain ambient before, observeTyped domain ambient after)
    captured =
        HTCLetDom x (HTCRetDom (UBool localDomain))
            $ HTCLet a x (returnWitness (UBool localProof))
            $ HTCLet
                a
                x
                (HTCCallCC x (HTCApplyNeg (HTCRefute (KLSucc KLZero)) (returnWitness (UVar (Succ Zero)))))
                (HTCThrow (KLSucc (KLSucc KLZero)) (HTCReturn a (UPVar Zero) (HTUVar ULZero)))

-- | Check both derivations on every domain and ambient witness combination.
typedProperty :: QC.Property
typedProperty =
    QC.once $
        QC.conjoin
            [ check domain ambient source expected
            | domain <- [False, True]
            , ambient <- [False, True]
            , (source, expected) <- [(Ambient, ambient), (Bound, domain)]
            ]
  where
    check domain ambient source expected =
        let result = Observed Here (Pair expected Unit)
         in QC.counterexample (show (domain, ambient, source)) $
                typedEndpoints (not domain) (not expected) domain ambient source QC.=== (result, result)

-- | Test raw scope preservation and the certified typed fragment.
zetaObservationProperties :: TestTree
zetaObservationProperties =
    testGroup
        "open zeta observations"
        [ QC.testProperty "raw reduction agrees with independent lexical environments" rawProperty
        , QC.testProperty "open fixture detects wrong binder indices" captureControls
        , QC.testProperty "typed endpoints agree with the captured exit and witness" typedProperty
        ]
