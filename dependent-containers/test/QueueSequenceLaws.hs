{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

module QueueSequenceLaws (queueSequenceLaws) where

import Data.Fin.Dependent (mkFin)
import Data.List (unsnoc)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Queue.Dependent qualified as Queue
import Data.Sequence.Dependent qualified as Seq
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Vec.Dependent (toListVec)
import Prelude
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.QuickCheck qualified as QC

-- | Compare queue and sequence results with ordinary lists.
queueSequenceLaws :: TestTree
queueSequenceLaws =
    testGroup
        "list models"
        [ QC.testProperty "queue command traces" $
            QC.forAllShrink ((,) <$> QC.resize 24 QC.arbitrary <*> QC.resize 48 QC.arbitrary) QC.shrink $
                uncurry queueTrace
        , QC.testProperty "queue rotations on insert and remove" $
            QC.once $
                QC.conjoin
                    [ QC.counterexample ("Initial length " ++ show n) $
                        queueTrace [1 .. n] (map Just [n + 1 .. 2 * n + 1] ++ replicate (2 * n + 2) Nothing)
                            QC..&&. queueTrace [1 .. n] (map Just [n + 1 .. 2 * n] ++ replicate (2 * n + 1) Nothing)
                    | n <- [1, 2, 4, 8, 16, 32]
                    ]
        , QC.testProperty "sequence command traces" $
            QC.forAllShrink (QC.resize 48 (QC.listOf genSeqCommand)) (QC.shrinkList shrinkSeqCommand) sequenceTrace
        , QC.testProperty "sequence deep views and indexing" $
            QC.once $
                sequenceTrace
                    ( map PushBack [1 .. 48]
                        ++ map PushFront [0, -1 .. -15]
                        ++ concat (replicate 32 [PopFront, PopBack])
                        ++ [PopFront, PopBack]
                    )
        ]

-- | Compare each command's result and the contents before the next command.
checkTrace ::
    (Show command) =>
    (command -> [Int] -> (Maybe Int, [Int])) ->
    (command -> state -> (Maybe Int, state)) ->
    ([Int] -> state -> QC.Property) ->
    [Int] ->
    state ->
    [command] ->
    QC.Property
checkTrace stepList stepActual observe = go (0 :: Int)
  where
    go i expected actual commands =
        QC.counterexample ("State after " ++ show i ++ " commands") (observe expected actual)
            QC..&&. case commands of
                [] -> QC.property True
                command : rest ->
                    let (expectedResult, expectedNext) = stepList command expected
                        (actualResult, actualNext) = stepActual command actual
                     in QC.counterexample ("Command " ++ show (i + 1) ++ ": " ++ show command) (actualResult QC.=== expectedResult)
                            QC..&&. go (i + 1) expectedNext actualNext rest

-- | Model dequeue with a list pattern.
popFront :: [Int] -> (Maybe Int, [Int])
popFront [] = (Nothing, [])
popFront (x : xs) = (Just x, xs)

-- | Enqueue a value for Just and dequeue the oldest value for Nothing.
queueTrace :: [Int] -> [Maybe Int] -> QC.Property
queueTrace initial = checkTrace stepList stepQueue observe initial (Queue.fromListQ initial)
  where
    stepList (Just x) xs = (Nothing, xs ++ [x])
    stepList Nothing xs = popFront xs

    stepQueue :: Maybe Int -> Queue.SomeQueue Int -> (Maybe Int, Queue.SomeQueue Int)
    stepQueue (Just x) (Pair n q) = (Nothing, Pair (Succ n) (Queue.snocQ q x))
    stepQueue Nothing q@(Pair Zero _) = (Nothing, q)
    stepQueue Nothing (Pair (Succ n) q) =
        case Queue.unconsQ q of
            (x, rest) -> (Just x, Pair n rest)

    observe :: [Int] -> Queue.SomeQueue Int -> QC.Property
    observe expected (Pair n q) =
        QC.conjoin
            [ QC.counterexample "sizeQ" (Queue.sizeQ q QC.=== length expected)
            , QC.counterexample "nullQ" (Queue.nullQ q QC.=== null expected)
            , QC.counterexample "toListQ" (Queue.toListQ q QC.=== expected)
            , QC.counterexample "toVecQ" (toListVec (Queue.toVecQ q) QC.=== expected)
            , QC.counterexample "fromVecQ" (Queue.toListQ (Queue.fromVecQ n (Queue.toVecQ q)) QC.=== expected)
            ]

-- | Commands for the two sequence ends.
data SeqCommand = PushFront Int | PushBack Int | PopFront | PopBack
    deriving (Show)

-- | Generate insertions more often than removals so sequences can grow.
genSeqCommand :: QC.Gen SeqCommand
genSeqCommand =
    QC.frequency
        [ (2, PushFront <$> QC.arbitrary)
        , (2, PushBack <$> QC.arbitrary)
        , (1, pure PopFront)
        , (1, pure PopBack)
        ]

-- | Shrink elements. Removing commands is handled by 'QC.shrinkList'.
shrinkSeqCommand :: SeqCommand -> [SeqCommand]
shrinkSeqCommand (PushFront x) = map PushFront (QC.shrink x)
shrinkSeqCommand (PushBack x) = map PushBack (QC.shrink x)
shrinkSeqCommand PopFront = []
shrinkSeqCommand PopBack = []

-- | A sequence with its runtime length.
type SomeSeq = some (n :: Nat) | Seq.Seq n Int

-- | Compare both end views, conversions and each valid Fin lookup.
sequenceTrace :: [SeqCommand] -> QC.Property
sequenceTrace = checkTrace stepList stepSeq observe [] (Pair Zero Seq.emptySeq)
  where
    stepList (PushFront x) xs = (Nothing, x : xs)
    stepList (PushBack x) xs = (Nothing, xs ++ [x])
    stepList PopFront xs = popFront xs
    stepList PopBack xs = case unsnoc xs of
        Nothing -> (Nothing, [])
        Just (rest, x) -> (Just x, rest)

    stepSeq :: SeqCommand -> SomeSeq -> (Maybe Int, SomeSeq)
    stepSeq (PushFront x) (Pair n s) = (Nothing, Pair (Succ n) (Seq.consSeq x s))
    stepSeq (PushBack x) (Pair n s) = (Nothing, Pair (Succ n) (Seq.snocSeq s x))
    stepSeq PopFront empty@(Pair Zero s) = case Seq.viewLSeq s of
        Seq.SeqEmptyL -> (Nothing, empty)
    stepSeq PopFront (Pair (Succ n) s) = case Seq.viewLSeq s of
        Seq.SeqConsL x rest -> (Just x, Pair n rest)
    stepSeq PopBack empty@(Pair Zero s) = case Seq.viewRSeq s of
        Seq.SeqEmptyR -> (Nothing, empty)
    stepSeq PopBack (Pair (Succ n) s) = case Seq.viewRSeq s of
        Seq.SeqSnocR rest x -> (Just x, Pair n rest)

    observe :: [Int] -> SomeSeq -> QC.Property
    observe expected (Pair n s) =
        QC.conjoin
            [ QC.counterexample "lengthSeq" (natToInt (Seq.lengthSeq s) QC.=== length expected)
            , QC.counterexample "toListSeq" (Seq.toListSeq s QC.=== expected)
            , QC.counterexample "toVecSeq" (toListVec (Seq.toVecSeq s) QC.=== expected)
            , QC.conjoin
                [ QC.counterexample ("indexSeq " ++ show i) (fmap (\j -> Seq.indexSeq j s) (mkFin n i) QC.=== Just x)
                | (i, x) <- zip [0 ..] expected
                ]
            ]
