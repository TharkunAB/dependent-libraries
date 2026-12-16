module LinSubstitutionProperties (linSubstitutionProperties) where

import Data.List (elemIndex)
import Data.Logic.Adjoint.HOL.Dependent (LinForm (..), LinTerm (..), substLinForm)
import Data.Nat.Dependent (Nat (..))
import Test.Tasty (TestTree)
import Test.Tasty.QuickCheck qualified as QC

data Term = Var Int | Const Int
    deriving (Eq, Show)

data Quantifier = Exists | Forall
    deriving (Eq, Show)

data Formula
    = Atom Bool Term
    | Par Formula Formula
    | Quant Quantifier Int Formula
    deriving (Show)

data Example = Example
    { scope :: [Int]
    , cutoff :: Int
    , witness :: Term
    , formula :: Formula
    }
    deriving (Show)

-- Binder names are negative. The free variables, including those in the
-- replacement term, have nonnegative names.
genExample :: QC.Gen Example
genExample = QC.sized $ \size -> do
    target <- QC.chooseInt (0, 3)
    older <- QC.chooseInt (1, 4)
    let names = [0 .. target + older]
    replacement <- QC.oneof [Const <$> QC.chooseInt (0, 3), Var <$> QC.elements [target + 1 .. target + older]]
    quantifiers <- QC.elements [[], [Exists], [Forall], [Exists, Forall], [Forall, Exists]]
    let binders = take (length quantifiers) [-1, -2 ..]
    body <- genFormula (min 8 size) (reverse binders ++ names) (negate (length binders + 1))
    polarity <- QC.arbitrary
    let scoped = foldr (uncurry Quant) (Par (Atom polarity (Var target)) body) (zip quantifiers binders)
    pure (Example names target replacement scoped)

genFormula :: Int -> [Int] -> Int -> QC.Gen Formula
genFormula size names next
    | size <= 0 = atom
    | otherwise =
        QC.frequency
            [ (3, atom)
            , (2, Par <$> sub names next <*> sub names next)
            , (1, Quant Exists next <$> sub (next : names) (next - 1))
            , (1, Quant Forall next <$> sub (next : names) (next - 1))
            ]
  where
    atom = Atom <$> QC.arbitrary <*> QC.oneof [Var <$> QC.elements names, Const <$> QC.chooseInt (0, 3)]
    sub = genFormula (size `div` 2)

shrinkExample :: Example -> [Example]
shrinkExample example =
    [ example{formula = smaller}
    | smaller <- shrinkFormula (formula example)
    , Just _ <- [lowerFormula (scope example) smaller]
    ]
        ++ [example{witness = Const 0} | witness example /= Const 0]

shrinkFormula :: Formula -> [Formula]
shrinkFormula (Atom _ _) = []
shrinkFormula (Par a b) = [a, b] ++ [Par a' b | a' <- shrinkFormula a] ++ [Par a b' | b' <- shrinkFormula b]
shrinkFormula (Quant q name body) = body : [Quant q name b | b <- shrinkFormula body]

-- The reference replaces a name. Lowering in the new context calculates
-- indices from binder order, independent of production lifting.
replace :: Int -> Term -> Formula -> Formula
replace name term = go
  where
    go (Atom polarity (Var v)) | v == name = Atom polarity term
    go atom@Atom{} = atom
    go (Par a b) = Par (go a) (go b)
    go (Quant q v body) = Quant q v (go body)

lowerFormula :: [Int] -> Formula -> Maybe LinForm
lowerFormula names (Atom polarity t) =
    (if polarity then LFAtom else LFNegAtom) <$> lowerTerm names t
lowerFormula names (Par a b) = LFPar <$> lowerFormula names a <*> lowerFormula names b
lowerFormula names (Quant q name body) =
    (case q of Exists -> LFExists; Forall -> LFForall) <$> lowerFormula (name : names) body

lowerTerm :: [Int] -> Term -> Maybe LinTerm
lowerTerm names (Var v) = LTVar . toNat <$> elemIndex v names
lowerTerm _ (Const c) = Just (LTConst (toNat c))

toNat :: Int -> Nat
toNat n
    | n <= 0 = Zero
    | otherwise = Succ (toNat (n - 1))

nested :: Quantifier -> Quantifier -> Formula -> Bool
nested q q' (Quant outer _ (Quant inner _ _)) = outer == q && inner == q'
nested _ _ _ = False

linSubstitutionProperties :: TestTree
linSubstitutionProperties = QC.testProperty "linear formula substitution agrees with a named oracle" $
    QC.checkCoverage $
        QC.forAllShrink genExample shrinkExample $ \example -> do
            let (newer, rest) = splitAt (cutoff example) (scope example)
                source = formula example
                term = witness example
                open = case term of Var _ -> True; Const _ -> False
                observe name older = case ( lowerFormula (scope example) source
                                          , lowerTerm older term
                                          , lowerFormula (newer ++ older) (replace name term source)
                                          ) of
                    (Just before, Just replacement, Just after) -> substLinForm (toNat (cutoff example)) replacement before QC.=== after
                    _ -> QC.counterexample "generated ill-scoped formula or witness" False
            QC.cover 35 open "open witness" $
                QC.cover 35 (not open) "closed witness" $
                    QC.cover 6 (open && nested Exists Forall source) "open under existential then universal" $
                        QC.cover 6 (open && nested Forall Exists source) "open under universal then existential" $
                            QC.cover 15 (cutoff example == 0) "select nearest variable" $
                                QC.cover 50 (cutoff example > 0) "select older variable" $
                                    case rest of
                                        name : older -> observe name older
                                        [] -> QC.counterexample "generated cutoff outside context" False
