{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Zero-dependency loader for MicroHs @.comb@ (@v8.4@) files and Combinate
JSON combinator closures, lowering all 20 MicroHs basis combinators, @Y@
recursion, integer/character literals, and primitive operators into
"Data.GPU.INet.Compile" programs ready for GPU Interaction Calculus execution.

Depends only on @base@ and @dependent-base@ so it compiles identically on
native GHC and WebAssembly GHC.
-}
module Data.GPU.INet.CombLoader (
    -- * Loaded combinator module syntax
    MhsCombOp (..),
    LoadedCombExpr (..),
    LoadedCombModule (..),

    -- * Parsers (Combinate JSON and MicroHs .comb v8.4)
    parseCombJson,
    parseCombV84,

    -- * Lowering to functional Interaction Calculus programs
    CombLoweringMode (..),
    combModuleToFProgWith,
    combModuleToFProg,

    -- * Result observers for Scott-encoded and scalar normal forms
    observeInt,
    observeScottBool,
    observeScottNat,
) where

import Data.Char (chr, digitToInt, isDigit, isHexDigit, isSpace, ord)
import Data.GPU.INet.Compile (CombLoweringMode (..), FExpr (..), FOp (..), FProg (..))
import Data.List (isPrefixOf)
import Data.Word (Word32)

{- Note [HOAS Beta-Simplification of MicroHs Combinators]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Bracket-abstracted combinator graphs use chains of `S`, `B`, `C`, `S'`, `B'`,
`C'`, `C'B`, `Z`, `P`, `R`, `O`, `U`, `A`, `J`, `K2`, `K3`, `K4`, `K`, and `I`
to route bound variables. Simply typed combinator terms without recursion
are strongly normalizing under beta-reduction. The loader does not check
simple types. A finite untyped term without `Y` can still diverge, for
example when `S I I` is applied to itself.

`combModuleToFProg` uses higher-order abstract syntax (`HOAS`) to simplify
each definition's local applications to `FExpr` lambdas. Top-level `Y F`
definitions become recursive `FRef` definitions. `Data.GPU.INet.Compile`
wraps their inner recursive lambdas in lazy `CLO` closures.
-}

--------------------------------------------------------------------------------
-- Loaded MicroHs Combinator AST
--------------------------------------------------------------------------------

-- | Full 20-combinator MicroHs basis.
data MhsCombOp
    = MCS
    | MCK
    | MCI
    | MCB
    | MCC
    | MCS'
    | MCB'
    | MCC'
    | MCC'B
    | MCA
    | MCU
    | MCZ
    | MCP
    | MCR
    | MCO
    | MCK2
    | MCK3
    | MCK4
    | MCJ
    | MCY
    deriving (Eq, Ord, Show)

-- | Combinator expression loaded from Combinate JSON or MicroHs @.comb@ @v8.4@.
data LoadedCombExpr
    = LCComb !MhsCombOp
    | LCVar !String
    | LCApp !LoadedCombExpr !LoadedCombExpr
    | LCInt !Integer
    | LCChar !Char
    | LCPrim !String
    deriving (Eq, Show)

-- | Rooted collection of named combinator definitions.
data LoadedCombModule = LoadedCombModule
    { lcmRoot :: !String
    , lcmDefs :: ![(String, LoadedCombExpr)]
    }
    deriving (Eq, Show)

parseMhsCombOp :: String -> Maybe MhsCombOp
parseMhsCombOp s = case s of
    "S" -> Just MCS
    "K" -> Just MCK
    "I" -> Just MCI
    "B" -> Just MCB
    "C" -> Just MCC
    "S'" -> Just MCS'
    "B'" -> Just MCB'
    "C'" -> Just MCC'
    "C'B" -> Just MCC'B
    "A" -> Just MCA
    "U" -> Just MCU
    "Z" -> Just MCZ
    "P" -> Just MCP
    "R" -> Just MCR
    "O" -> Just MCO
    "K2" -> Just MCK2
    "K3" -> Just MCK3
    "K4" -> Just MCK4
    "J" -> Just MCJ
    "Y" -> Just MCY
    _ -> Nothing

--------------------------------------------------------------------------------
-- Minimal Zero-Dependency JSON Parser (Combinate JSON Format)
--------------------------------------------------------------------------------

data JVal
    = JObj ![(String, JVal)]
    | JArr ![JVal]
    | JStr !String
    | JInt !Integer
    | JBool !Bool
    | JNull
    deriving (Eq, Show)

skipWS :: String -> String
skipWS = dropWhile isSpace

parseJVal :: String -> Either String (JVal, String)
parseJVal s0 = case skipWS s0 of
    [] -> Left "JSON: unexpected end of input"
    ('{' : rest) -> parseJObj rest
    ('[' : rest) -> parseJArr rest
    ('"' : rest) -> do
        (str, remS) <- parseJStr rest
        pure (JStr str, remS)
    s@(c : _)
        | c == '-' || isDigit c -> parseJNum s
        | "true" `isPrefixOf` s -> pure (JBool True, drop 4 s)
        | "false" `isPrefixOf` s -> pure (JBool False, drop 5 s)
        | "null" `isPrefixOf` s -> pure (JNull, drop 4 s)
        | otherwise -> Left ("JSON: unexpected character " ++ show c)

parseJStr :: String -> Either String (String, String)
parseJStr = go []
  where
    go _ [] = Left "JSON: unterminated string"
    go acc ('"' : rest) = Right (reverse acc, rest)
    go acc ('\\' : c : rest) = case c of
        '"' -> go ('"' : acc) rest
        '\\' -> go ('\\' : acc) rest
        '/' -> go ('/' : acc) rest
        'n' -> go ('\n' : acc) rest
        'r' -> go ('\r' : acc) rest
        't' -> go ('\t' : acc) rest
        'b' -> go ('\b' : acc) rest
        'f' -> go ('\f' : acc) rest
        'u' ->
            case rest of
                (h1 : h2 : h3 : h4 : r')
                    | all isHexDigit [h1, h2, h3, h4] ->
                        let code =
                                digitToInt h1 * 4096
                                    + digitToInt h2 * 256
                                    + digitToInt h3 * 16
                                    + digitToInt h4
                         in go (chr code : acc) r'
                _ -> Left "JSON: invalid \\uXXXX escape"
        _ -> Left ("JSON: unknown escape \\" ++ [c])
    go _ ['\\'] = Left "JSON: trailing backslash in string"
    go acc (c : rest) = go (c : acc) rest

parseJNum :: String -> Either String (JVal, String)
parseJNum s =
    let (neg, s1) = case s of
            ('-' : r) -> (True, r)
            _ -> (False, s)
        (ds, rest) = span isDigit s1
     in if null ds
            then Left "JSON: invalid number"
            else
                let val = read ds :: Integer
                 in Right (JInt (if neg then negate val else val), rest)

parseJArr :: String -> Either String (JVal, String)
parseJArr s0 = case skipWS s0 of
    (']' : rest) -> Right (JArr [], rest)
    s1 -> go [] s1
  where
    go acc s = do
        (v, r1) <- parseJVal s
        case skipWS r1 of
            (',' : r2) -> go (v : acc) r2
            (']' : r2) -> Right (JArr (reverse (v : acc)), r2)
            _ -> Left "JSON: expected ',' or ']' in array"

parseJObj :: String -> Either String (JVal, String)
parseJObj s0 = case skipWS s0 of
    ('}' : rest) -> Right (JObj [], rest)
    s1 -> go [] s1
  where
    go acc s = case skipWS s of
        ('"' : r0) -> do
            (k, r1) <- parseJStr r0
            case skipWS r1 of
                (':' : r2) -> do
                    (v, r3) <- parseJVal r2
                    case skipWS r3 of
                        (',' : r4) -> go ((k, v) : acc) r4
                        ('}' : r4) -> Right (JObj (reverse ((k, v) : acc)), r4)
                        _ -> Left "JSON: expected ',' or '}' in object"
                _ -> Left "JSON: expected ':' after object key"
        _ -> Left "JSON: expected string key in object"

decodeJsonExpr :: JVal -> Either String LoadedCombExpr
decodeJsonExpr (JObj fields) = case fields of
    [("var", JStr name)] -> Right (LCVar name)
    [("app", JArr [f, a])] -> LCApp <$> decodeJsonExpr f <*> decodeJsonExpr a
    [("prim", JStr p)] ->
        Right $ case parseMhsCombOp p of
            Just op -> LCComb op
            Nothing -> LCPrim p
    [("int", JInt n)] -> Right (LCInt n)
    [("integer", JStr s)] ->
        case reads s of
            [(n, "")] -> Right (LCInt n)
            _ -> Left ("JSON: invalid integer string " ++ show s)
    [("char", JStr [c])] -> Right (LCChar c)
    _ -> Left ("JSON: unsupported combinator expression object: " ++ show fields)
decodeJsonExpr other = Left ("JSON: expected expression object, got " ++ show other)

decodeJsonDef :: JVal -> Either String (String, LoadedCombExpr)
decodeJsonDef (JObj fields) =
    case (lookup "name" fields, lookup "body" fields) of
        (Just (JStr name), Just bodyVal) -> do
            body <- decodeJsonExpr bodyVal
            Right (name, body)
        _ -> Left "JSON: definition object must contain 'name' and 'body'"
decodeJsonDef _ = Left "JSON: expected definition object"

-- | Parse a Combinate-format JSON closure (@{\"status\":\"ok\",\"root\":...,\"defs\":[...]}@).
parseCombJson :: String -> Either String LoadedCombModule
parseCombJson input = do
    (val, rest) <- parseJVal input
    case skipWS rest of
        "" -> pure ()
        trailing -> Left ("JSON: trailing input: " ++ take 32 trailing)
    case val of
        JObj fields ->
            case (lookup "root" fields, lookup "defs" fields) of
                (Just (JStr rootName), Just (JArr defVals)) -> do
                    defs <- mapM decodeJsonDef defVals
                    Right (LoadedCombModule rootName defs)
                _ -> Left "JSON: top-level object must contain 'root' and 'defs'"
        _ -> Left "JSON: top-level value must be an object"

--------------------------------------------------------------------------------
-- MicroHs .comb v8.4 Parser
--------------------------------------------------------------------------------

data CombTok
    = TokApp
    | TokBind !Int
    | TokInt !Integer
    | TokSym !String
    deriving (Eq, Show)

tokenizeComb :: String -> Either String [CombTok]
tokenizeComb = go []
  where
    go acc [] = Right (reverse acc)
    go acc (c : cs)
        | isSpace c || c == '}' = go acc cs
        | c == '@' = go (TokApp : acc) cs
        | c == ':' =
            let (ds, rest) = span isDigit cs
             in if null ds
                    then Left "comb v8.4: expected digits after ':'"
                    else go (TokBind (read ds) : acc) rest
        | c == '#' =
            let (neg, cs1) = case cs of
                    ('-' : r) -> (True, r)
                    _ -> (False, cs)
                (ds, rest) = span isDigit cs1
             in if null ds
                    then Left "comb v8.4: expected integer after '#'"
                    else
                        let v = read ds :: Integer
                         in go (TokInt (if neg then negate v else v) : acc) rest
        | otherwise =
            let (sym, rest) = span (\ch -> not (isSpace ch) && ch /= '@' && ch /= ':' && ch /= '}') (c : cs)
             in go (TokSym sym : acc) rest

evalRpnExpr :: [CombTok] -> Either String LoadedCombExpr
evalRpnExpr toks = go [] toks
  where
    go [e] [] = Right e
    go stk [] = Left ("comb v8.4: RPN stack did not reduce to 1 item (size=" ++ show (length stk) ++ ")")
    go (a : f : stk) (TokApp : rest) = go (LCApp f a : stk) rest
    go _ (TokApp : _) = Left "comb v8.4: '@' stack underflow"
    go _ (TokBind _ : _) = Left "comb v8.4: unexpected bind token inside expression"
    go stk (TokInt n : rest) = go (LCInt n : stk) rest
    go stk (TokSym s : rest) =
        let expr = case s of
                ('_' : ds) | not (null ds) && all isDigit ds -> LCVar s
                _ -> case parseMhsCombOp s of
                    Just op -> LCComb op
                    Nothing -> LCPrim s
         in go (expr : stk) rest

-- | Parse a MicroHs @.comb@ (@v8.4@) combinator module.
parseCombV84 :: String -> Either String LoadedCombModule
parseCombV84 input =
    case lines input of
        (hdr : cntLine : bodyLines) | strip hdr == "v8.4" ->
            case reads (strip cntLine) of
                [(numDefs, "")] -> do
                    let nonEmpty = filter (not . null . strip) bodyLines
                    if length nonEmpty < numDefs + 1
                        then Left "comb v8.4: fewer lines than declared definition count"
                        else do
                            let (defLines, rootLines) = splitAt numDefs nonEmpty
                            defs <- mapM parseDefLine defLines
                            rootToks0 <- tokenizeComb (unwords rootLines)
                            let rootToks = dropTrailingApps numDefs rootToks0
                            rootExpr <- evalRpnExpr rootToks
                            case rootExpr of
                                LCVar rName -> Right (LoadedCombModule rName defs)
                                _ -> Right (LoadedCombModule "__root" (defs ++ [("__root", rootExpr)]))
                _ -> Left ("comb v8.4: invalid definition count: " ++ cntLine)
        _ -> Left "comb v8.4: expected header line 'v8.4'"
  where
    strip = reverse . dropWhile isSpace . reverse . dropWhile isSpace

    parseDefLine line = do
        toks <- tokenizeComb line
        case toks of
            (TokSym "A" : rest) ->
                case reverse rest of
                    (TokApp : TokBind idx : revBody) -> do
                        body <- evalRpnExpr (reverse revBody)
                        Right ("_" ++ show idx, body)
                    _ -> Left ("comb v8.4: malformed definition line: " ++ line)
            _ -> Left ("comb v8.4: definition line must start with 'A': " ++ line)

    dropTrailingApps n ts = reverse (dropApps n (reverse ts))
    dropApps 0 xs = xs
    dropApps k (TokApp : xs) = dropApps (k - 1) xs
    dropApps _ xs = xs

--------------------------------------------------------------------------------
-- HOAS Beta-Simplifier & Lowering to Data.GPU.INet.Compile.FProg
--------------------------------------------------------------------------------

data HVal
    = HLam (HVal -> HVal)
    | HNeu !HNeu

data HNeu
    = HNVar !String
    | HNRef !String
    | HNNum !Word32
    | HNApp !HNeu !HVal
    | HNOp2 !FOp !HVal !HVal
    | HNIf !HVal !HVal !HVal
    | HNFix !HVal

hApp :: HVal -> HVal -> HVal
hApp (HLam f) a = f a
hApp (HNeu n) a = HNeu (HNApp n a)

hScottBool :: Bool -> HVal
hScottBool False = HLam (\f -> HLam (\_ -> f))
hScottBool True = HLam (\_ -> HLam (\t -> t))

hComb :: MhsCombOp -> HVal
hComb op = case op of
    MCI -> HLam (\x -> x)
    MCK -> HLam (\x -> HLam (\_ -> x))
    MCA -> HLam (\_ -> HLam (\y -> y))
    MCU -> HLam (\x -> HLam (\y -> hApp y x))
    MCS -> HLam (\f -> HLam (\g -> HLam (\x -> hApp (hApp f x) (hApp g x))))
    MCB -> HLam (\f -> HLam (\g -> HLam (\x -> hApp f (hApp g x))))
    MCC -> HLam (\f -> HLam (\g -> HLam (\x -> hApp (hApp f x) g)))
    MCZ -> HLam (\f -> HLam (\x -> HLam (\_ -> hApp f x)))
    MCP -> HLam (\x -> HLam (\y -> HLam (\f -> hApp (hApp f x) y)))
    MCR -> HLam (\x -> HLam (\y -> HLam (\z -> hApp (hApp y z) x)))
    MCJ -> HLam (\x -> HLam (\_ -> HLam (\z -> hApp z x)))
    MCK2 -> HLam (\x -> HLam (\_ -> HLam (\_ -> x)))
    MCK3 -> HLam (\x -> HLam (\_ -> HLam (\_ -> HLam (\_ -> x))))
    MCK4 -> HLam (\x -> HLam (\_ -> HLam (\_ -> HLam (\_ -> HLam (\_ -> x)))))
    MCS' -> HLam (\c -> HLam (\f -> HLam (\g -> HLam (\x -> hApp (hApp c (hApp f x)) (hApp g x)))))
    MCB' -> HLam (\c -> HLam (\f -> HLam (\g -> HLam (\x -> hApp (hApp c f) (hApp g x)))))
    MCC' -> HLam (\c -> HLam (\f -> HLam (\g -> HLam (\x -> hApp (hApp c (hApp f x)) g))))
    MCC'B -> HLam (\x -> HLam (\y -> HLam (\z -> HLam (\w -> hApp (hApp x z) (hApp y w)))))
    MCO -> HLam (\x -> HLam (\y -> HLam (\_ -> HLam (\w -> hApp (hApp w x) y))))
    MCY -> HLam (\f -> HNeu (HNFix f))

hPrim :: String -> HVal
hPrim p = case p of
    "==" ->
        HLam $ \x ->
            HLam $ \y ->
                HNeu (HNIf (HNeu (HNOp2 FEq x y)) (hScottBool True) (hScottBool False))
    "/=" ->
        HLam $ \x ->
            HLam $ \y ->
                HNeu (HNIf (HNeu (HNOp2 FEq x y)) (hScottBool False) (hScottBool True))
    "<" ->
        HLam $ \x ->
            HLam $ \y ->
                HNeu (HNIf (HNeu (HNOp2 FLt x y)) (hScottBool True) (hScottBool False))
    "<=" ->
        HLam $ \x ->
            HLam $ \y ->
                HNeu (HNIf (HNeu (HNOp2 FLt y x)) (hScottBool False) (hScottBool True))
    ">" ->
        HLam $ \x ->
            HLam $ \y ->
                HNeu (HNIf (HNeu (HNOp2 FLt y x)) (hScottBool True) (hScottBool False))
    ">=" ->
        HLam $ \x ->
            HLam $ \y ->
                HNeu (HNIf (HNeu (HNOp2 FLt x y)) (hScottBool False) (hScottBool True))
    "+" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FAdd x y)))
    "+#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FAdd x y)))
    "-" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FSub x y)))
    "-#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FSub x y)))
    "*" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FMul x y)))
    "*#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FMul x y)))
    "xor" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FXor x y)))
    "xorI#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FXor x y)))
    "and" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FAnd x y)))
    "andI#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FAnd x y)))
    "or" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FOr x y)))
    "orI#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FOr x y)))
    "shr" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FShr x y)))
    "shl" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FShl x y)))
    "min" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FMin x y)))
    "max" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FMax x y)))
    "==#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FEq x y)))
    "/=#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FXor (HNeu (HNOp2 FEq x y)) (HNeu (HNNum 1)))))
    "<#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FLt x y)))
    "<=#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FXor (HNeu (HNOp2 FLt y x)) (HNeu (HNNum 1)))))
    ">#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FLt y x)))
    ">=#" -> HLam (\x -> HLam (\y -> HNeu (HNOp2 FXor (HNeu (HNOp2 FLt x y)) (HNeu (HNNum 1)))))
    other -> error ("Data.GPU.INet.CombLoader: unsupported primitive " ++ show other)

evalToHOAS :: LoadedCombExpr -> HVal
evalToHOAS (LCComb op) = hComb op
evalToHOAS (LCVar name) = HNeu (HNRef name)
evalToHOAS (LCApp f a) = hApp (evalToHOAS f) (evalToHOAS a)
evalToHOAS (LCInt n) = HNeu (HNNum (fromInteger n))
evalToHOAS (LCChar c) = HNeu (HNNum (fromIntegral (ord c)))
evalToHOAS (LCPrim p) = hPrim p

data ReifyState = ReifyState
    { rsNextVar :: !Int
    , rsNextFix :: !Int
    , rsLifted :: ![(String, FExpr)]
    }

freeVarsF :: FExpr -> [String]
freeVarsF = dedupS . go []
  where
    dedupS [] = []
    dedupS (x : xs) = x : dedupS (filter (/= x) xs)

    go bound (FVar v) = if v `elem` bound then [] else [v]
    go bound (FLam x b) = go (x : bound) b
    go bound (FApp f a) = go bound f ++ go bound a
    go bound (FLet x r b) = go bound r ++ go (x : bound) b
    go bound (FPair a b) = go bound a ++ go bound b
    go bound (FLetPair x y r b) = go bound r ++ go (x : y : bound) b
    go _ (FNum _) = []
    go bound (FOp2 _ a b) = go bound a ++ go bound b
    go bound (FSwitch s z p nz) = go bound s ++ go bound z ++ go (p : bound) nz
    go bound (FIf c t f) = go bound c ++ go bound t ++ go bound f
    go _ (FRef _) = []

substRefF :: String -> FExpr -> FExpr -> FExpr
substRefF target repl = go
  where
    go (FRef s) | s == target = repl
    go (FLam x b) = FLam x (go b)
    go (FApp f a) = FApp (go f) (go a)
    go (FLet x r b) = FLet x (go r) (go b)
    go (FPair a b) = FPair (go a) (go b)
    go (FLetPair x y r b) = FLetPair x y (go r) (go b)
    go (FOp2 op a b) = FOp2 op (go a) (go b)
    go (FSwitch s z p nz) = FSwitch (go s) (go z) p (go nz)
    go (FIf c t f) = FIf (go c) (go t) (go f)
    go other = other

reifyHOAS :: ReifyState -> HVal -> (FExpr, ReifyState)
reifyHOAS st (HLam f) =
    let vid = rsNextVar st
        vName = "c" ++ show vid
        (body, st') = reifyHOAS st{rsNextVar = vid + 1} (f (HNeu (HNVar vName)))
     in (FLam vName body, st')
reifyHOAS st (HNeu n) = reifyNeu st n

reifyNeu :: ReifyState -> HNeu -> (FExpr, ReifyState)
reifyNeu st (HNVar s) = (FVar s, st)
reifyNeu st (HNRef s) = (FRef s, st)
reifyNeu st (HNNum w) = (FNum w, st)
reifyNeu st (HNApp f a) =
    let (f', st1) = reifyNeu st f
        (a', st2) = reifyHOAS st1 a
     in (FApp f' a', st2)
reifyNeu st (HNOp2 op a b) =
    let (a', st1) = reifyHOAS st a
        (b', st2) = reifyHOAS st1 b
     in (FOp2 op a' b', st2)
reifyNeu st (HNIf c t f) =
    let (c', st1) = reifyHOAS st c
        (t', st2) = reifyHOAS st1 t
        (f', st3) = reifyHOAS st2 f
     in (FIf c' t' f', st3)
reifyNeu st0 (HNFix hvF) =
    let fid = rsNextFix st0
        fixName = "__y_" ++ show fid
        st1 = st0{rsNextFix = fid + 1}
        (rawBody, st2) = reifyHOAS st1 (hApp hvF (HNeu (HNRef fixName)))
        fvs = freeVarsF rawBody
     in case fvs of
            [] ->
                (FRef fixName, st2{rsLifted = (fixName, rawBody) : rsLifted st2})
            _ ->
                let callExpr = foldl FApp (FRef fixName) (map FVar fvs)
                    liftedBody = foldr FLam (substRefF fixName callExpr rawBody) fvs
                 in (callExpr, st2{rsLifted = (fixName, liftedBody) : rsLifted st2})

supportedHardwarePrims :: [String]
supportedHardwarePrims =
    [ "=="
    , "/="
    , "<"
    , "<="
    , ">"
    , ">="
    , "+"
    , "+#"
    , "-"
    , "-#"
    , "*"
    , "*#"
    , "xor"
    , "xorI#"
    , "and"
    , "andI#"
    , "or"
    , "orI#"
    , "shr"
    , "shl"
    , "min"
    , "max"
    , "==#"
    , "/=#"
    , "<#"
    , "<=#"
    , ">#"
    , ">=#"
    ]

validateExprForMode :: CombLoweringMode -> LoadedCombExpr -> Either String ()
validateExprForMode mode = go
  where
    go (LCComb _) = Right ()
    go (LCVar _) = Right ()
    go (LCApp f a) = go f >> go a
    go (LCInt n) = case mode of
        PureCombinators ->
            Left ("PureCombinators mode forbids hardware integer literal " ++ show n ++ " (pass HardwarePrimops / --primops)")
        HardwarePrimops -> Right ()
    go (LCChar c) = case mode of
        PureCombinators ->
            Left ("PureCombinators mode forbids hardware character literal " ++ show c ++ " (pass HardwarePrimops / --primops)")
        HardwarePrimops -> Right ()
    -- FExpr has no operation to demand an arbitrary operand to WHNF.
    go (LCPrim "seq") =
        Left "Data.GPU.INet.CombLoader: seq requires evaluation to WHNF, which interaction-net lowering does not support"
    go (LCPrim p) = case mode of
        PureCombinators ->
            Left ("PureCombinators mode forbids hardware primitive " ++ show p ++ " (pass HardwarePrimops / --primops)")
        HardwarePrimops
            | p `elem` supportedHardwarePrims -> Right ()
            | otherwise -> Left ("Data.GPU.INet.CombLoader: unsupported primitive " ++ show p)

lowerDef :: ReifyState -> (String, LoadedCombExpr) -> ((String, FExpr), ReifyState)
lowerDef st0 (name, LCApp (LCComb MCY) body) =
    let hv = hApp (evalToHOAS body) (HNeu (HNRef name))
        (expr, st1) = reifyHOAS st0 hv
     in ((name, expr), st1)
lowerDef st0 (name, body) =
    let (expr, st1) = reifyHOAS st0 (evalToHOAS body)
     in ((name, expr), st1)

lowerAllDefs :: ReifyState -> [(String, LoadedCombExpr)] -> ([(String, FExpr)], ReifyState)
lowerAllDefs st [] = ([], st)
lowerAllDefs st0 (d : ds) =
    let (d', st1) = lowerDef st0 d
        (ds', st2) = lowerAllDefs st1 ds
     in (d' : ds', st2)

{- | Lower a loaded MicroHs / Combinate module into a compilable 'FProg' under
the chosen 'CombLoweringMode'.
-}
combModuleToFProgWith :: CombLoweringMode -> LoadedCombModule -> Either String FProg
combModuleToFProgWith mode (LoadedCombModule rootName defs) = do
    mapM_ (validateExprForMode mode . snd) defs
    let (loweredBase, stFinal) = lowerAllDefs (ReifyState 0 0 []) defs
        lowered = loweredBase ++ reverse (rsLifted stFinal)
        -- Inline a root reached through bare aliases. Do not follow references
        -- inside the terminal body, where they can implement recursion.
        resolveRoot seen n
            | n `elem` seen = Left ("Data.GPU.INet.CombLoader: cyclic root alias at " ++ show n)
            | otherwise = case lookup n lowered of
                Just (FRef next) -> resolveRoot (n : seen) next
                Just body -> Right body
                Nothing -> Left ("Data.GPU.INet.CombLoader: missing root definition " ++ show n)
    body <- resolveRoot [] rootName
    Right FProg{fpDefs = lowered, fpMain = body}

{- | Lower a loaded MicroHs / Combinate module into a compilable 'FProg' using
'HardwarePrimops' mode.
-}
combModuleToFProg :: LoadedCombModule -> FProg
combModuleToFProg m = case combModuleToFProgWith HardwarePrimops m of
    Right prog -> prog
    Left err -> error err

--------------------------------------------------------------------------------
-- Result Observers for Scott-Encoded Values & Scalars
--------------------------------------------------------------------------------

-- | Identity observer for programs that directly return a 32-bit integer or char.
observeInt :: FProg -> FProg
observeInt = id

-- | Observe a Scott-encoded 'Bool' (@False = \\f t -> f@, @True = \\f t -> t@) as @0@ or @1@.
observeScottBool :: FProg -> FProg
observeScottBool prog =
    prog{fpMain = FApp (FApp (fpMain prog) (FNum 0)) (FNum 1)}

-- | Observe a Scott-encoded 'Nat' (@Z = \\z s -> z@, @S n = \\z s -> s n@) as a 32-bit @Word32@.
observeScottNat :: FProg -> FProg
observeScottNat prog =
    let obsName = "__observeScottNat"
        obsDef =
            ( obsName
            , FLam "n" $
                FApp
                    (FApp (FVar "n") (FNum 0))
                    (FLam "p" (FOp2 FAdd (FNum 1) (FApp (FRef obsName) (FVar "p"))))
            )
     in FProg
            { fpDefs = fpDefs prog ++ [obsDef]
            , fpMain = FApp (FRef obsName) (fpMain prog)
            }
