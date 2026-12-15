{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

{- | Open unfolding identities for the recursor-shaped Peano fixed points
'natFixN' and 'natFixR' (owed by the Slice 15 model alignment).

See Note [Open unfolding identities for Peano recursors].
-}
module DHCore.Dep.FunExt.FixUnfold (
    -- * Telescope substitution laws
    lamsLenSucc,
    lamsLenShift,
    substShiftLamBs,
    substLamsE,

    -- * Open unfolding of natFixN
    unfoldNatCaseN,
    unfoldNatFixN,
    eraseUnfoldNatFixN,

    -- * Open unfolding of natFixR
    unfoldNatCaseR,
    unfoldNatFixR,
    eraseUnfoldNatFixR,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Erase (eraseE (..), eraseSubstE)
import DHCore.Dep.Lemmas (shiftShiftTy, substShiftE, substShiftTy, substSubstE)
import DHCore.Dep.Logical.FixNatSyntax (
    LamB (..),
    lamsE (..),
    lamsLen (..),
    natCaseN (..),
    natCaseR (..),
    shiftLamBs (..),
    substLamBs (..),
 )
import DHCore.Dep.Params (shiftReplNCoh)
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    Repl (..),
    RetVis,
    TermMode (..),
    Ty (..),
    shiftE (..),
    shiftEN (..),
    shiftEvidenceN (..),
    shiftRepl (..),
    shiftReplN (..),
    shiftTy (..),
    substCo (..),
    substE (..),
    substTy (..),
    termRepl (..),
 )
import DHCore.Dep.Untyped (substU (..))
import DHCore.Type (thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Open unfolding identities for Peano recursors]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
When 'natFixN' or 'natFixR' unrolls by substituting @termRepl f@ for variable
@Zero@ (@rec@) in its body:

  1. The shifted telescope @shiftLamBs (Succ Zero) bs@ cancels back to @bs@
     because the telescope annotations do not refer to @rec@.
  2. The zero branch @shiftE (Succ n) z@ (or @shiftE (Succ (Succ n)) z@ under
     the equality coercion binder of 'natFixR') cancels back to @z@.
  3. The successor branch @natStepBody@ / @natStepBodyR@ shifts @s@ past @rec@
     and substitutes @EApp rec pred@ for @ih@; substituting @f@ for @rec@
     commutes via 'substSubstE' and cancels the shift on @s@, yielding
     @substE Zero (termRepl (EApp (shiftEN k f) pred)) s@ with no free @rec@.

These proofs use only "DHCore.Dep.Syntax", "DHCore.Dep.Lemmas",
"DHCore.Dep.Params", "DHCore.Dep.Reflect", "DHCore.Dep.Erase", and
"DHCore.Dep.Logical.FixNatSyntax", so they remain strictly consistency-free.
-}

--------------------------------------------------------------------------------
-- Part 1: Basic thickening, replacement shifting, and telescope laws
--------------------------------------------------------------------------------

-- | Thickening an index at itself returns 'Nothing'.
thickSame :: foreach (n :: Nat) -> thick n n :~: Nothing
thickSame Zero = Refl
thickSame (Succ n) = case thickSame n of Refl -> Refl

-- | Thickening @n@ at @Succ n@ returns @Just n@.
thickSuccLt :: foreach (n :: Nat) -> thick (Succ n) n :~: Just n
thickSuccLt Zero = Refl
thickSuccLt (Succ n) = case thickSuccLt n of Refl -> Refl

-- | Shifting @RANom (CoRefl unitBody)@ @n@ times at zero is the identity.
shiftEvidenceUnitN ::
    foreach (n :: Nat) ->
    shiftEvidenceN n (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
        :~: RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
shiftEvidenceUnitN Zero = Refl
shiftEvidenceUnitN (Succ n) = case shiftEvidenceUnitN n of Refl -> Refl

-- | Shifting @termRepl f@ @n@ times at zero equals @termRepl (shiftEN n f)@.
shiftReplTermN :: foreach (n :: Nat) (f :: Expr) -> shiftReplN n (termRepl f) :~: termRepl (shiftEN n f)
shiftReplTermN n f =
    case shiftReplNCoh n (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f of
        Refl -> case shiftEvidenceUnitN n of Refl -> Refl

-- | Shifting @termRepl f@ once at zero equals @termRepl (shiftE Zero f)@.
shiftReplTermZero :: foreach (f :: Expr) -> shiftRepl Zero (termRepl f) :~: termRepl (shiftE Zero f)
shiftReplTermZero f = case shiftReflect Zero f of Refl -> Refl

-- | Commute @shiftRepl Zero@ past @shiftReplN k@.
shiftReplNShiftZero :: foreach (k :: Nat) (rp :: Repl) -> shiftReplN k (shiftRepl Zero rp) :~: shiftRepl Zero (shiftReplN k rp)
shiftReplNShiftZero Zero _ = Refl
shiftReplNShiftZero (Succ k) rp = case shiftReplNShiftZero k rp of Refl -> Refl

-- | Pull one 'Succ' out of the accumulator of 'lamsLen'.
lamsLenSucc :: foreach (c :: Nat) (bs :: List LamB) -> lamsLen (Succ c) bs :~: Succ (lamsLen c bs)
lamsLenSucc _ [] = Refl
lamsLenSucc c (_ : bs) = lamsLenSucc (Succ c) bs

-- | Shifting a telescope preserves its length.
lamsLenShift :: foreach (c :: Nat) (k :: Nat) (bs :: List LamB) -> lamsLen c (shiftLamBs k bs) :~: lamsLen c bs
lamsLenShift _ _ [] = Refl
lamsLenShift c k (MkLamB _ _ _ : bs) = lamsLenShift (Succ c) (Succ k) bs

-- | Substituting into a shifted telescope at the same cutoff cancels the shift.
substShiftLamBs :: foreach (c :: Nat) (rp :: Repl) (bs :: List LamB) -> substLamBs c rp (shiftLamBs c bs) :~: bs
substShiftLamBs _ _ [] = Refl
substShiftLamBs c rp (MkLamB _ mp a : bs) =
    case substShiftTy c rp mp of
        Refl -> case substShiftTy c rp a of
            Refl -> case substShiftLamBs (Succ c) (shiftRepl Zero rp) bs of Refl -> Refl

-- | Substitution distributes through 'lamsE'.
substLamsE ::
    foreach (c :: Nat) (rp :: Repl) (bs :: List LamB) (body :: Expr) ->
    substE c rp (lamsE bs body) :~: lamsE (substLamBs c rp bs) (substE (lamsLen c bs) (shiftReplN (lamsLen Zero bs) rp) body)
substLamsE _ _ [] _ = Refl
substLamsE c rp (MkLamB _ _ _ : bs) body =
    case substLamsE (Succ c) (shiftRepl Zero rp) bs body of
        Refl -> case lamsLenSucc Zero bs of
            Refl -> case shiftReplNShiftZero (lamsLen Zero bs) rp of Refl -> Refl

-- | Symmetry of propositional equality.
symEq :: a :~: b -> b :~: a
symEq Refl = Refl

-- | Substituting @termRepl (shiftEN (Succ (Succ n)) f)@ into @EApp (EVar (Succ (Succ n))) (EVar Zero)@.
substRecAppPredN ::
    foreach (n :: Nat) (f :: Expr) ->
    substE (Succ (Succ n)) (termRepl (shiftEN (Succ (Succ n)) f)) (EApp (EVar (Succ (Succ n))) (EVar Zero))
        :~: EApp (shiftEN (Succ (Succ n)) f) (EVar Zero)
substRecAppPredN n _ = case thickSame (Succ (Succ n)) of Refl -> Refl

-- | Substituting @termRepl (shiftEN (Succ (Succ (Succ n))) f)@ into @EApp (EVar (Succ (Succ (Succ n)))) (EVar (Succ Zero))@.
substRecAppPredR ::
    foreach (n :: Nat) (f :: Expr) ->
    substE (Succ (Succ (Succ n))) (termRepl (shiftEN (Succ (Succ (Succ n))) f)) (EApp (EVar (Succ (Succ (Succ n)))) (EVar (Succ Zero)))
        :~: EApp (shiftEN (Succ (Succ (Succ n))) f) (EVar (Succ Zero))
substRecAppPredR n _ = case thickSame (Succ (Succ (Succ n))) of Refl -> Refl

--------------------------------------------------------------------------------
-- Part 2: Open unfolding of natFixN
--------------------------------------------------------------------------------

-- | Open unfolding identity for the case body 'natCaseN'.
unfoldNatCaseN ::
    foreach (n :: Nat) (f :: Expr) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE (Succ n) (termRepl (shiftEN (Succ n) f)) (natCaseN n q r z tm2 mp2 a2 s)
        :~: ECase
                (substTy (Succ n) (termRepl (shiftEN (Succ n) f)) q)
                (EVar n)
                (substTy (Succ n) (termRepl (shiftEN (Succ n) f)) r)
                [ z
                , ELam
                    tm2
                    (substTy (Succ n) (termRepl (shiftEN (Succ n) f)) mp2)
                    (substTy (Succ n) (termRepl (shiftEN (Succ n) f)) a2)
                    (substE Zero (termRepl (EApp (shiftEN (Succ (Succ n)) f) (EVar Zero))) s)
                ]
unfoldNatCaseN n f _ _ z _ _ _ s =
    case thickSuccLt n of
        Refl -> case substShiftE (Succ n) (termRepl (shiftEN (Succ n) f)) z of
            Refl -> case shiftReplTermZero (shiftEN (Succ n) f) of
                Refl ->
                    case substSubstE
                        Zero
                        (Succ (Succ n))
                        LEZero
                        (termRepl (shiftEN (Succ (Succ n)) f))
                        (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero)))
                        (shiftE (Succ (Succ (Succ n))) s) of
                        Refl -> case substShiftE (Succ (Succ (Succ n))) (shiftRepl Zero (termRepl (shiftEN (Succ (Succ n)) f))) s of
                            Refl -> case substRecAppPredN n f of Refl -> Refl

-- | Open unfolding identity for 'natFixN' (substituting @f@ for @rec@ in the fixed-point body).
unfoldNatFixN ::
    foreach (d :: Nat) (f :: Expr) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE
        Zero
        (termRepl f)
        (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)))
        :~: ELam
                tm
                (substTy Zero (termRepl f) mp)
                (TCon d)
                ( lamsE
                    bs
                    ( ECase
                        (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) q)
                        (EVar (lamsLen Zero bs))
                        (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) r)
                        [ z
                        , ELam
                            tm2
                            (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) mp2)
                            (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) a2)
                            (substE Zero (termRepl (EApp (shiftEN (Succ (Succ (lamsLen Zero bs))) f) (EVar Zero))) s)
                        ]
                    )
                )
unfoldNatFixN _ f _ _ bs q r z tm2 mp2 a2 s =
    case substLamsE (Succ Zero) (shiftRepl Zero (termRepl f)) (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s) of
        Refl -> case substShiftLamBs (Succ Zero) (shiftRepl Zero (termRepl f)) bs of
            Refl -> case lamsLenShift (Succ Zero) (Succ Zero) bs of
                Refl -> case lamsLenShift Zero (Succ Zero) bs of
                    Refl -> case lamsLenSucc Zero bs of
                        Refl -> case shiftReplNShiftZero (lamsLen Zero bs) (termRepl f) of
                            Refl -> case shiftReplTermN (Succ (lamsLen Zero bs)) f of
                                Refl -> case unfoldNatCaseN (lamsLen Zero bs) f q r z tm2 mp2 a2 s of Refl -> Refl

-- | Erased unfolding identity for 'natFixN' (for the @PNUnroll@ step in T-sem).
eraseUnfoldNatFixN ::
    foreach (d :: Nat) (f :: Expr) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substU
        Zero
        (eraseE f)
        (eraseE (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s))))
        :~: eraseE
                ( ELam
                    tm
                    (substTy Zero (termRepl f) mp)
                    (TCon d)
                    ( lamsE
                        bs
                        ( ECase
                            (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) q)
                            (EVar (lamsLen Zero bs))
                            (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) r)
                            [ z
                            , ELam
                                tm2
                                (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) mp2)
                                (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) a2)
                                (substE Zero (termRepl (EApp (shiftEN (Succ (Succ (lamsLen Zero bs))) f) (EVar Zero))) s)
                            ]
                        )
                    )
                )
eraseUnfoldNatFixN d f tm mp bs q r z tm2 mp2 a2 s =
    case symEq
        ( eraseSubstE
            Zero
            (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
            f
            (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)))
        ) of
        Refl -> case unfoldNatFixN d f tm mp bs q r z tm2 mp2 a2 s of Refl -> Refl

--------------------------------------------------------------------------------
-- Part 3: Open unfolding of natFixR
--------------------------------------------------------------------------------

-- | Open unfolding identity for the retained case body 'natCaseR'.
unfoldNatCaseR ::
    foreach (d :: Nat) (n :: Nat) (f :: Expr) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE (Succ n) (termRepl (shiftEN (Succ n) f)) (natCaseR d n q i co r z tm2 vis2 mp2 a2 s)
        :~: ECaseR
                (substTy (Succ n) (termRepl (shiftEN (Succ n) f)) q)
                i
                (EVar n)
                (substCo (Succ n) (termRepl (shiftEN (Succ n) f)) co)
                (substTy (Succ n) (termRepl (shiftEN (Succ n) f)) r)
                [ ECoLam i (TPro d Zero [] []) z
                , ELamR
                    tm2
                    vis2
                    (substTy (Succ n) (termRepl (shiftEN (Succ n) f)) mp2)
                    (substTy (Succ n) (termRepl (shiftEN (Succ n) f)) a2)
                    ( ECoLam
                        (shiftTy Zero i)
                        (TPro d (Succ Zero) [] [TVar Zero])
                        (substE Zero (termRepl (EApp (shiftEN (Succ (Succ (Succ n))) f) (EVar (Succ Zero)))) s)
                    )
                ]
unfoldNatCaseR _ n f _ i _ _ z _ _ _ _ s =
    case thickSuccLt n of
        Refl -> case substShiftTy (Succ n) (termRepl (shiftEN (Succ n) f)) i of
            Refl -> case shiftReplTermZero (shiftEN (Succ n) f) of
                Refl -> case substShiftE (Succ (Succ n)) (termRepl (shiftEN (Succ (Succ n)) f)) z of
                    Refl -> case shiftShiftTy @Zero @(Succ n) LEZero i of
                        Refl -> case substShiftTy (Succ (Succ n)) (termRepl (shiftEN (Succ (Succ n)) f)) (shiftTy Zero i) of
                            Refl -> case shiftReplTermZero (shiftEN (Succ (Succ n)) f) of
                                Refl ->
                                    case substSubstE
                                        Zero
                                        (Succ (Succ (Succ n)))
                                        LEZero
                                        (termRepl (shiftEN (Succ (Succ (Succ n))) f))
                                        (termRepl (EApp (EVar (Succ (Succ (Succ n)))) (EVar (Succ Zero))))
                                        (shiftE (Succ (Succ (Succ (Succ n)))) s) of
                                        Refl ->
                                            case substShiftE
                                                (Succ (Succ (Succ (Succ n))))
                                                (shiftRepl Zero (termRepl (shiftEN (Succ (Succ (Succ n))) f)))
                                                s of
                                                Refl -> case substRecAppPredR n f of Refl -> Refl

-- | Open unfolding identity for 'natFixR' (substituting @f@ for @rec@ in the fixed-point body).
unfoldNatFixR ::
    foreach (d :: Nat) (f :: Expr) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (bs :: List LamB) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE
        Zero
        (termRepl f)
        (ELamR tm vis mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s)))
        :~: ELamR
                tm
                vis
                (substTy Zero (termRepl f) mp)
                (TCon d)
                ( lamsE
                    bs
                    ( ECaseR
                        (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) q)
                        i
                        (EVar (lamsLen Zero bs))
                        (substCo (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) co)
                        (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) r)
                        [ ECoLam i (TPro d Zero [] []) z
                        , ELamR
                            tm2
                            vis2
                            (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) mp2)
                            (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) a2)
                            ( ECoLam
                                (shiftTy Zero i)
                                (TPro d (Succ Zero) [] [TVar Zero])
                                (substE Zero (termRepl (EApp (shiftEN (Succ (Succ (Succ (lamsLen Zero bs)))) f) (EVar (Succ Zero)))) s)
                            )
                        ]
                    )
                )
unfoldNatFixR d f _ _ _ bs q i co r z tm2 vis2 mp2 a2 s =
    case substLamsE (Succ Zero) (shiftRepl Zero (termRepl f)) (shiftLamBs (Succ Zero) bs) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) of
        Refl -> case substShiftLamBs (Succ Zero) (shiftRepl Zero (termRepl f)) bs of
            Refl -> case lamsLenShift (Succ Zero) (Succ Zero) bs of
                Refl -> case lamsLenShift Zero (Succ Zero) bs of
                    Refl -> case lamsLenSucc Zero bs of
                        Refl -> case shiftReplNShiftZero (lamsLen Zero bs) (termRepl f) of
                            Refl -> case shiftReplTermN (Succ (lamsLen Zero bs)) f of
                                Refl -> case unfoldNatCaseR d (lamsLen Zero bs) f q i co r z tm2 vis2 mp2 a2 s of Refl -> Refl

-- | Erased unfolding identity for 'natFixR' (for the @PNUnroll@ step in T-sem).
eraseUnfoldNatFixR ::
    foreach (d :: Nat) (f :: Expr) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (bs :: List LamB) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substU
        Zero
        (eraseE f)
        (eraseE (ELamR tm vis mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s))))
        :~: eraseE
                ( ELamR
                    tm
                    vis
                    (substTy Zero (termRepl f) mp)
                    (TCon d)
                    ( lamsE
                        bs
                        ( ECaseR
                            (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) q)
                            i
                            (EVar (lamsLen Zero bs))
                            (substCo (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) co)
                            (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) r)
                            [ ECoLam i (TPro d Zero [] []) z
                            , ELamR
                                tm2
                                vis2
                                (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) mp2)
                                (substTy (Succ (lamsLen Zero bs)) (termRepl (shiftEN (Succ (lamsLen Zero bs)) f)) a2)
                                ( ECoLam
                                    (shiftTy Zero i)
                                    (TPro d (Succ Zero) [] [TVar Zero])
                                    (substE Zero (termRepl (EApp (shiftEN (Succ (Succ (Succ (lamsLen Zero bs)))) f) (EVar (Succ Zero)))) s)
                                )
                            ]
                        )
                    )
                )
eraseUnfoldNatFixR d f tm vis mp bs q i co r z tm2 vis2 mp2 a2 s =
    case symEq
        ( eraseSubstE
            Zero
            (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
            f
            (ELamR tm vis mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s)))
        ) of
        Refl -> case unfoldNatFixR d f tm vis mp bs q i co r z tm2 vis2 mp2 a2 s of Refl -> Refl
