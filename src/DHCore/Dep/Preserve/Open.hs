{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Preservation of visible existential opening and open package-cast push in an arbitrary context.
module DHCore.Dep.Preserve.Open (
    openVisible (..),
    knownPackWitnessOpen (..),
    pushedPackageTypingOpen (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Lemmas (shiftSubstTy, substShiftTy)
import DHCore.Dep.Meta (unreflectTyping)
import DHCore.Dep.Reflect (shiftCohRepl)
import DHCore.Dep.Rel (relWkKind, relWkRCo, toIrrel)
import DHCore.Dep.Step (Value)
import DHCore.Dep.Subst (HitM (..), SubstAtM (..), kindSubst, tySubst, under)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.Internal.Tuple (Tuple2)
import GHC.List (List)

{- | Substitute a type witness under the payload binder, then substitute
the payload. The body returns a type from the outer context.
-}
openVisible ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (schema :: Ty) (w :: Ty) (payload :: Expr) (body :: Expr) (r :: Ty) ->
    HasKind sig g w k ->
    HasType sig g payload (instTy schema w) ->
    HasType sig (ETerm schema : EType k : g) body (shiftTy Zero (shiftTy Zero r)) ->
    HasType sig g (substE Zero (termRepl payload) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body)) r
openVisible sig g k schema w payload body r kw dp db =
    case shiftCohRepl Zero (CoRefl unitBody) (unreflect w) of
        Refl -> case shiftSubstTy Zero Zero LEZero (typeRepl w) (shiftTy Zero r) of
            Refl -> case substShiftTy Zero (typeRepl w) r of
                Refl -> case substShiftTy Zero (termRepl payload) r of
                    Refl ->
                        tySubst
                            sig
                            Zero
                            (ETerm (instTy schema w) : g)
                            g
                            (RANom (CoRefl unitBody))
                            payload
                            (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body)
                            (SZ (Is (ETerm (instTy schema w))) (HitTerm (Is payload) dp))
                            ( tySubst
                                sig
                                (Succ Zero)
                                (ETerm schema : EType k : g)
                                (ETerm (instTy schema w) : g)
                                (RANom (shiftCo Zero (CoRefl unitBody)))
                                (shiftE Zero (unreflect w))
                                body
                                (under @(ETerm schema) sig Zero g (SZ (Is (EType k)) (HitType (Is w) kw)))
                                db
                            )

-- | At a package WHNF, convert the known witness with the marker.
knownPackWitnessOpen ::
    foreach (g :: List Entry) (k2 :: Kind) (w :: Ty) (co :: RCo) ->
    WfKind sig g k2 ->
    SameKindTag k1 k2 ->
    HasKind sig g w k1 ->
    RCoHas sig g co (PackMarker k1) (PackMarker k2) ->
    HasKind sig g (adjustPackWitness k2 w co) k2
knownPackWitnessOpen _ (KTy KClassSort _) _ _ _ SKTypeHead kw dc = KCast SHKType kw (KCAllDom dc)
knownPackWitnessOpen g (KTy (KClassVal _) _) w _ wk SKTy kw dc =
    case wk of
        WfKTy kr ka ->
            let kr' = relWkKind g kr
                ka' = relWkKind g ka
             in KTm (castIndex (WfKTy kr' ka') (unreflectTyping g w kw) (CKindDom (KCAllDom (relWkRCo g dc)))) (RuntimeType kr' ka') Refl
knownPackWitnessOpen _ (KFun _ _ _) _ _ _ SKFun kw dc = KCast SHKFun kw (KCAllDom dc)
knownPackWitnessOpen _ (KCoFun _ _ _) _ _ _ SKCoFun kw dc = KCast SHKCoFun kw (KCAllDom dc)

-- | Recover the precise witness and payload produced by a package cast step in any context @g@.
pushedPackageTypingOpen ::
    foreach (sig :: Sig) (g :: List Entry) (f :: ExistsFlag) (k1 :: Kind) (b1 :: Ty) (k2 :: Kind) (b2 :: Ty) (w :: Ty) (e :: Expr) (co :: RCo) ->
    Value sig g e ->
    SameKindTag k1 k2 ->
    HasType sig g (EPack (TExists f k1 b1) w e) (TExists f k1 b1) ->
    HasKind sig g (TExists h k2 b2) KType ->
    RCoHas sig g co (TExists f k1 b1) (TExists h k2 b2) ->
    Tuple2 (HasKind sig g (PushedWitness f k1 b1 k2 w e co) k2) (HasType sig g (PushedPayload f k1 b1 k2 b2 w e co) (instTy b2 (PushedWitness f k1 b1 k2 w e co)))
pushedPackageTypingOpen sig g f k1 b1 k2 b2 w e co v tags dp@(TyPack _ kw de) target@(KExists wk kb) dc =
    let pkg = EPack (TExists f k1 b1) w e
        marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
        dm = RCPackKind v (toIrrel dp) target dc
        w2 = adjustPackWitness k2 w marker
        kw2 = knownPackWitnessOpen g k2 w marker wk tags kw dm
        kr = kindSubst sig Zero (EType k2 : g) g (RANom (CoRefl unitBody)) (unreflect w2) b2 (SZ (Is (EType k2)) (HitType (Is w2) kw2)) kb
     in (kw2, TyCastR de (RCPackField v tags (toIrrel dp) target dc) (liftedResult kr))
