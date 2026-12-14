{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE NoImplicitPrelude #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE SizedTypes #-}
{-# LANGUAGE TypeApplications #-}

{- | Self-contained SizedTypes (@Size@/@ExtSize@, @<#@/@<=#@, @Delayed@,
@delay@/@force@, coinductive datatypes, @coerceSize@ with covariant
@sizeSubCov#@ and contravariant @sizeSubContra#@, and @closeCo@) example.
-}
module DepSized (
    Bool' (..),
    SNat (..),
    SList (..),
    ESList (..),
    BoxedSList (..),
    CoBox (..),
    CoDelayBox (..),
    CoStream (..),
    emptySList,
    singletonSList,
    consSList,
    headOrSList,
    emptyESList,
    consESList,
    unCoBox,
    mkDelayedPoly,
    forceDelayedPoly,
    coerceReflSList,
    coerceDelayedSub,
    widenSListPhase2,
    widenESListInf,
    widenBoxedSList,
    narrowCoBox,
    narrowCoDelayBox,
    narrowCoDelayInf,
    closeCoDelayBox,
    closeCoStream,
    closeDelayed,
    forceClosedCoDelay,
) where

import Data.Kind (Type)
import GHC.Matchability (U)
import GHC.Size

data Bool' = F | T

data SNat (i :: Size) where
    SZ :: forall (i :: Size). SNat i
    SS :: forall (i :: Size) (j :: Size). (j <# i) => SNat j -> SNat i

data SList (i :: Size) a where
    SNil :: forall (i :: Size) a. SList i a
    SCons :: forall (i :: Size) (j :: Size) a. (j <# i) => a -> SList j a -> SList i a

data ESList (s :: ExtSize) a where
    ESNil :: forall (s :: ExtSize) a. ESList s a
    ESCons :: forall (s :: ExtSize) (j :: Size) a. (j <# s) => a -> ESList (Fin j) a -> ESList s a

data BoxedSList (i :: Size) a = MkBoxedSList (SList i a)

{-# COINDUCTIVE CoBox #-}
data CoBox (i :: Size) a = MkCoBox a

{-# COINDUCTIVE CoDelayBox #-}
data CoDelayBox (f :: Size %U -> Type) (s :: ExtSize) a = MkCoDelayBox a (Delayed s f)

{-# COINDUCTIVE CoStream #-}
data CoStream (f :: Size %U -> Type) (s :: ExtSize) = MkCoStream (Delayed s f)

emptySList :: forall (i :: Size) a. SList i a
emptySList = SNil

singletonSList :: forall a. a -> SList (SizeUp Size0) a
singletonSList x = SCons x (SNil @Size0)

consSList :: forall (i :: Size) a. a -> SList i a -> SList (SizeUp i) a
consSList x xs = SCons x xs

headOrSList :: forall (i :: Size) a. a -> SList i a -> a
headOrSList d SNil = d
headOrSList _ (SCons x _) = x

emptyESList :: forall a. ESList Infty a
emptyESList = ESNil

consESList :: forall (j :: Size) a. a -> ESList (Fin j) a -> ESList Infty a
consESList x xs = ESCons x xs

unCoBox :: forall (i :: Size) a. CoBox i a -> a
unCoBox (MkCoBox x) = x

mkDelayedPoly ::
    forall (i :: Size) (f :: Size %U -> Type).
    (forall (j :: Size). (j <# i) => f j) ->
    Delayed i f
mkDelayedPoly mk = delay @i (\ @j -> mk @j)

forceDelayedPoly ::
    forall (i :: Size) (j :: Size) (f :: Size %U -> Type).
    (j <# i) =>
    Delayed i f ->
    f j
forceDelayedPoly d = force @i @j d

coerceReflSList :: forall (i :: Size) a. SList i a -> SList i a
coerceReflSList xs = coerceSize @(SList i a) @(SList i a) xs

coerceDelayedSub ::
    forall (i :: Size) (j :: Size) (f :: Size %U -> Type).
    (j <=# i) =>
    Delayed i f ->
    Delayed j f
coerceDelayedSub d = coerceSize @(Delayed i f) @(Delayed j f) d

widenSListPhase2 :: forall (i :: Size) (j :: Size) a. (i <=# j) => SList i a -> SList j a
widenSListPhase2 xs = coerceSize @(SList i a) @(SList j a) xs

widenESListInf :: forall (i :: Size) a. ESList (Fin i) a -> ESList Infty a
widenESListInf xs = coerceSize @(ESList (Fin i) a) @(ESList Infty a) xs

widenBoxedSList :: forall (i :: Size) (j :: Size) a. (i <=# j) => BoxedSList i a -> BoxedSList j a
widenBoxedSList b = coerceSize @(BoxedSList i a) @(BoxedSList j a) b

narrowCoBox :: forall (i :: Size) (j :: Size) a. (j <=# i) => CoBox i a -> CoBox j a
narrowCoBox c = coerceSize @(CoBox i a) @(CoBox j a) c

narrowCoDelayBox ::
    forall (f :: Size %U -> Type) (s :: ExtSize) (t :: ExtSize) a.
    (t <=# s) =>
    CoDelayBox f s a ->
    CoDelayBox f t a
narrowCoDelayBox c = coerceSize @(CoDelayBox f s a) @(CoDelayBox f t a) c

narrowCoDelayInf ::
    forall (f :: Size %U -> Type) (i :: Size) a.
    CoDelayBox f Infty a ->
    CoDelayBox f (Fin i) a
narrowCoDelayInf c = coerceSize @(CoDelayBox f Infty a) @(CoDelayBox f (Fin i) a) c

closeCoDelayBox ::
    forall (f :: Size %U -> Type) a.
    (forall (i :: Size). CoDelayBox f (Fin i) a) ->
    CoDelayBox f Infty a
closeCoDelayBox k = closeCo @(\s -> CoDelayBox f s a) (\ @i -> k @i)

closeCoStream ::
    forall (f :: Size %U -> Type).
    (forall (i :: Size). CoStream f (Fin i)) ->
    CoStream f Infty
closeCoStream k = closeCo @(CoStream f) k

closeDelayed ::
    forall (f :: Size %U -> Type).
    (forall (i :: Size). Delayed (Fin i) f) ->
    Delayed Infty f
closeDelayed k = closeCo @(\s -> Delayed s f) (\ @i -> k @i)

forceClosedCoDelay ::
    forall (f :: Size %U -> Type) (j :: Size) a.
    (forall (i :: Size). CoDelayBox f (Fin i) a) ->
    f j
forceClosedCoDelay k = case closeCoDelayBox @f @a k of
    MkCoDelayBox _ d -> force @Infty @j d
