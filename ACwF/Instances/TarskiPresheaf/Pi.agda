{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.TarskiPresheaf.Pi where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.NaturalTransformation
open import TarskiUniverse.Base
open import TarskiUniverse.Properties
open import Utils.TarskiPresheaf
open import ACwF.Base
open import ACwF.Pi
open import TarskiUniverse.Solver
open import Utils.InternalCategory
open import ACwF.Instances.TarskiPresheaf.Base
open import ACwF.Instances.TarskiPresheaf.Pi.TmNat

open Category
open CategoryStr
open isCategory
open Functor
open FunctorStr
open isFunctor
open NatTrans
open isNatTrans

module _ {ℓob ℓhom ℓU ℓEl : Level} (C : Category ℓob ℓhom) {U : Type ℓU} (Univ : TarskiUniverse ℓEl U) where
  open TarskiUniverse Univ
  open Algebraic (PRESHEAFU C TU)
  open CwF (Psh-CwF C Univ)

  open [_]CodedCategory
  module _ (hasPiTU : hasPi TU) (hasEqTU : hasEq TU) (coded : [ TU ]CodedCategory C) where
    -- Definitions, Restrict and Nat, with this module's parameters applied.
    open PiTmNat C Univ hasPiTU hasEqTU coded

    Psh-Π-structure : Π-Structure (Psh-CwF C Univ)
    -- Restrict.agda builds ΠTy as a functor and Nat.agda proves Π[]Ty clause by
    -- clause: Π[]Ty-ob is exactly Functor≡'s F-ob argument and Π[]Ty-hom exactly
    -- its F-hom argument, so both fields here are pure assembly.
    Psh-Π-structure .Π-Structure.ΠTy = ΠTy
    Psh-Π-structure .Π-Structure.Π[]Ty A B σ =
      Functor≡ (Π[]Ty-ob A B σ) (Π[]Ty-hom A B σ)
    Psh-Π-structure .Π-Structure.ΠTmIso = ΠTmIso-at
    Psh-Π-structure .Π-Structure.lam[]Tm {A = A} {B = B} f σ = lam[]Tm-at A B f σ
