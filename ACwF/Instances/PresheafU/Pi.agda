{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.PresheafU.Pi where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import SetUniverse.Base
open import SetUniverse.Properties
open import Utils.PresheafU
open import ACwF.Base
open import ACwF.Pi
open import SetUniverse.Solver
open import Utils.InternalCategory
open import ACwF.Instances.PresheafU.Base
open import ACwF.Instances.PresheafU.Pi.TmNat

open Category
open Functor
open NatTrans

module _ {ℓob ℓhom ℓU ℓEl : Level} (C : Category ℓob ℓhom) {U : Type ℓU} (𝒰 : SetUniverse ℓEl U) (hasUnit𝒰 : hasUnit 𝒰) (hasΣ𝒰 : hasΣ 𝒰) where
  open SetUniverse 𝒰
  open hasUnit hasUnit𝒰
  open hasΣ hasΣ𝒰
  open Algebraic (PRESHEAFU C 𝒰)
  open CwF (Psh-CwF C 𝒰 hasUnit𝒰 hasΣ𝒰)

  open [_]CodedCategory
  module _ (hasΠ𝒰 : hasΠ 𝒰) (hasEq𝒰 : hasEq 𝒰) (coded : [ 𝒰 ]CodedCategory C) where
    -- Definitions, Restrict and Nat, with this module's parameters applied.
    open PiTmNat C 𝒰 hasUnit𝒰 hasΣ𝒰 hasΠ𝒰 hasEq𝒰 coded

    Psh-Π-structure : Π-Structure (Psh-CwF C 𝒰 hasUnit𝒰 hasΣ𝒰)
    -- Restrict.agda builds ΠTy as a functor and Nat.agda proves Π[]Ty clause by
    -- clause: Π[]Ty-ob is exactly Functor≡'s F-ob argument and Π[]Ty-hom exactly
    -- its F-hom argument, so both fields here are pure assembly.
    Psh-Π-structure .Π-Structure.ΠTy = ΠTy
    Psh-Π-structure .Π-Structure.Π[]Ty A B σ =
      Functor≡ (Π[]Ty-ob A B σ) (Π[]Ty-hom A B σ)
    Psh-Π-structure .Π-Structure.ΠTmIso = ΠTmIso-at
    Psh-Π-structure .Π-Structure.lam[]Tm {A = A} {B = B} f σ = lam[]Tm-at A B f σ
