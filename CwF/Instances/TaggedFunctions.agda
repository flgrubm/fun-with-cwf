{-# OPTIONS --lossy-unification #-}
-- Iterative sets with tagged functions
--
-- The model of iterative sets, except that a function of the Π-types without
-- η is a function together with a boolean.  Abstraction tags a function with
-- true and application forgets the tag, so β holds but η does not: a function
-- tagged with false is not the abstraction of its application.
--
-- This is the "times bool" model of Boulier, Pédrot and Tabareau, "The Next
-- 700 Syntactical Models of Type Theory" (CPP 2017).
module CwF.Instances.TaggedFunctions where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma
open import Cubical.Data.Bool

open import Cubical.Data.IterativeSets.Base renaming (V⁰ to V ; El⁰ to El)
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Bool

open import Utils.VCat

open import CwF.Base
open import CwF.PiWithoutEta
open import CwF.Models
open import CwF.Instances.IterativeSets

open Algebraic
open ΠWithoutEta-Structure

private
  variable
    ℓ : Level

  open module VCwFOps {ℓ : Level} = CwF (VCwF {ℓ})

V-TaggedΠ-Structure : ΠWithoutEta-Structure (VCwF {ℓ})
V-TaggedΠ-Structure .ΠTy A B x         = Σ⁰ (Π⁰ (A x) (λ y → B (x , y))) (λ _ → bool⁰)
V-TaggedΠ-Structure .Π[]Ty _ _ _       = refl
V-TaggedΠ-Structure .lam f x           = (λ y → f (x , y)) , true*
V-TaggedΠ-Structure .app F (x , y)     = F x .fst y
V-TaggedΠ-Structure .Πβ _              = refl
V-TaggedΠ-Structure .lam[]Tm _ _       = refl , refl
V-TaggedΠ-Structure .app[]Tm _ _ pF i (x , y) = ≡Tm→≡ pF i x .fst y

-- The model: as the one of iterative sets for all the other type formers
V-Tagged-Model : (fs : TypeFormers) → Model (VCat ℓ) fs (ℓ-suc ℓ) ℓ
V-Tagged-Model fs .Model.cwf                     = VCwF
V-Tagged-Model fs .Model.str Π-types-without-η _ = V-TaggedΠ-Structure
V-Tagged-Model fs .Model.str Π-types   w         = V-Model fs .Model.str Π-types w
V-Tagged-Model fs .Model.str Σ-types   w         = V-Model fs .Model.str Σ-types w
V-Tagged-Model fs .Model.str ⊥-type    w         = V-Model fs .Model.str ⊥-type w
V-Tagged-Model fs .Model.str Unit-type w         = V-Model fs .Model.str Unit-type w
V-Tagged-Model fs .Model.str Bool-type w         = V-Model fs .Model.str Bool-type w
V-Tagged-Model fs .Model.str Nat-type  w         = V-Model fs .Model.str Nat-type w
V-Tagged-Model fs .Model.str Eq-types  w         = V-Model fs .Model.str Eq-types w
V-Tagged-Model fs .Model.str Id-types  w         = V-Model fs .Model.str Id-types w
