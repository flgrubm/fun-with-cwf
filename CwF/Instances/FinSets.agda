-- The model of finite sets
--
-- Contexts are natural numbers, standing for the finite sets `Fin n`. The
-- finite sets have all the type formers except the natural numbers, so this
-- is a model of every theory without them.
module CwF.Instances.FinSets where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Foundations.Powerset using (_∈_)

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Models
open import CwF.Instances.SetUniverse

open import SetUniverse.Properties
open import SetUniverse.Instances.FinSets

FinSetCat : Category ℓ-zero ℓ-zero
FinSetCat = UCat SetUniverseℕ

FinSetCwF : Algebraic.CwF FinSetCat ℓ-zero ℓ-zero
FinSetCwF = UCwF SetUniverseℕ hasUnitℕ hasΣℕ

FinSet-Model : (fs : TypeFormers) → ¬ (Nat-type ∈ fs) → Model FinSetCat fs ℓ-zero ℓ-zero
FinSet-Model fs ¬Nat = U-Model SetUniverseℕ hasUnitℕ hasΣℕ fs supports
  where
    supports : (f : TypeFormer) → f ∈ fs → Supports SetUniverseℕ hasUnitℕ hasΣℕ f
    supports Π-types   _ = hasΠℕ
    supports Σ-types   _ = tt*
    supports ⊥-type    _ = has⊥ℕ
    supports Unit-type _ = tt*
    supports Bool-type _ = hasBoolℕ
    supports Nat-type  w = ⊥.rec (¬Nat w)
    supports Eq-types  _ = hasEqℕ
    supports Id-types  _ = hasEqℕ
