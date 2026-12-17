-- The model of the cumulative hierarchy
--
-- Contexts are the sets of the cumulative hierarchy V (the higher inductive
-- type of the HoTT book). It is equivalent to the type of iterative sets,
-- and its type formers are transported from there, so this is a model of
-- every theory.
module CwF.Instances.CumulativeHierarchy where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Models
open import CwF.Instances.SetUniverse

open import SetUniverse.Properties
open import SetUniverse.Instances.CumulativeHierarchy

private
  variable
    ℓ : Level

CumulativeCat : (ℓ : Level) → Category (ℓ-suc ℓ) ℓ
CumulativeCat ℓ = UCat (SetUniverseV {ℓ})

CumulativeCwF : Algebraic.CwF (CumulativeCat ℓ) (ℓ-suc ℓ) ℓ
CumulativeCwF = UCwF SetUniverseV hasUnitV hasΣV

Cumulative-Model : (t : TypeTheory) → Model (CumulativeCat ℓ) t (ℓ-suc ℓ) ℓ
Cumulative-Model t =
  U-Model SetUniverseV hasUnitV hasΣV t
    (λ f _ → supportsAll SetUniverseV hasUnitV hasΣV hasΠV hasEqV has⊥V hasBoolV hasℕV f)
