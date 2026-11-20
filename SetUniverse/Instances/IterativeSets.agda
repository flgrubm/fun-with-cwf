module SetUniverse.Instances.IterativeSets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Unit

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Identity
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Bool
open import Cubical.Data.IterativeSets.W

open import SetUniverse.Base

module _ (ℓ : Level) where
  SetUniverseV : SetUniverse (ℓ-suc ℓ) ℓ
  SetUniverseV .SetUniverse.U      = V⁰
  SetUniverseV .SetUniverse.isSetU = isSetV⁰
  SetUniverseV .SetUniverse.El        = El⁰
  SetUniverseV .SetUniverse.isSetEl   = isSetEl⁰

  hasUnitV : hasUnit SetUniverseV
  hasUnitV .hasUnit.UnitU   = unit⁰
  hasUnitV .hasUnit.UnitIso = idIso

  hasΣV : hasΣ SetUniverseV
  hasΣV .hasΣ.SigmaU       = Σ⁰
  hasΣV .hasΣ.SigmaIso _ _ = idIso


  hasΠV : hasΠ SetUniverseV
  hasΠV .hasΠ.PiU       = Π⁰
  hasΠV .hasΠ.PiIso _ _ = idIso

  hasEqV : hasEq SetUniverseV
  hasEqV .hasEq.EqU         = Id⁰
  hasEqV .hasEq.EqIso _ _ _ = idIso

  has⊥V : has⊥ SetUniverseV
  has⊥V .has⊥.EmptyU   = empty⁰
  has⊥V .has⊥.EmptyIso = invIso LiftIso

  hasBoolV : hasBool SetUniverseV
  hasBoolV .hasBool.BoolU   = bool⁰
  hasBoolV .hasBool.BoolIso = invIso LiftIso

  -- `El⁰ (W⁰ A B)` is `W (El⁰ A) (El⁰ ∘ B)` by definition.
  hasWV : hasW SetUniverseV
  hasWV .hasW.WU       = W⁰
  hasWV .hasW.WIso _ _ = idIso
