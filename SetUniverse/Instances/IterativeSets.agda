module SetUniverse.Instances.IterativeSets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Unit

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Identity

open import SetUniverse.Base

module _ (ℓ : Level) where
  BareSetUniverseV : BareSetUniverse ℓ (V⁰ {ℓ})
  BareSetUniverseV .BareSetUniverse.isSetU  = isSetV⁰
  BareSetUniverseV .BareSetUniverse.El      = El⁰
  BareSetUniverseV .BareSetUniverse.isSetEl = isSetEl⁰

  hasUnitV : hasUnit BareSetUniverseV
  hasUnitV .hasUnit.Unit          = unit⁰
  hasUnitV .hasUnit.isContrElUnit = subst isContr (sym El⁰unit⁰IsUnit*) isContrUnit*

  hasΣV : hasΣ BareSetUniverseV
  hasΣV .hasΣ.Sigma        = Σ⁰
  hasΣV .hasΣ.SigmaIso _ _ = idIso

  SetUniverseV : SetUniverse ℓ (V⁰ {ℓ})
  SetUniverseV .SetUniverse.𝒰         = BareSetUniverseV
  SetUniverseV .SetUniverse.hasUnit𝒰  = hasUnitV
  SetUniverseV .SetUniverse.hasΣ𝒰 = hasΣV

  hasΠV : hasΠ BareSetUniverseV
  hasΠV .hasΠ.Pi        = Π⁰
  hasΠV .hasΠ.PiIso _ _ = idIso

  hasEqV : hasEq BareSetUniverseV
  hasEqV .hasEq.Eq          = Id⁰
  hasEqV .hasEq.EqIso _ _ _ = idIso
