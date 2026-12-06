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
  SetUniverseV : SetUniverse (ℓ-suc ℓ) ℓ
  SetUniverseV .SetUniverse.Code      = V⁰
  SetUniverseV .SetUniverse.isSetCode = isSetV⁰
  SetUniverseV .SetUniverse.El        = El⁰
  SetUniverseV .SetUniverse.isSetEl   = isSetEl⁰

  hasUnitV : hasUnit SetUniverseV
  hasUnitV .hasUnit.Unit          = unit⁰
  hasUnitV .hasUnit.isContrElUnit = subst isContr (sym El⁰unit⁰IsUnit*) isContrUnit*

  hasΣV : hasΣ SetUniverseV
  hasΣV .hasΣ.Sigma        = Σ⁰
  hasΣV .hasΣ.SigmaIso _ _ = idIso


  hasΠV : hasΠ SetUniverseV
  hasΠV .hasΠ.Pi        = Π⁰
  hasΠV .hasΠ.PiIso _ _ = idIso

  hasEqV : hasEq SetUniverseV
  hasEqV .hasEq.Eq          = Id⁰
  hasEqV .hasEq.EqIso _ _ _ = idIso
