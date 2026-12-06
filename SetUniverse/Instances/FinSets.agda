module SetUniverse.Instances.FinSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv

open import Cubical.Data.Unit
open import Cubical.Data.SumFin
open import Cubical.Data.Nat

open import SetUniverse.Base

open BareSetUniverse

module _ where
  BareSetUniverseℕ : BareSetUniverse ℓ-zero ℕ
  BareSetUniverseℕ .isSetU    = isSetℕ
  BareSetUniverseℕ .El n      = Fin n
  BareSetUniverseℕ .isSetEl n = isSetFin {k = n}

  hasUnitℕ : hasUnit BareSetUniverseℕ
  hasUnitℕ .hasUnit.Unit          = 1
  hasUnitℕ .hasUnit.isContrElUnit = isContrSumFin1

  hasΣℕ : hasΣ BareSetUniverseℕ
  hasΣℕ .hasΣ.Sigma _      = totalSum
  hasΣℕ .hasΣ.SigmaIso _ _ = equivToIso (invEquiv (SumFinΣ≃ _ _))

  SetUniverseℕ : SetUniverse ℓ-zero ℕ
  SetUniverseℕ .SetUniverse.𝒰 = BareSetUniverseℕ
  SetUniverseℕ .SetUniverse.hasUnit𝒰 = hasUnitℕ
  SetUniverseℕ .SetUniverse.hasΣ𝒰 = hasΣℕ

  hasΠℕ : hasΠ BareSetUniverseℕ
  hasΠℕ .hasΠ.Pi _      = totalProd
  hasΠℕ .hasΠ.PiIso _ _ = equivToIso (invEquiv (SumFinΠ≃ _ _))
