module SetUniverse.Instances.FinSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv

open import Cubical.Data.Unit
open import Cubical.Data.SumFin
open import Cubical.Data.Nat

open import SetUniverse.Base

open SetUniverse

module _ where
  SetUniverseℕ : SetUniverse ℓ-zero ℓ-zero
  SetUniverseℕ .U      = ℕ
  SetUniverseℕ .isSetU = isSetℕ
  SetUniverseℕ .El n      = Fin n
  SetUniverseℕ .isSetEl n = isSetFin {k = n}

  hasUnitℕ : hasUnit SetUniverseℕ
  hasUnitℕ .hasUnit.UnitU   = 1
  hasUnitℕ .hasUnit.UnitIso = isContr→Iso isContrSumFin1 isContrUnit*

  hasΣℕ : hasΣ SetUniverseℕ
  hasΣℕ .hasΣ.SigmaU _     = totalSum
  hasΣℕ .hasΣ.SigmaIso _ _ = equivToIso (invEquiv (SumFinΣ≃ _ _))


  hasΠℕ : hasΠ SetUniverseℕ
  hasΠℕ .hasΠ.PiU _     = totalProd
  hasΠℕ .hasΠ.PiIso _ _ = equivToIso (invEquiv (SumFinΠ≃ _ _))
