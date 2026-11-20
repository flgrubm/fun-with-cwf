module SetUniverse.Instances.FinSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv

open import Cubical.Data.Unit
open import Cubical.Data.SumFin
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (Bool ; true ; false ; Bool→Type)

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

  has⊥ℕ : has⊥ SetUniverseℕ
  has⊥ℕ .has⊥.EmptyU   = 0
  has⊥ℕ .has⊥.EmptyIso = idIso

  hasBoolℕ : hasBool SetUniverseℕ
  hasBoolℕ .hasBool.BoolU   = 2
  hasBoolℕ .hasBool.BoolIso = equivToIso SumFin2≃Bool

  -- the truth value `b` as a finite set
  Bool→ℕ≃ : (b : Bool)
          → ----------------------------
            Fin (Bool→ℕ b) ≃ Bool→Type b
  Bool→ℕ≃ true  = Fin1≃Unit
  Bool→ℕ≃ false = idEquiv _

  hasEqℕ : hasEq SetUniverseℕ
  hasEqℕ .hasEq.EqU n a b   = Bool→ℕ (SumFin≡ n a b)
  hasEqℕ .hasEq.EqIso n a b = equivToIso (compEquiv (Bool→ℕ≃ _) (invEquiv (SumFin≡≃ n a b)))

  -- No `hasW`: a W-type of finite sets need not be finite (W with labels
  -- `Fin 2` and branchings `Fin 0`, `Fin 1` is ℕ).
