module SetUniverse.Instances.FinSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels

open import Cubical.Data.Unit
open import Cubical.Data.SumFin
open import Cubical.Data.Nat
open import Cubical.Data.Empty.Properties using (uninhabEquiv)

open import Cubical.Relation.Nullary using (Dec ; yes ; no)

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

  -- the number of proofs of a decided proposition
  decSize : {ℓ : Level} {P : Type ℓ}
          → Dec P
          → -------
            ℕ
  decSize (yes _) = 1
  decSize (no _)  = 0

  -- a decided proposition is the finite set of its proofs
  decSizeIso : {ℓ : Level} {P : Type ℓ}
             → isProp P
             → (d : Dec P)
             → ---------------------------
               Iso (Fin (decSize d)) P
  decSizeIso isPropP (yes x) = isContr→Iso isContrSumFin1 (inhProp→isContr x isPropP)
  decSizeIso _       (no ¬x) = equivToIso (uninhabEquiv (λ ()) ¬x)

  hasEqℕ : hasEq SetUniverseℕ
  hasEqℕ .hasEq.EqU _ a b   = decSize (discreteFin a b)
  hasEqℕ .hasEq.EqIso n a b = decSizeIso (isSetFin {k = n} a b) (discreteFin a b)
