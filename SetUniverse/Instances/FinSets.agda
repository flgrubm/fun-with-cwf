module SetUniverse.Instances.FinSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv

open import Cubical.Data.Unit
open import Cubical.Data.SumFin
import Cubical.Data.Fin as F
import Cubical.Data.Fin.Properties as F
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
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

  -- The natural numbers are not finite: a bijection between `Fin n` and ℕ
  -- would give an injection from `Fin (suc n)` to `Fin n`
  ¬hasℕℕ : ¬ hasℕ SetUniverseℕ
  ¬hasℕℕ h =
    i≢j (F.Fin-fst-≡ {n = suc NatU} {i = i} {j = j} (isoInvInjective NatIso (i .fst) (j .fst)
           (sym (SumFin→Fin→SumFin _) ∙∙ cong Fin→SumFin fi≡fj ∙∙ SumFin→Fin→SumFin _)))
    where
      open hasℕ h

      f : F.Fin (suc NatU) → F.Fin NatU
      f k = SumFin→Fin (NatIso .Iso.inv (k .fst))

      ph = F.pigeonhole {m = NatU} {n = suc NatU} (0 , refl) f

      i j : F.Fin (suc NatU)
      i = ph .fst
      j = ph .snd .fst

      i≢j : ¬ i ≡ j
      i≢j = ph .snd .snd .fst

      fi≡fj : f i ≡ f j
      fi≡fj = ph .snd .snd .snd
