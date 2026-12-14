module SetUniverse.Instances.hProp  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Empty
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.W.W using (sup-W ; WInd2) renaming (W to 𝕎)
open import Cubical.Relation.Nullary

open import SetUniverse.Base

open SetUniverse
open has⊥
open hasUnit
open hasBool
open hasℕ
open hasΣ
open hasΠ
open hasEq
open hasW


-- A W-type with a proposition of labels is a proposition
isPropW : {ℓ ℓ' : Level} {S : Type ℓ} {P : S → Type ℓ'} → isProp S → isProp (𝕎 S P)
isPropW {S = S} {P} hS = WInd2 S P S P (λ w x → w ≡ x) λ {s} {f} {s'} {f'} IH i →
  sup-W (hS s s' i) (funExtDep {A = λ j → P (hS s s' j)} (λ {p} {p'} _ → IH p p') i)

module _ (ℓ : Level) where

  hProp-SetUniverse : SetUniverse (ℓ-suc ℓ) ℓ
  hProp-SetUniverse .U         = hProp ℓ
  hProp-SetUniverse .isSetU    = isSetHProp
  hProp-SetUniverse .El        = fst
  hProp-SetUniverse .isSetEl P = isProp→isSet (P .snd)

  has⊥-hProp : has⊥ hProp-SetUniverse
  has⊥-hProp .EmptyU   = ⊥* , isProp⊥*
  has⊥-hProp .EmptyIso = equivToIso (uninhabEquiv⊥ (λ { () }))

  hasUnit-hProp : hasUnit hProp-SetUniverse
  hasUnit-hProp .UnitU   = Unit* , isPropUnit*
  hasUnit-hProp .UnitIso = idIso

  hasΣ-hProp : hasΣ hProp-SetUniverse
  hasΣ-hProp .SigmaU A B   = Σ (fst A) (fst ∘ B) , isPropΣ (snd A) (snd ∘ B)
  hasΣ-hProp .SigmaIso A B = idIso

  hasΠ-hProp : hasΠ hProp-SetUniverse
  hasΠ-hProp .PiU A B   = ((x : fst A) → fst (B x)) , isPropΠ (snd ∘ B)
  hasΠ-hProp .PiIso A B = idIso

  hasEq-hProp : hasEq hProp-SetUniverse
  hasEq-hProp .EqU A x y   = (x ≡ y) , (isProp→isSet (snd A) x y)
  hasEq-hProp .EqIso A x y = idIso

  ¬hasBool-hProp : ¬ hasBool hProp-SetUniverse
  ¬hasBool-hProp h = true≢false (isOfHLevelRetractFromIso 1 (invIso (h .BoolIso)) (h .BoolU .snd) _ _)

  ¬hasℕ-hProp : ¬ hasℕ hProp-SetUniverse
  ¬hasℕ-hProp h = znots (isOfHLevelRetractFromIso 1 (invIso (h .NatIso)) (h .NatU .snd) 0 1)

  hasW-hProp : hasW hProp-SetUniverse
  hasW-hProp .WU A B   = 𝕎 (fst A) (fst ∘ B) , isPropW (snd A)
  hasW-hProp .WIso A B = idIso
