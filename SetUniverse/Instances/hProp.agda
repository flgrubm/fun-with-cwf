module SetUniverse.Instances.hProp  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function

open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Empty
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Data.Nat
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

  -- The only internal universe of propositions is the trivial one: a single
  -- code, decoding to the true proposition.
  hasUniverse-hProp : hasUniverse hProp-SetUniverse
  hasUniverse-hProp .hasUniverse.Univ     = Unit* , isPropUnit*
  hasUniverse-hProp .hasUniverse.decode _ = Unit* , isPropUnit*

  hasUniverseΠ-hProp : hasUniverseΠ hProp-SetUniverse hasUniverse-hProp hasΠ-hProp
  hasUniverseΠ-hProp .hasUniverseΠ.piU _ _        = tt*
  hasUniverseΠ-hProp .hasUniverseΠ.decode-piU _ _ =
    Σ≡Prop (λ _ → isPropIsProp) (isoToPath (iso (λ _ _ → tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl)))

  hasUniverseΣ-hProp : hasUniverseΣ hProp-SetUniverse hasUniverse-hProp hasΣ-hProp
  hasUniverseΣ-hProp .hasUniverseΣ.sigU _ _        = tt*
  hasUniverseΣ-hProp .hasUniverseΣ.decode-sigU _ _ =
    Σ≡Prop (λ _ → isPropIsProp) (isoToPath (iso (λ _ → tt* , tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl)))
