module SetUniverse.Instances.DecProp where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Data.Nat using (znots)
open import Cubical.Relation.Nullary using (¬_)

open import SetUniverse.Base

open SetUniverse
open Iso

-- The booleans are a set universe: the universe of the decidable
-- propositions, with true standing for the unit type and false for the
-- empty type.

isPropElDecProp : (b : Bool) → isProp (Bool→Type b)
isPropElDecProp b = isPropBool→Type {a = b}

DecProp-SetUniverse : SetUniverse ℓ-zero ℓ-zero
DecProp-SetUniverse .U         = Bool
DecProp-SetUniverse .isSetU    = isSetBool
DecProp-SetUniverse .El        = Bool→Type
DecProp-SetUniverse .isSetEl b = isProp→isSet (isPropElDecProp b)

hasUnitDecProp : hasUnit DecProp-SetUniverse
hasUnitDecProp .hasUnit.UnitU   = true
hasUnitDecProp .hasUnit.UnitIso = iso (λ _ → tt*) (λ _ → tt) (λ _ → refl) (λ _ → refl)

-- A ∧ B, where B may depend on a proof of A
hasΣDecProp : hasΣ DecProp-SetUniverse
hasΣDecProp .hasΣ.SigmaU true  B = B tt
hasΣDecProp .hasΣ.SigmaU false B = false
hasΣDecProp .hasΣ.SigmaIso true  B = iso (λ x → tt , x) snd (λ _ → refl) (λ _ → refl)
hasΣDecProp .hasΣ.SigmaIso false B = iso (λ ()) fst (λ ()) (λ ())

-- A → B
hasΠDecProp : hasΠ DecProp-SetUniverse
hasΠDecProp .hasΠ.PiU true  B = B tt
hasΠDecProp .hasΠ.PiU false B = true
hasΠDecProp .hasΠ.PiIso true  B = iso (λ y _ → y) (λ f → f tt) (λ _ → refl) (λ _ → refl)
hasΠDecProp .hasΠ.PiIso false B = iso (λ _ ()) (λ _ → tt) (λ _ → funExt (λ ())) (λ _ → refl)

-- any two proofs are equal
hasEqDecProp : hasEq DecProp-SetUniverse
hasEqDecProp .hasEq.EqU _ _ _   = true
hasEqDecProp .hasEq.EqIso A a b =
  iso (λ _ → isPropElDecProp A a b) (λ _ → tt)
      (λ _ → isProp→isSet (isPropElDecProp A) a b _ _) (λ _ → refl)

has⊥DecProp : has⊥ DecProp-SetUniverse
has⊥DecProp .has⊥.EmptyU   = false
has⊥DecProp .has⊥.EmptyIso = idIso

-- All the types of the universe are propositions, so it does not contain
-- the booleans or the natural numbers
¬hasBoolDecProp : ¬ hasBool DecProp-SetUniverse
¬hasBoolDecProp h =
  true≢false (isOfHLevelRetractFromIso 1 (invIso BoolIso) (isPropElDecProp BoolU) _ _)
  where open hasBool h

¬hasℕDecProp : ¬ hasℕ DecProp-SetUniverse
¬hasℕDecProp h = znots (isOfHLevelRetractFromIso 1 (invIso NatIso) (isPropElDecProp NatU) 0 1)
  where open hasℕ h
