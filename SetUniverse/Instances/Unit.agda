module SetUniverse.Instances.Unit  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Unit
open import Cubical.Data.Bool using (true≢false)
open import Cubical.Data.Nat using (znots)
open import Cubical.Relation.Nullary using (¬_)

open import SetUniverse.Base

open SetUniverse

module _ (ℓ : Level) where
  Unit-SetUniverse : SetUniverse ℓ ℓ
  Unit-SetUniverse .U      = Unit*
  Unit-SetUniverse .isSetU = isSetUnit*
  Unit-SetUniverse .El x      = Unit*
  Unit-SetUniverse .isSetEl _ = isSetUnit*

  hasΣUnit : hasΣ Unit-SetUniverse
  hasΣUnit .hasΣ.SigmaU A x = tt*
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.fun x = tt* , tt*
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.inv x = tt*
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.sec (tt* , tt*) = refl
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.ret tt* = refl

  hasUnitUnit : hasUnit Unit-SetUniverse
  hasUnitUnit .hasUnit.UnitU = tt*
  hasUnitUnit .hasUnit.UnitIso = idIso

  hasΠUnit : hasΠ Unit-SetUniverse
  hasΠUnit .hasΠ.PiU A B = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.fun _ _ = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.inv _ = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.sec _ _ _ = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.ret tt* = refl

  hasEqUnit : hasEq Unit-SetUniverse
  hasEqUnit .hasEq.EqU _ _ _ = tt*
  hasEqUnit .hasEq.EqIso _ _ _ .Iso.fun _ = refl
  hasEqUnit .hasEq.EqIso _ _ _ .Iso.inv _ = tt*
  hasEqUnit .hasEq.EqIso _ _ _ .Iso.sec _ = isSetUnit* _ _ _ _
  hasEqUnit .hasEq.EqIso _ _ _ .Iso.ret _ = refl

  -- Every type of the universe has exactly one element, so it does not
  -- contain the empty type, the booleans or the natural numbers
  ¬has⊥Unit : ¬ has⊥ Unit-SetUniverse
  ¬has⊥Unit h = h .has⊥.EmptyIso .Iso.fun tt*

  ¬hasBoolUnit : ¬ hasBool Unit-SetUniverse
  ¬hasBoolUnit h = true≢false (isoInvInjective (h .hasBool.BoolIso) _ _ refl)

  ¬hasℕUnit : ¬ hasℕ Unit-SetUniverse
  ¬hasℕUnit h = znots (isoInvInjective (h .hasℕ.NatIso) 0 1 refl)
