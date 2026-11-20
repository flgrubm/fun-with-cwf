module SetUniverse.Instances.Unit  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Unit
open import Cubical.HITs.SetQuotients as SQ using ([_] ; squash/)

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


  -- a set quotient of the point is the point
  hasQuotientUnit : hasQuotient Unit-SetUniverse
  hasQuotientUnit .hasQuotient.Quot A R                 = tt*
  hasQuotientUnit .hasQuotient.QuotIso _ _ .Iso.fun _   = [ tt* ]
  hasQuotientUnit .hasQuotient.QuotIso _ _ .Iso.inv _   = tt*
  hasQuotientUnit .hasQuotient.QuotIso _ _ .Iso.sec     = SQ.elimProp (λ _ → squash/ _ _) λ _ → refl
  hasQuotientUnit .hasQuotient.QuotIso _ _ .Iso.ret tt* = refl
