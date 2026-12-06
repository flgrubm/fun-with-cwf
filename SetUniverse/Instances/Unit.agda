module SetUniverse.Instances.Unit  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Unit

open import SetUniverse.Base

open SetUniverse

module _ (ℓ : Level) where
  Unit-SetUniverse : SetUniverse ℓ ℓ
  Unit-SetUniverse .Code      = Unit*
  Unit-SetUniverse .isSetCode = isSetUnit*
  Unit-SetUniverse .El x      = Unit*
  Unit-SetUniverse .isSetEl _ = isSetUnit*

  hasΣUnit : hasΣ Unit-SetUniverse
  hasΣUnit .hasΣ.Sigma A x = tt*
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.fun x = tt* , tt*
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.inv x = tt*
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.sec (tt* , tt*) = refl
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.ret tt* = refl

  hasUnitUnit : hasUnit Unit-SetUniverse
  hasUnitUnit .hasUnit.Unit = tt*
  hasUnitUnit .hasUnit.isContrElUnit = isContrUnit*


  hasΠUnit : hasΠ Unit-SetUniverse
  hasΠUnit .hasΠ.Pi A B = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.fun _ _ = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.inv _ = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.sec _ _ _ = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.ret tt* = refl

