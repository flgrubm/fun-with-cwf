module SetUniverse.Instances.Unit  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Unit

open import SetUniverse.Base

open BareSetUniverse

module _ (ℓ : Level) where
  Unit-SetUniverse-Base : BareSetUniverse ℓ (Unit* {ℓ})
  Unit-SetUniverse-Base .isSetU = isSetUnit*
  Unit-SetUniverse-Base .El x = Unit*
  Unit-SetUniverse-Base .isSetEl _ = isSetUnit*

  hasΣUnit : hasΣ Unit-SetUniverse-Base
  hasΣUnit .hasΣ.Sigma A x = tt*
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.fun x = tt* , tt*
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.inv x = tt*
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.sec (tt* , tt*) = refl
  hasΣUnit .hasΣ.SigmaIso _ _ .Iso.ret tt* = refl

  hasUnitUnit : hasUnit Unit-SetUniverse-Base
  hasUnitUnit .hasUnit.Unit = tt*
  hasUnitUnit .hasUnit.isContrElUnit = isContrUnit*

  Unit-SetUniverse : SetUniverse ℓ Unit*
  Unit-SetUniverse .SetUniverse.𝒰 = Unit-SetUniverse-Base
  Unit-SetUniverse .SetUniverse.hasUnit𝒰 = hasUnitUnit
  Unit-SetUniverse .SetUniverse.hasΣ𝒰 = hasΣUnit

  hasΠUnit : hasΠ Unit-SetUniverse-Base
  hasΠUnit .hasΠ.Pi A B = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.fun _ _ = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.inv _ = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.sec _ _ _ = tt*
  hasΠUnit .hasΠ.PiIso _ _ .Iso.ret tt* = refl

