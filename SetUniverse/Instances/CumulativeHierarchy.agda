module SetUniverse.Instances.CumulativeHierarchy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.IsCumulativeHierarchy
open import Cubical.HITs.CumulativeHierarchy

open import SetUniverse.Instances.IterativeSets renaming ( BareSetUniverseV to BareSetUniverseV⁰
                                                            ; SetUniverseV     to SetUniverseV⁰
                                                            ; hasΠV              to hasΠV⁰ )
open import SetUniverse.Base

-- The set universe instance for the cumulative hierarchy
module _ {ℓ : Level} where

  BareSetUniverseV : BareSetUniverse ℓ (V ℓ)
  BareSetUniverseV = subst⁻ (BareSetUniverse ℓ) V≡V⁰ (BareSetUniverseV⁰ ℓ)

  SetUniverseV : SetUniverse ℓ (V ℓ)
  SetUniverseV = subst⁻ (SetUniverse ℓ) V≡V⁰ (SetUniverseV⁰ ℓ)

  -- TODO: implement hasΠV : hasΠ BareSetUniverseV, this is a bit more tedious but should be easy using the SIP
