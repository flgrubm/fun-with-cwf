module SetUniverse.Instances.CumulativeHierarchy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.IsCumulativeHierarchy
open import Cubical.HITs.CumulativeHierarchy

open import Cubical.Data.Sigma

open import SetUniverse.Instances.IterativeSets renaming ( SetUniverseV to SetUniverseV⁰
                                                          ; hasUnitV     to hasUnitV⁰
                                                          ; hasΣV        to hasΣV⁰
                                                          ; hasΠV        to hasΠV⁰ )
open import SetUniverse.Base

-- The set universe instance for the cumulative hierarchy
module _ {ℓ : Level} where

  -- The universe is transported together with its structure, so that
  -- hasUnitV and hasΣV are stated over SetUniverseV
  private
    UnitΣUniverse : Type (ℓ-suc ℓ) → Type (ℓ-suc (ℓ-suc ℓ))
    UnitΣUniverse X = Σ[ 𝒰 ∈ SetUniverse ℓ X ] hasUnit 𝒰 × hasΣ 𝒰

    V-UnitΣUniverse : UnitΣUniverse (V ℓ)
    V-UnitΣUniverse = subst⁻ UnitΣUniverse V≡V⁰ (SetUniverseV⁰ ℓ , hasUnitV⁰ ℓ , hasΣV⁰ ℓ)

  SetUniverseV : SetUniverse ℓ (V ℓ)
  SetUniverseV = V-UnitΣUniverse .fst

  hasUnitV : hasUnit SetUniverseV
  hasUnitV = V-UnitΣUniverse .snd .fst

  hasΣV : hasΣ SetUniverseV
  hasΣV = V-UnitΣUniverse .snd .snd

  -- TODO: implement hasΠV : hasΠ SetUniverseV, this is a bit more tedious but should be easy using the SIP
