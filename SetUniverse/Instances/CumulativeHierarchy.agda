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

-- The set universe instance for the cumulative hierarchy.  It is the
-- universe of iterative sets transported along V ≡ V⁰.  The universe
-- and its structure are transported as one Σ-type over the type of
-- codes, so that Code is V ℓ definitionally and hasUnitV and hasΣV are
-- stated over SetUniverseV.
module _ {ℓ : Level} where

  private
    -- The fields of a set universe other than Code
    Fields : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
    Fields X = isSet X × Σ[ El ∈ (X → Type ℓ) ] ((x : X) → isSet (El x))

    mk : (X : Type (ℓ-suc ℓ)) → Fields X → SetUniverse (ℓ-suc ℓ) ℓ
    mk X _       .SetUniverse.Code      = X
    mk X (s , _) .SetUniverse.isSetCode = s
    mk X (_ , e) .SetUniverse.El        = e .fst
    mk X (_ , e) .SetUniverse.isSetEl   = e .snd

    UnitΣUniverse : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
    UnitΣUniverse X = Σ[ f ∈ Fields X ] hasUnit (mk X f) × hasΣ (mk X f)

    V-UnitΣUniverse : UnitΣUniverse (V ℓ)
    V-UnitΣUniverse = subst⁻ UnitΣUniverse V≡V⁰
      ((isSetV⁰ , El⁰ , isSetEl⁰) , hasUnitV⁰ ℓ , hasΣV⁰ ℓ)

  SetUniverseV : SetUniverse (ℓ-suc ℓ) ℓ
  SetUniverseV = mk (V ℓ) (V-UnitΣUniverse .fst)

  hasUnitV : hasUnit SetUniverseV
  hasUnitV = V-UnitΣUniverse .snd .fst

  hasΣV : hasΣ SetUniverseV
  hasΣV = V-UnitΣUniverse .snd .snd

  -- TODO: implement hasΠV : hasΠ SetUniverseV, this is a bit more tedious but should be easy using the SIP
