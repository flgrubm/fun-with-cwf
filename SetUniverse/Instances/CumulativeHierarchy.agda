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
-- codes, so that U is V ℓ definitionally and hasUnitV and hasΣV are
-- stated over SetUniverseV.
module _ {ℓ : Level} where

  private
    -- The fields of a set universe other than U
    Fields : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
    Fields X = isSet X × Σ (X → Type ℓ) (λ El → (x : X) → isSet (El x))

    mk : (X : Type (ℓ-suc ℓ)) → Fields X → SetUniverse (ℓ-suc ℓ) ℓ
    mk X _       .SetUniverse.U      = X
    mk X (s , _) .SetUniverse.isSetU = s
    mk X (_ , e) .SetUniverse.El        = e .fst
    mk X (_ , e) .SetUniverse.isSetEl   = e .snd

    -- the iterative sets, rebuilt by mk (SetUniverse has no η, so they are
    -- only equal fieldwise)
    V⁰≡mk : SetUniverseV⁰ ℓ ≡ mk _ (isSetV⁰ , El⁰ , isSetEl⁰)
    V⁰≡mk i .SetUniverse.U       = SetUniverseV⁰ ℓ .SetUniverse.U
    V⁰≡mk i .SetUniverse.isSetU  = SetUniverseV⁰ ℓ .SetUniverse.isSetU
    V⁰≡mk i .SetUniverse.El      = SetUniverseV⁰ ℓ .SetUniverse.El
    V⁰≡mk i .SetUniverse.isSetEl = SetUniverseV⁰ ℓ .SetUniverse.isSetEl

    UnitΣUniverse : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
    UnitΣUniverse X = Σ[ f ∈ Fields X ] hasUnit (mk X f) × hasΣ (mk X f)

    V-UnitΣUniverse : UnitΣUniverse (V ℓ)
    V-UnitΣUniverse = subst⁻ UnitΣUniverse V≡V⁰
      ((isSetV⁰ , El⁰ , isSetEl⁰) , subst hasUnit V⁰≡mk (hasUnitV⁰ ℓ) , subst hasΣ V⁰≡mk (hasΣV⁰ ℓ))

  SetUniverseV : SetUniverse (ℓ-suc ℓ) ℓ
  SetUniverseV = mk (V ℓ) (V-UnitΣUniverse .fst)

  hasUnitV : hasUnit SetUniverseV
  hasUnitV = V-UnitΣUniverse .snd .fst

  hasΣV : hasΣ SetUniverseV
  hasΣV = V-UnitΣUniverse .snd .snd

  -- TODO: implement hasΠV : hasΠ SetUniverseV, this is a bit more tedious but should be easy using the SIP
