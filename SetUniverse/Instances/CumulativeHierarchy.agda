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
                                                          ; hasΠV        to hasΠV⁰
                                                          ; hasQuotientV to hasQuotientV⁰ )
open import SetUniverse.Base

-- The set universe instance for the cumulative hierarchy.  It is the
-- universe of iterative sets transported along V ≡ V⁰.  Each structure
-- is transported together with the fields of the universe as one Σ-type
-- over the type of codes.  Transport in a Σ-type is componentwise, so
-- the universe component is always SetUniverseV, and U is V ℓ
-- definitionally.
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

    V⁰Fields : Fields V⁰
    V⁰Fields = isSetV⁰ , El⁰ , isSetEl⁰

    -- the iterative sets, rebuilt by mk (SetUniverse has no η, so they are
    -- only equal fieldwise)
    V⁰≡mk : SetUniverseV⁰ ℓ ≡ mk V⁰ V⁰Fields
    V⁰≡mk i .SetUniverse.U       = SetUniverseV⁰ ℓ .SetUniverse.U
    V⁰≡mk i .SetUniverse.isSetU  = SetUniverseV⁰ ℓ .SetUniverse.isSetU
    V⁰≡mk i .SetUniverse.El      = SetUniverseV⁰ ℓ .SetUniverse.El
    V⁰≡mk i .SetUniverse.isSetEl = SetUniverseV⁰ ℓ .SetUniverse.isSetEl

  SetUniverseV : SetUniverse (ℓ-suc ℓ) ℓ
  SetUniverseV = mk (V ℓ) (subst⁻ Fields V≡V⁰ V⁰Fields)

  -- A structure on the universe of iterative sets, transported to SetUniverseV
  transportStructure : (S : SetUniverse (ℓ-suc ℓ) ℓ → Type (ℓ-suc ℓ))
                     → S (SetUniverseV⁰ ℓ) → S SetUniverseV
  transportStructure S s =
    subst⁻ (λ X → Σ[ f ∈ Fields X ] S (mk X f)) V≡V⁰ (V⁰Fields , subst S V⁰≡mk s) .snd

  hasUnitV : hasUnit SetUniverseV
  hasUnitV = transportStructure hasUnit (hasUnitV⁰ ℓ)

  hasΣV : hasΣ SetUniverseV
  hasΣV = transportStructure hasΣ (hasΣV⁰ ℓ)

  hasQuotientV : hasQuotient SetUniverseV
  hasQuotientV = transportStructure hasQuotient (hasQuotientV⁰ ℓ)

  -- TODO: implement hasΠV : hasΠ SetUniverseV, this is a bit more tedious but should be easy using the SIP
