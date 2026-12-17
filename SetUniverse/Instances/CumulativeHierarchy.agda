{-# OPTIONS --lossy-unification #-}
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
                                                          ; hasUniverseV  to hasUniverseV⁰
                                                          ; hasUniverseΠV to hasUniverseΠV⁰
                                                          ; hasUniverseΣV to hasUniverseΣV⁰ )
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

  hasΠV : hasΠ SetUniverseV
  hasΠV = transportStructure hasΠ (hasΠV⁰ ℓ)

-- The internal universe of V at a successor level.  `hasUniverseΠ` and
-- `hasUniverseΣ` are stated over a universe, a Π and a Σ, so the five
-- structures are transported as one tuple.  Its Π and Σ components are
-- definitionally `hasΠV` and `hasΣV`; the types of `hasUniverseΠV` and
-- `hasUniverseΣV` rely on this.  (Without `--lossy-unification` this block
-- exhausts memory.)
module _ {ℓ : Level} where
  private
    UnivStructure : SetUniverse (ℓ-suc (ℓ-suc ℓ)) (ℓ-suc ℓ) → Type (ℓ-suc (ℓ-suc ℓ))
    UnivStructure SU = Σ[ 𝒰 ∈ hasUniverse SU ] Σ[ P ∈ hasΠ SU ] Σ[ S ∈ hasΣ SU ]
                         hasUniverseΠ SU 𝒰 P × hasUniverseΣ SU 𝒰 S

    univStructureV : UnivStructure (SetUniverseV {ℓ-suc ℓ})
    univStructureV = transportStructure {ℓ-suc ℓ} UnivStructure
      (hasUniverseV⁰ ℓ , hasΠV⁰ (ℓ-suc ℓ) , hasΣV⁰ (ℓ-suc ℓ) , hasUniverseΠV⁰ ℓ , hasUniverseΣV⁰ ℓ)

  hasUniverseV : hasUniverse (SetUniverseV {ℓ-suc ℓ})
  hasUniverseV = univStructureV .fst

  hasUniverseΠV : hasUniverseΠ SetUniverseV hasUniverseV (hasΠV {ℓ-suc ℓ})
  hasUniverseΠV = univStructureV .snd .snd .snd .fst

  hasUniverseΣV : hasUniverseΣ SetUniverseV hasUniverseV (hasΣV {ℓ-suc ℓ})
  hasUniverseΣV = univStructureV .snd .snd .snd .snd
