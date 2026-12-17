module SetUniverse.Instances.CumulativeHierarchy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.IsCumulativeHierarchy
open import Cubical.HITs.CumulativeHierarchy

open import Cubical.Data.Sigma

open import SetUniverse.Instances.IterativeSets
  renaming ( SetUniverseV to SetUniverseV⁰ ; hasUnitV to hasUnitV⁰ ; hasΣV to hasΣV⁰
           ; hasΠV to hasΠV⁰ ; hasEqV to hasEqV⁰ ; has⊥V to has⊥V⁰ ; hasBoolV to hasBoolV⁰
           ; hasℕV to hasℕV⁰ )
open import SetUniverse.Base

-- The set universe instance for the cumulative hierarchy.  It is the
-- universe of iterative sets transported along V ≡ V⁰.  The universe
-- and its structures are transported as one Σ-type over the type of
-- codes, so that U is V ℓ definitionally and the structures are stated
-- over SetUniverseV.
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

    -- the structures of a set universe with the given fields
    Structures : (X : Type (ℓ-suc ℓ)) → Fields X → Type (ℓ-suc ℓ)
    Structures X f =
      hasUnit SU × hasΣ SU × hasΠ SU × hasEq SU × has⊥ SU × hasBool SU × hasℕ SU
      where SU = mk X f

    V-Universe : Σ[ f ∈ Fields (V ℓ) ] Structures (V ℓ) f
    V-Universe =
      subst⁻ (λ X → Σ[ f ∈ Fields X ] Structures X f) V≡V⁰
        ( (isSetV⁰ , El⁰ , isSetEl⁰)
        , subst hasUnit V⁰≡mk (hasUnitV⁰ ℓ) , subst hasΣ V⁰≡mk (hasΣV⁰ ℓ)
        , subst hasΠ V⁰≡mk (hasΠV⁰ ℓ) , subst hasEq V⁰≡mk (hasEqV⁰ ℓ)
        , subst has⊥ V⁰≡mk (has⊥V⁰ ℓ) , subst hasBool V⁰≡mk (hasBoolV⁰ ℓ)
        , subst hasℕ V⁰≡mk (hasℕV⁰ ℓ) )

  SetUniverseV : SetUniverse (ℓ-suc ℓ) ℓ
  SetUniverseV = mk (V ℓ) (V-Universe .fst)

  hasUnitV : hasUnit SetUniverseV
  hasUnitV = V-Universe .snd .fst

  hasΣV : hasΣ SetUniverseV
  hasΣV = V-Universe .snd .snd .fst

  hasΠV : hasΠ SetUniverseV
  hasΠV = V-Universe .snd .snd .snd .fst

  hasEqV : hasEq SetUniverseV
  hasEqV = V-Universe .snd .snd .snd .snd .fst

  has⊥V : has⊥ SetUniverseV
  has⊥V = V-Universe .snd .snd .snd .snd .snd .fst

  hasBoolV : hasBool SetUniverseV
  hasBoolV = V-Universe .snd .snd .snd .snd .snd .snd .fst

  hasℕV : hasℕ SetUniverseV
  hasℕV = V-Universe .snd .snd .snd .snd .snd .snd .snd
