module SetUniverse.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function

open import Cubical.Data.Sigma
open import Cubical.Data.Unit hiding (Unit)

-- A "bare set universe" is a set U of codes with a decoding function
-- El into h-sets: a Tarski-style universe of sets in the sense of
-- Najmaei and van der Weide, "A General Construction of Strict Models
-- in HoTT", §6.1.  The type formers below are weak: El of a code is
-- only isomorphic to the type it stands for, not definitionally equal.
-- That U and El are sets is what makes presheaves over U a CwF.
-- We parameterize by U to make it easier to transport between equal
-- types.
record BareSetUniverse {ℓU : Level} (ℓEl : Level) (U : Type ℓU) : Type (ℓ-suc (ℓ-max ℓU ℓEl)) where
  field
    isSetU : isSet U

    El : U → Type ℓEl
    isSetEl : (Γ : U) → isSet (El Γ)

-- Structures on set universes
module _ {ℓU ℓEl : Level} {U : Type ℓU} (𝒰 : BareSetUniverse ℓEl U) where
  open Iso
  open BareSetUniverse 𝒰

  record hasUnit : Type (ℓ-max ℓU ℓEl) where
    field
      Unit : U
      isContrElUnit : isContr (El Unit)

    ElUnit≡Unit* : El Unit ≡ Unit*
    ElUnit≡Unit* = isContr→≡Unit* isContrElUnit

  record hasΣ : Type (ℓ-max ℓU ℓEl) where
    field
      Sigma    : (A : U) → (El A → U) → U
      SigmaIso : (A : U) (B : El A → U)
               → Iso (El (Sigma A B)) (Σ[ x ∈ El A ] El (B x))

    fstSigma : {A : U} {B : El A → U} → El (Sigma A B) → El A
    fstSigma p = SigmaIso _ _ .fun p .fst

    sndSigma : {A : U} {B : El A → U} (p : El (Sigma A B)) → El (B (fstSigma p))
    sndSigma p = SigmaIso _ _ .fun p .snd

    pairSigma : {A : U} {B : El A → U} (x : El A) (y : El (B x)) → El (Sigma A B)
    pairSigma x y = SigmaIso _ _ .inv (x , y)

    ηSigma : {A : U} {B : El A → U} (p : El (Sigma A B))
         → pairSigma (fstSigma p) (sndSigma p) ≡ p
    ηSigma p = SigmaIso _ _ .ret p

    fstPairSigma : {A : U} {B : El A → U} (x : El A) (y : El (B x))
               → fstSigma (pairSigma {B = B} x y) ≡ x
    fstPairSigma x y = cong fst (SigmaIso _ _ .sec (x , y))

    sndPairSigma : {A : U} {B : El A → U} (x : El A) (y : El (B x))
               → PathP (λ i → El (B (fstPairSigma {B = B} x y i))) (sndSigma (pairSigma {B = B} x y)) y
    sndPairSigma x y = cong snd (SigmaIso _ _ .sec (x , y))

    SigmaPathP : ∀ {A} {B} → {x y : El (Sigma A B)}
                 (fst≡ : fstSigma x ≡ fstSigma y)
               → PathP (λ i → El (B (fst≡ i))) (sndSigma x) (sndSigma y) → x ≡ y
    SigmaPathP {x = x} {y = y} fst≡ snd≡ =
      sym (ηSigma x) ∙∙ cong (uncurry pairSigma) (ΣPathP (fst≡ , snd≡)) ∙∙ ηSigma y

  record hasΠ : Type (ℓ-max ℓU ℓEl) where
    field
      Pi : (A : U) (B : El A → U) → U
      PiIso : (A : U) (B : El A → U)
            → Iso (El (Pi A B)) ((x : El A) → El (B x))

    appPi : {A : U} {B : El A → U} (f : El (Pi A B)) (x : El A) → El (B x)
    appPi = PiIso _ _ .fun

    lamPi : {A : U} {B : El A → U} → ((x : El A) → El (B x)) → El (Pi A B)
    lamPi = PiIso _ _ .inv

    βPi : {A : U} {B : El A → U} (f : (x : El A) → El (B x)) → appPi (lamPi f) ≡ f
    βPi = PiIso _ _ .sec

    ηPi : {A : U} {B : El A → U} (f : El (Pi A B)) → lamPi (appPi f) ≡ f
    ηPi = PiIso _ _ .ret

  record hasEq : Type (ℓ-max ℓU ℓEl) where
    field
      Eq : (A : U) → (a b : El A) → U
      EqIso : ∀ A a b → Iso (El (Eq A a b)) (a ≡ b)

    eqIntro : ∀ {A} {a} {b} → a ≡ b → El (Eq A a b)
    eqIntro = EqIso _ _ _ .Iso.inv

    eqElim : ∀ {A} {a} {b} → El (Eq A a b) → a ≡ b
    eqElim = EqIso _ _ _ .Iso.fun

  open import Cubical.Data.Nat
  record hasℕ : Type (ℓ-max ℓU ℓEl) where
    field
      Nat : U
      NatIso : Iso (El Nat) ℕ

  open import Cubical.Data.Empty
  record has⊥ : Type (ℓ-max ℓU ℓEl) where
    field
      Empty : U
      EmptyIso : Iso (El Empty) ⊥

  open import Cubical.Data.Bool
  record hasBool : Type (ℓ-max ℓU ℓEl) where
    field
      -- named like this to avoid clashing with Bool, I'm open to name suggestions
      Boo : U
      BooIso : Iso (El Boo) Bool

-- As we are only interested in set universes with Unit and Σ we use
-- the name "set universe" for these universes
record SetUniverse {ℓU : Level} (ℓEl : Level) (U : Type ℓU) : Type (ℓ-max (ℓ-suc ℓU) (ℓ-suc ℓEl)) where
  field
    𝒰        : BareSetUniverse ℓEl U
    hasUnit𝒰 : hasUnit 𝒰
    hasΣ𝒰    : hasΣ 𝒰

  open BareSetUniverse 𝒰 public
  open hasUnit hasUnit𝒰 public
  open hasΣ hasΣ𝒰 public
