module SetUniverse.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma
open import Cubical.HITs.SetQuotients using (_/_ ; [_])
open import Cubical.Data.Unit

-- A "set universe" is a set U of codes with a decoding function
-- El into h-sets: a Tarski-style universe of sets in the sense of
-- Najmaei and van der Weide, "A General Construction of Strict Models
-- in HoTT", §6.1.  The type formers below are weak: El of a code is
-- only isomorphic to the type it stands for, not definitionally equal.
-- That U and El are sets is what makes presheaves over SU a CwF.
record SetUniverse (ℓU ℓEl : Level) : Type (ℓ-suc (ℓ-max ℓU ℓEl)) where
  no-eta-equality

  field
    U : Type ℓU
    isSetU : isSet U

    El : U → Type ℓEl
    isSetEl : (Γ : U) → isSet (El Γ)

-- Structures on set universes
module _ {ℓU ℓEl : Level} (SU : SetUniverse ℓU ℓEl) where
  open Iso
  open SetUniverse SU

  record hasUnit : Type (ℓ-max ℓU ℓEl) where
    no-eta-equality

    field
      UnitU   : U
      UnitIso : Iso (El UnitU) (Unit* {ℓEl})

    isContrElUnit : isContr (El UnitU)
    isContrElUnit = isOfHLevelRetractFromIso 0 UnitIso isContrUnit*

    ElUnit≡Unit* : El UnitU ≡ Unit*
    ElUnit≡Unit* = isContr→≡Unit* isContrElUnit

  record hasΣ : Type (ℓ-max ℓU ℓEl) where
    no-eta-equality

    field
      SigmaU   : (A : U) → (El A → U) → U
      SigmaIso : (A : U) (B : El A → U)
               → Iso (El (SigmaU A B)) (Σ[ x ∈ El A ] El (B x))

    fstSigma : {A : U} {B : El A → U} → El (SigmaU A B) → El A
    fstSigma p = SigmaIso _ _ .fun p .fst

    sndSigma : {A : U} {B : El A → U} (p : El (SigmaU A B)) → El (B (fstSigma p))
    sndSigma p = SigmaIso _ _ .fun p .snd

    pairSigma : {A : U} {B : El A → U} (x : El A) (y : El (B x)) → El (SigmaU A B)
    pairSigma x y = SigmaIso _ _ .inv (x , y)

    ηSigma : {A : U} {B : El A → U} (p : El (SigmaU A B))
         → pairSigma (fstSigma p) (sndSigma p) ≡ p
    ηSigma p = SigmaIso _ _ .ret p

    fstPairSigma : {A : U} {B : El A → U} (x : El A) (y : El (B x))
               → fstSigma (pairSigma {B = B} x y) ≡ x
    fstPairSigma x y = cong fst (SigmaIso _ _ .sec (x , y))

    sndPairSigma : {A : U} {B : El A → U} (x : El A) (y : El (B x))
               → PathP (λ i → El (B (fstPairSigma {B = B} x y i))) (sndSigma (pairSigma {B = B} x y)) y
    sndPairSigma x y = cong snd (SigmaIso _ _ .sec (x , y))

    SigmaPathP : ∀ {A} {B} → {x y : El (SigmaU A B)}
                 (fst≡ : fstSigma x ≡ fstSigma y)
               → PathP (λ i → El (B (fst≡ i))) (sndSigma x) (sndSigma y) → x ≡ y
    SigmaPathP {x = x} {y = y} fst≡ snd≡ =
      sym (ηSigma x) ∙∙ cong (uncurry pairSigma) (ΣPathP (fst≡ , snd≡)) ∙∙ ηSigma y

    -- a canonical pair equals `p` as soon as its components do (β-laws absorbed)
    pairSigma≡ : {A : U} {B : El A → U} {x : El A} {y : El (B x)} {p : El (SigmaU A B)}
                 (fst≡ : x ≡ fstSigma p)
               → PathP (λ i → El (B (fst≡ i))) y (sndSigma p) → pairSigma x y ≡ p
    pairSigma≡ {B = B} fst≡ snd≡ =
      SigmaPathP (fstPairSigma _ _ ∙ fst≡)
                 (compPathP' {B = λ x → El (B x)} (sndPairSigma _ _) snd≡)

  record hasΠ : Type (ℓ-max ℓU ℓEl) where
    no-eta-equality

    field
      PiU : (A : U) (B : El A → U) → U
      PiIso : (A : U) (B : El A → U)
            → Iso (El (PiU A B)) ((x : El A) → El (B x))

    appPi : {A : U} {B : El A → U} (f : El (PiU A B)) (x : El A) → El (B x)
    appPi = PiIso _ _ .fun

    lamPi : {A : U} {B : El A → U} → ((x : El A) → El (B x)) → El (PiU A B)
    lamPi = PiIso _ _ .inv

    βPi : {A : U} {B : El A → U} (f : (x : El A) → El (B x)) → appPi (lamPi f) ≡ f
    βPi = PiIso _ _ .sec

    ηPi : {A : U} {B : El A → U} (f : El (PiU A B)) → lamPi (appPi f) ≡ f
    ηPi = PiIso _ _ .ret

  record hasEq : Type (ℓ-max ℓU ℓEl) where
    no-eta-equality

    field
      EqU : (A : U) → (a b : El A) → U
      EqIso : ∀ A a b → Iso (El (EqU A a b)) (a ≡ b)

    eqIntro : ∀ {A} {a} {b} → a ≡ b → El (EqU A a b)
    eqIntro = EqIso _ _ _ .Iso.inv

    eqElim : ∀ {A} {a} {b} → El (EqU A a b) → a ≡ b
    eqElim = EqIso _ _ _ .Iso.fun

  open import Cubical.Data.Nat
  record hasℕ : Type (ℓ-max ℓU ℓEl) where
    no-eta-equality

    field
      NatU : U
      NatIso : Iso (El NatU) ℕ

  open import Cubical.Data.Empty
  record has⊥ : Type (ℓ-max ℓU ℓEl) where
    no-eta-equality

    field
      EmptyU : U
      EmptyIso : Iso (El EmptyU) ⊥

  open import Cubical.Data.Bool
  record hasBool : Type (ℓ-max ℓU ℓEl) where
    no-eta-equality

    field
      BoolU   : U
      BoolIso : Iso (El BoolU) Bool

  -- | Set quotients: a code for the quotient of `A` by a relation `R`,
  -- decoding to the set quotient (up to an iso; `idIso` for V⁰).
  record hasQuotient : Type (ℓ-max ℓU ℓEl) where
    no-eta-equality

    field
      Quot    : (A : U) (R : El A → El A → U) → U
      QuotIso : (A : U) (R : El A → El A → U)
              → Iso (El (Quot A R)) (El A / (λ a b → El (R a b)))

    classQuot : {A : U} {R : El A → El A → U} → El A → El (Quot A R)
    classQuot a = QuotIso _ _ .inv [ a ]
