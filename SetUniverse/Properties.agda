module SetUniverse.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Categories.Category

open import SetUniverse.Base

module _ {ℓU ℓEl : Level} (SU : SetUniverse ℓU ℓEl) where

  open Category
  open SetUniverse SU

  -- U is a set, so a path of elements may be reindexed onto any other path of
  -- codes with the same endpoints.  `e` and `e'` are inferable (from the
  -- argument and from the goal), but `SU` is not — `El SU` is a stuck
  -- projection — so it is the one explicit argument.
  ElPathP : {c c' : U} {e e' : c ≡ c'} {x : El c} {y : El c'}
    → PathP (λ i → El (e i)) x y
    → PathP (λ i → El (e' i)) x y
  ElPathP {c} {c'} {e} {e'} {x} {y} path = subst (λ ϵ → PathP (λ i → El (ϵ i)) x y) (isSetU _ _ e e') path

  UCat : Category ℓU ℓEl
  UCat .ob = U
  UCat .Hom[_,_] Δ Γ = El Δ → El Γ
  UCat .id x = x
  UCat ._⋆_ f g x = g (f x)
  UCat .⋆IdL _ = refl
  UCat .⋆IdR _ = refl
  UCat .⋆Assoc _ _ _ = refl
  UCat .isSetHom {y = y} = isSet→ (isSetEl y)

-- | Equality of elements of possibly different codes: a path of codes and a
-- path of elements over it.  As U is a set the path of codes is irrelevant,
-- so such equalities compose without keeping track of it.
module ElPath {ℓU ℓEl : Level} (SU : SetUniverse ℓU ℓEl) where

  open SetUniverse SU

  private
    variable
      c c' c'' : U

  infix 4 _≡El_
  infixr 30 _∙El_

  _≡El_ : El c → El c' → Type (ℓ-max ℓU ℓEl)
  _≡El_ {c} {c'} x y = Σ[ e ∈ c ≡ c' ] PathP (λ i → El (e i)) x y

  pathEl : {e : c ≡ c'} {x : El c} {y : El c'} → PathP (λ i → El (e i)) x y → x ≡El y
  pathEl h = _ , h

  symEl : {x : El c} {y : El c'} → x ≡El y → y ≡El x
  symEl (e , h) = sym e , symP h

  _∙El_ : {x : El c} {y : El c'} {z : El c''} → x ≡El y → y ≡El z → x ≡El z
  (e , h) ∙El (e' , h') = e ∙ e' , compPathP' {B = El} h h'

  -- over any path of codes
  ≡El→PathP : {x : El c} {y : El c'} → x ≡El y → (e : c ≡ c') → PathP (λ i → El (e i)) x y
  ≡El→PathP (_ , h) _ = ElPathP SU h

  ≡El→≡ : {x y : El c} → x ≡El y → x ≡ y
  ≡El→≡ h = ≡El→PathP h refl

private variable ℓ ℓ' : Level

module _ {ℓU ℓEl : Level} (SU : SetUniverse ℓU ℓEl) where
  open SetUniverse SU
  _hasCodeFor_ : {ℓ : Level} → Type ℓ → Type (ℓ-max (ℓ-max ℓU ℓEl) ℓ)
  _hasCodeFor_ X = Σ U λ x → El x ≃ X
  infixl 50 _hasCodeFor_

module _
  {ℓU ℓEl : Level} (SU : SetUniverse ℓU ℓEl)
  where
  open SetUniverse SU
  open hasΣ
  open hasUnit
  open hasΠ
  open hasEq

  _hasCodeForΣ : {A : Type ℓ} {B : A → Type ℓ'}
    → hasΣ SU
    → SU hasCodeFor A
    → (∀ x → SU hasCodeFor (B x))
    → SU hasCodeFor (Σ A B)
  _hasCodeForΣ hasΣSU codeForA codeForB .fst = hasΣSU .SigmaU (codeForA .fst) (λ a → codeForB (codeForA .snd .fst a) .fst)
  _hasCodeForΣ hasΣSU codeForA codeForB .snd =
       isoToEquiv (hasΣSU .SigmaIso _ _)
    ∙ₑ Σ-cong-equiv (codeForA .snd) (λ a → codeForB _ .snd)

  _hasCodeForUnit : hasUnit SU → SU hasCodeFor Unit
  _hasCodeForUnit hasUnitSU .fst = hasUnitSU .UnitU
  _hasCodeForUnit hasUnitSU .snd = isContr→≃Unit (isContrElUnit hasUnitSU)

  _hasCodeForΠ : {A : Type ℓ} {B : A → Type ℓ'}
    → hasΠ SU
    → SU hasCodeFor A
    → (∀ x → SU hasCodeFor (B x))
    → SU hasCodeFor ((x : A) → B x)
  _hasCodeForΠ hasΠSU codeForA codeForB .fst = hasΠSU .PiU (codeForA .fst) λ a → codeForB (codeForA .snd .fst a) .fst
  _hasCodeForΠ hasΠSU codeForA codeForB .snd =
       isoToEquiv (hasΠSU .PiIso _ _ )
    ∙ₑ equivΠ (codeForA .snd) (λ a → codeForB _ .snd)

  _hasCodeForEq : {A : Type ℓ} (a b : A)
    → hasEq SU
    → SU hasCodeFor A
    → SU hasCodeFor (a ≡ b)
  _hasCodeForEq a b hasEqSU codeForA .fst = hasEqSU .EqU (codeForA .fst) (invEq (codeForA .snd) a) (invEq (codeForA .snd) b)
  _hasCodeForEq a b hasEqSU codeForA .snd =
       isoToEquiv (hasEqSU .EqIso _ _ _)
    ∙ₑ invEquiv (congEquiv (invEquiv (codeForA .snd)))

  _hasCodeForEl : {a : U} → SU hasCodeFor (El a)
  _hasCodeForEl {a} .fst = a
  _hasCodeForEl {a} .snd = idEquiv _

-- | Dependent functions out of `Sigma`: it suffices to give them on pairs.
module _ {ℓU ℓEl : Level} {SU : SetUniverse ℓU ℓEl} (ΣSU : hasΣ SU) where

  open SetUniverse SU
  open hasΣ ΣSU

  module _ {Γ : U} {B : El Γ → U} (P : El (SigmaU Γ B) → U)
           (f : (γ : El Γ) (b : El (B γ)) → El (P (pairSigma γ b))) where

    -- extend `f` along `ηSigma`
    extΣ : (s : El (SigmaU Γ B)) → El (P s)
    extΣ s = subst (λ x → El (P x)) (ηSigma s) (f (fstSigma s) (sndSigma s))

    -- at any pair, the extension is `f`
    extΣ-pair : (γ : El Γ) (b : El (B γ)) {s : El (SigmaU Γ B)} (π : pairSigma γ b ≡ s)
              → PathP (λ i → El (P (π i))) (f γ b) (extΣ s)
    extΣ-pair γ b = J (λ s π → PathP (λ i → El (P (π i))) (f γ b) (extΣ s)) base
      where
        comps : pairSigma (fstSigma (pairSigma {B = B} γ b)) (sndSigma (pairSigma {B = B} γ b))
              ≡ pairSigma γ b
        comps i = pairSigma (fstPairSigma {B = B} γ b i) (sndPairSigma {B = B} γ b i)

        base : f γ b ≡ extΣ (pairSigma {B = B} γ b)
        base = sym (fromPathP (subst (λ r → PathP (λ i → El (P (r i)))
                                                  (f (fstSigma (pairSigma {B = B} γ b)) (sndSigma (pairSigma {B = B} γ b)))
                                                  (f γ b))
                                     (isSetEl _ _ _ comps (ηSigma (pairSigma {B = B} γ b)))
                                     (λ i → f (fstPairSigma {B = B} γ b i) (sndPairSigma {B = B} γ b i))))

    -- | For a code `X` with `El X ≅ T`: functions out of `Γ ▹ X` may be given on
    -- `(γ , t)` with `t : T`.
  module _ {ℓT : Level} {T : Type ℓT} {Γ X : U} (isoX : Iso (El X) T) (P : El (SigmaU Γ (λ _ → X)) → U)
           (f : (γ : El Γ) (t : T) → El (P (pairSigma γ (Iso.inv isoX t)))) where

    private
      onIso : (γ : El Γ) (x : El X) → El (P (pairSigma γ x))
      onIso γ x = subst (λ m → El (P (pairSigma γ m))) (Iso.ret isoX x) (f γ (Iso.fun isoX x))

      onIso-c : (γ : El Γ) (t : T) → f γ t ≡ onIso γ (Iso.inv isoX t)
      onIso-c γ t =
        sym (fromPathP (subst (λ r → PathP (λ i → El (P (pairSigma γ (r i))))
                                           (f γ (Iso.fun isoX (Iso.inv isoX t))) (f γ t))
                              (isSetEl _ _ _ (cong (Iso.inv isoX) (Iso.sec isoX t)) (Iso.ret isoX (Iso.inv isoX t)))
                              (λ i → f γ (Iso.sec isoX t i))))

    extIso : (s : El (SigmaU Γ (λ _ → X))) → El (P s)
    extIso = extΣ P onIso

    -- at any `(γ , inv t)`, the extension is `f γ t`
    extIso-c : (γ : El Γ) (t : T) {s : El (SigmaU Γ (λ _ → X))} (π : pairSigma γ (Iso.inv isoX t) ≡ s)
             → PathP (λ i → El (P (π i))) (f γ t) (extIso s)
    extIso-c γ t π = onIso-c γ t ◁ extΣ-pair P onIso γ (Iso.inv isoX t) π
