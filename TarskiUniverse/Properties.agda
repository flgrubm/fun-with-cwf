module TarskiUniverse.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import CategoryTheory.Category

open import TarskiUniverse.Base

module _ {ℓU ℓEl : Level} {U : Type ℓU} (TU : BareTarskiUniverse ℓEl U) where

  open Category
  open CategoryStr
  open isCategory
  open BareTarskiUniverse TU

  -- U is a set, so a path of elements may be reindexed onto any other path of
  -- codes with the same endpoints.  `e` and `e'` are inferable (from the
  -- argument and from the goal), but `TU` is not — `El TU` is a stuck
  -- projection — so it is the one explicit argument.
  ElPathP : {c c' : U} {e e' : c ≡ c'} {x : El c} {y : El c'}
    → PathP (λ i → El (e i)) x y
    → PathP (λ i → El (e' i)) x y
  ElPathP {c} {c'} {e} {e'} {x} {y} path = subst (λ ϵ → PathP (λ i → El (ϵ i)) x y) (isSetU _ _ e e') path

  UCat : Category ℓU ℓEl
  UCat .str .ob = U
  UCat .str .Hom[_,_] Δ Γ = El Δ → El Γ
  UCat .str .id x = x
  UCat .str ._⋆_ f g x = g (f x)
  UCat .isCat .⋆IdL _ = refl
  UCat .isCat .⋆IdR _ = refl
  UCat .isCat .⋆Assoc _ _ _ = refl
  UCat .isCat .isSetHom {y = y} = isSet→ (isSetEl y)

private variable ℓ ℓ' : Level

module _ {ℓU ℓEl : Level} {U : Type ℓU} (Univ : BareTarskiUniverse ℓEl U) where
  open BareTarskiUniverse Univ
  _hasCodeFor_ : {ℓ : Level} → Type ℓ → Type (ℓ-max (ℓ-max ℓU ℓEl) ℓ)
  _hasCodeFor_ X = Σ U λ x → El x ≃ X
  infixl 50 _hasCodeFor_

module _
  {ℓU ℓEl : Level} {U : Type ℓU} (TU : BareTarskiUniverse ℓEl U)
  where
  open BareTarskiUniverse TU
  open hasSigma
  open hasUnit renaming (Unit to TUnit)
  open hasPi
  open hasEq

  _hasCodeForΣ : {A : Type ℓ} {B : A → Type ℓ'}
    → hasSigma TU
    → TU hasCodeFor A
    → (∀ x → TU hasCodeFor (B x))
    → TU hasCodeFor (Σ A B)
  _hasCodeForΣ hasSigmaTU codeForA codeForB .fst = hasSigmaTU .Sigma (codeForA .fst) (λ a → codeForB (codeForA .snd .fst a) .fst)
  _hasCodeForΣ hasSigmaTU codeForA codeForB .snd =
       isoToEquiv (hasSigmaTU .SigmaIso _ _)
    ∙ₑ Σ-cong-equiv (codeForA .snd) (λ a → codeForB _ .snd)

  _hasCodeForUnit : hasUnit TU → TU hasCodeFor Unit
  _hasCodeForUnit hasUnitTU .fst = hasUnitTU .TUnit
  _hasCodeForUnit hasUnitTU .snd = isContr→≃Unit (hasUnitTU .isContrElUnit)

  _hasCodeForΠ : {A : Type ℓ} {B : A → Type ℓ'}
    → hasPi TU
    → TU hasCodeFor A
    → (∀ x → TU hasCodeFor (B x))
    → TU hasCodeFor ((x : A) → B x)
  _hasCodeForΠ hasPiTU codeForA codeForB .fst = hasPiTU .Pi (codeForA .fst) λ a → codeForB (codeForA .snd .fst a) .fst
  _hasCodeForΠ hasPiTU codeForA codeForB .snd =
       isoToEquiv (hasPiTU .PiIso _ _ )
    ∙ₑ equivΠ (codeForA .snd) (λ a → codeForB _ .snd)

  _hasCodeForEq : {A : Type ℓ} (a b : A)
    → hasEq TU
    → TU hasCodeFor A
    → TU hasCodeFor (a ≡ b)
  _hasCodeForEq a b hasEqTU codeForA .fst = hasEqTU .Eq (codeForA .fst) (invEq (codeForA .snd) a) (invEq (codeForA .snd) b)
  _hasCodeForEq a b hasEqTU codeForA .snd =
       isoToEquiv (hasEqTU .EqIso _ _ _)
    ∙ₑ invEquiv (congEquiv (invEquiv (codeForA .snd)))

  _hasCodeForEl : {a : U} → TU hasCodeFor (El a)
  _hasCodeForEl {a} .fst = a
  _hasCodeForEl {a} .snd = idEquiv _

-- | Dependent functions out of `Sigma`: it suffices to give them on pairs.
module _ {ℓU ℓEl : Level} {U : Type ℓU} {TU : BareTarskiUniverse ℓEl U} (SigmaTU : hasSigma TU) where

  open BareTarskiUniverse TU
  open hasSigma SigmaTU

  module _ {Γ : U} {B : El Γ → U} (P : El (Sigma Γ B) → U)
           (f : (γ : El Γ) (b : El (B γ)) → El (P (pairSigma γ b))) where

    -- extend `f` along `ηSigma`
    extΣ : (s : El (Sigma Γ B)) → El (P s)
    extΣ s = subst (λ x → El (P x)) (ηSigma s) (f (fstSigma s) (sndSigma s))

    -- at any pair, the extension is `f`
    extΣ-pair : (γ : El Γ) (b : El (B γ)) {s : El (Sigma Γ B)} (π : pairSigma γ b ≡ s)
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
  module _ {ℓT : Level} {T : Type ℓT} {Γ X : U} (isoX : Iso (El X) T) (P : El (Sigma Γ (λ _ → X)) → U)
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

    extIso : (s : El (Sigma Γ (λ _ → X))) → El (P s)
    extIso = extΣ P onIso

    -- at any `(γ , inv t)`, the extension is `f γ t`
    extIso-c : (γ : El Γ) (t : T) {s : El (Sigma Γ (λ _ → X))} (π : pairSigma γ (Iso.inv isoX t) ≡ s)
             → PathP (λ i → El (P (π i))) (f γ t) (extIso s)
    extIso-c γ t π = onIso-c γ t ◁ extΣ-pair P onIso γ (Iso.inv isoX t) π
