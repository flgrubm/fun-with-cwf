module CCwF.CCwFFromACwF where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport

open import Cubical.Data.Sigma

open import CategoryTheory.Category
open import CategoryTheory.Limits.Terminal

open import CategoryTheory.Presheaf
open import CategoryTheory.Functor
import CategoryTheory.Instances.Elements as Els
open Els.Contravariant

open import ACwF.Base
open import CCwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} (C : Category ℓOb ℓHom) (X : Algebraic.CwF C ℓTy ℓTm) where

  open CategoryStr (Category.str C)
  open isCategory (Category.isCat C)

  open Algebraic.CwF X
  open Functor
  open FunctorStr
  open isFunctor
  open Iso

  -- | The universal property of context extension, packaged as an explicit
  -- `Iso`.  It is phrased entirely in `X`'s own vocabulary — nothing here
  -- mentions `ACwF→CCwF` — so the copattern block below may use it without
  -- upsetting the termination checker.  `Categorical.CwF` is deliberately
  -- opened only *after* it: otherwise `_▹_`, `p` and `q` would be ambiguous
  -- between the two presentations.
  private
    ctxExtIsoA : {Γ Δ : ob} (A : Ty Γ)
               → Iso Hom[ Δ , Γ ▹ A ] (Σ[ σ ∈ Hom[ Δ , Γ ] ] Tm Δ (A [ σ ]Ty))
    ctxExtIsoA A .fun σ .fst = p ∘ σ
    ctxExtIsoA {Δ = Δ} A .fun σ .snd = subst⁻ (Tm Δ) ([][]Ty A σ p) (q [ σ ]Tm)
    ctxExtIsoA A .inv (σ , t) = (σ ⁺) ∘ ⟨ t ⟩
    ctxExtIsoA {Γ} {Δ} A .sec (σ , t) = ΣPathP (secFst , secSnd)
      where
      τ : Hom[ Δ , Γ ▹ A ]
      τ = (σ ⁺) ∘ ⟨ t ⟩

      u : Tm Δ (A [ p ∘ τ ]Ty)
      u = subst⁻ (Tm Δ) ([][]Ty A τ p) (q [ τ ]Tm)

      secFst : p ∘ τ ≡ σ
      secFst = p ∘ ((σ ⁺) ∘ ⟨ t ⟩) ≡⟨ ⋆Assoc _ _ _ ⟩
               (p ∘ (σ ⁺)) ∘ ⟨ t ⟩ ≡⟨ cong (_∘ ⟨ t ⟩) (p∘⁺ σ) ⟩
               (σ ∘ p) ∘ ⟨ t ⟩     ≡⟨ sym (⋆Assoc _ _ _) ⟩
               σ ∘ (p ∘ ⟨ t ⟩)     ≡⟨ cong (σ ∘_) (p∘⟨⟩≡id t) ⟩
               σ ∘ id              ≡⟨ ⋆IdL σ ⟩
               σ ∎

      Q : q [ τ ]Tm ≡Tm t
      Q = [][]Tm q ⟨ t ⟩ (σ ⁺) ∙Tm cong[]Tm (q[⁺]Tm σ) refl ∙Tm q[⟨⟩]Tm t

      secSnd : PathP (λ i → Tm Δ (A [ secFst i ]Ty)) u t
      secSnd = ≡Tm→PathP (subst≡Tm (sym ([][]Ty A τ p)) (q [ τ ]Tm) ∙Tm Q) _
    ctxExtIsoA {Γ} {Δ} A .ret τ =
      ((p ∘ τ) ⁺) ∘ ⟨ w ⟩
        ≡⟨ firstStep ⟩
      (p ⁺ ∘ τ ⁺) ∘ ⟨ q [ τ ]Tm ⟩
        ≡⟨ sym (⋆Assoc _ _ _) ⟩
      p ⁺ ∘ (τ ⁺ ∘ ⟨ q [ τ ]Tm ⟩)
        ≡⟨ cong (p ⁺ ∘_) (sym (⟨⟩∘ q τ)) ⟩
      p ⁺ ∘ (⟨ q ⟩ ∘ τ)
        ≡⟨ ⋆Assoc _ _ _ ⟩
      (p ⁺ ∘ ⟨ q ⟩) ∘ τ
        ≡⟨ cong (_∘ τ) p⁺∘⟨q⟩≡id ⟩
      id ∘ τ
        ≡⟨ ⋆IdR τ ⟩
      τ ∎
      where
      w : Tm Δ (A [ p ∘ τ ]Ty)
      w = subst⁻ (Tm Δ) ([][]Ty A τ p) (q [ τ ]Tm)

      wPath : PathP (λ i → Tm Δ ([][]Ty A τ p i)) w (q [ τ ]Tm)
      wPath = symP (subst-filler (Tm Δ) (sym ([][]Ty A τ p)) (q [ τ ]Tm))

      firstStep : ((p ∘ τ) ⁺) ∘ ⟨ w ⟩ ≡ (p ⁺ ∘ τ ⁺) ∘ ⟨ q [ τ ]Tm ⟩
      firstStep i = (∘⁺ {A = A} τ p i) ∘ ⟨ wPath i ⟩

    -- | `ctxExtIsoA .fun` is the record's `⟨p,q⟩` up to the `transport refl`
    -- that the CCwF term substitution (`Tm ⟪ τ , refl ⟫`) inserts.
    funPath : {Γ Δ : ob} (A : Ty Γ) (τ : Hom[ Δ , Γ ▹ A ])
            → ctxExtIsoA {Δ = Δ} A .fun τ
            ≡ ( p ∘ τ
              , subst (Tm Δ) (sym ([][]Ty A τ p))
                      (subst (Tm Δ) refl (q [ τ ]Tm)) )
    funPath {Δ = Δ} A τ =
      ΣPathP (refl , cong (subst⁻ (Tm Δ) ([][]Ty A τ p))
                          (sym (substRefl {B = Tm Δ} (q [ τ ]Tm))))

  open Categorical.CwF hiding (_[_]Ty ; _[_]Tm)

  ACwF→CCwF : Categorical.CwF C ℓTy ℓTm
  ACwF→CCwF .emptyContext = ⟨⟩
  ACwF→CCwF .Ty .fun .F-ob Γ .fst = X .Ty Γ
  ACwF→CCwF .Ty .fun .F-ob Γ .snd = isSetTy Γ
  ACwF→CCwF .Ty .fun .F-hom σ A = A [ σ ]Ty
  ACwF→CCwF .Ty .isFun .F-id = funExt [id]Ty
  ACwF→CCwF .Ty .isFun .F-seq f g = funExt (λ A → [][]Ty A g f)
  ACwF→CCwF .Tm .fun .F-ob (Γ , A) .fst = X .Tm Γ A
  ACwF→CCwF .Tm .fun .F-ob (Γ , A) .snd = isSetTm Γ A
  ACwF→CCwF .Tm .fun .F-hom {Γ , A} {Δ , B} (σ , prf) t = subst (X .Tm Δ) prf (t [ σ ]Tm)
  ACwF→CCwF .Tm .isFun .F-id = funExt (λ t → ≡Tm→≡ (subst≡Tm _ (t [ id ]Tm) ∙Tm [id]Tm t))
  ACwF→CCwF .Tm .isFun .F-seq {Γ , A} {Δ , B} {Θ , E} (f , pf) (g , pg) = funExt λ t →
    -- both sides are `t [ f ]Tm [ g ]Tm`, up to transports
    ≡Tm→≡ ( subst≡Tm _ (t [ f ∘ g ]Tm)
          ∙Tm [][]Tm t g f
          ∙Tm symTm (subst≡Tm pg _ ∙Tm cong[]Tm (subst≡Tm pf (t [ f ]Tm)) refl))
  ACwF→CCwF ._▹_ = X ._▹_
  ACwF→CCwF .p = X .p
  ACwF→CCwF .q = X .q
  ACwF→CCwF .ctxExtRepr A =
    subst isEquiv (funExt (funPath A)) (isoToIsEquiv (ctxExtIsoA A))
