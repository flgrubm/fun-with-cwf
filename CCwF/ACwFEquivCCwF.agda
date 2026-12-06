{-# OPTIONS --lossy-unification #-}
module CCwF.ACwFEquivCCwF where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.Presheaf
open import CategoryTheory.Instances.Elements as Els
open import CategoryTheory.Instances.Sets
open Els.Contravariant

open import ACwF.Base
open import CCwF.ACwFFromCCwF
open import CCwF.Base
open import CCwF.CCwFFromACwF

module _ {ℓOb ℓHom : Level} {ℓTy ℓTm : Level} {Ctx : Category ℓOb ℓHom} where

  -- | The round trip `CCwF→ACwF ∘ ACwF→CCwF` now returns the empty context,
  --   types, terms, context extension, projection and generic variable *on the
  --   nose* — `CCwF→ACwF` reads `p` and `q` straight off the CCwF record's
  --   fields rather than recovering them from `ctxExtIso .fun id`.
  --
  --   Only four things move, and only the last three are non-trivial:
  --     * term substitution acquires a `transport refl`, from `_[_]Tm` being
  --       `Tm ⟪ σ , refl ⟫` (discharged by `subst≡Tm` at the use site);
  --     * `RT.⟨ a ⟩` is `invEq (⟨p,q⟩equiv A) (id , a [ id ]Tm)`;
  --     * `RT._⁺ σ` is `invEq (⟨p,q⟩equiv A) (σ ∘ p , coe (q))`;
  --     * `RT.⟪ σ , a ⟫` is `invEq (⟨p,q⟩equiv A) (σ , a)`.
  --
  --   All three remaining lemmas are therefore the same problem: characterise that
  --   inverse.  `invEq e y ≡ x` follows from `y ≡ equivFun e x` by
  --   `cong (invEq e) ∙ retEq e x`, and `equivFun` is `⟨p,q⟩`, whose two
  --   components are computed by `p∘⟨⟩≡id`/`q[⟨⟩]Tm`, `p∘⁺`/`q[⁺]Tm` and
  --   `p⟪⟫`/`q⟪⟫`.
  private
    module RoundTrip (Cw : Algebraic.CwF Ctx ℓTy ℓTm) where

      open CategoryStr (Category.str Ctx)
      open isCategory (Category.isCat Ctx)
      open Algebraic.CwF Cw

      module X = Categorical.CwF (ACwF→CCwF Ctx Cw)
      module RT = Algebraic.CwF (CCwF→ACwF Ctx (ACwF→CCwF Ctx Cw))

      -- `ACwF→CCwF Cw`'s context-extension equivalence, spelled in `Cw`'s own
      -- vocabulary: `X.Ty[ Γ ]` *is* `Ty Γ` and `X.Tm[ Δ , T ]` *is* `Tm Δ T`.
      Xeq : {Γ Δ : ob} (A : Ty Γ)
          → Ctx [ Δ , Γ ▹ A ] ≃ (Σ[ σ ∈ Ctx [ Δ , Γ ] ] Tm Δ (A [ σ ]Ty))
      Xeq A = X.⟨p,q⟩ A , X.ctxExtRepr A

      invChar : {Γ Δ : ob} (A : Ty Γ)
                (y : Σ[ σ ∈ Ctx [ Δ , Γ ] ] Tm Δ (A [ σ ]Ty))
                (τ : Ctx [ Δ , Γ ▹ A ])
              → y ≡ X.⟨p,q⟩ A τ → invEq (Xeq A) y ≡ τ
      invChar A y τ h = cong (invEq (Xeq A)) h ∙ retEq (Xeq A) τ

      -- the term component of `X.⟨p,q⟩ A τ` is `q [ τ ]Tm`, up to the two
      -- transports `X.⟨p,q⟩` applies
      pq-snd : {Γ Δ : ob} (A : Ty Γ) (τ : Ctx [ Δ , Γ ▹ A ])
             → X.⟨p,q⟩ A τ .snd ≡Tm q [ τ ]Tm
      pq-snd {Δ = Δ} A τ =
        subst≡Tm (sym ([][]Ty A τ p)) (subst (Tm Δ) refl (q [ τ ]Tm))
        ∙Tm subst≡Tm refl (q [ τ ]Tm)

      -- | `RT.⟨ a ⟩` classifies `(id , a [ id ]Tm)`, and `⟨ a ⟩` classifies the
      --   same pair: `p ∘ ⟨ a ⟩ ≡ id` and `q [ ⟨ a ⟩ ]Tm ≡ a`.  The term half
      --   travels `a [ id ]Tm → a → q [ ⟨ a ⟩ ]Tm → …` and then back through
      --   the two coercions `X.⟨p,q⟩` applies.
      extPath : {Γ : ob} {A : Ty Γ} (a : Tm Γ A) → RT.⟨ a ⟩ ≡ ⟨ a ⟩
      extPath {Γ} {A} a =
        invChar A (id , X._[_]Tm a id) ⟨ a ⟩ (ΣPathP (sym (p∘⟨⟩≡id a) , sndP))
        where
          sndP : PathP (λ i → Tm Γ (A [ sym (p∘⟨⟩≡id a) i ]Ty))
                       (X._[_]Tm a id) (X.⟨p,q⟩ A ⟨ a ⟩ .snd)
          sndP = ≡Tm→PathP
            ( subst≡Tm refl (a [ id ]Tm)
            ∙Tm [id]Tm a
            ∙Tm symTm (q[⟨⟩]Tm a)
            ∙Tm symTm (pq-snd A ⟨ a ⟩)) _

      -- | Same shape one level up: `σ ⁺` classifies `(σ ∘ p , q)` too, by
      --   `p∘⁺` and `q[⁺]Tm`.
      wkPath : {Γ Δ : ob} {A : Ty Γ} (σ : Ctx [ Δ , Γ ]) → RT._⁺ {A = A} σ ≡ σ ⁺
      wkPath {Γ} {Δ} {A} σ =
        invChar A (σ ∘ p , t) (σ ⁺) (ΣPathP (sym (p∘⁺ σ) , sndP))
        where
          D : ob
          D = Δ ▹ A [ σ ]Ty

          -- `q` re-typed as a term of `A [ σ ∘ p ]Ty`
          t : Tm D (A [ σ ∘ p ]Ty)
          t = subst (Tm D) (sym ([][]Ty A p σ)) q

          sndP : PathP (λ i → Tm D (A [ sym (p∘⁺ σ) i ]Ty))
                       t (X.⟨p,q⟩ A (σ ⁺) .snd)
          sndP = ≡Tm→PathP
            ( subst≡Tm (sym ([][]Ty A p σ)) q
            ∙Tm symTm (q[⁺]Tm σ)
            ∙Tm symTm (pq-snd A (σ ⁺))) _

      -- | Pairing: `RT.⟪ σ , a ⟫` classifies `(σ , a)`, and so does
      --   `⟪ σ , a ⟫`, by `p⟪⟫` and `q⟪⟫`.
      pairPath : {Γ Δ : ob} {A : Ty Γ} (σ : Ctx [ Δ , Γ ]) (a : Tm Δ (A [ σ ]Ty))
               → RT.⟪_,_⟫ {A = A} σ a ≡ ⟪ σ , a ⟫
      pairPath {Γ} {Δ} {A} σ a =
        invChar A (σ , a) ⟪ σ , a ⟫ (ΣPathP (sym (p⟪⟫ σ a) , sndP))
        where
          sndP : PathP (λ i → Tm Δ (A [ sym (p⟪⟫ σ a) i ]Ty))
                       a (X.⟨p,q⟩ A ⟪ σ , a ⟫ .snd)
          sndP = ≡Tm→PathP (symTm (q⟪⟫ σ a) ∙Tm symTm (pq-snd A (⟪_,_⟫ σ a))) _

  ACwF-Iso-CCwF : Iso (Algebraic.CwF Ctx ℓTy ℓTm) (Categorical.CwF Ctx ℓTy ℓTm)
  ACwF-Iso-CCwF .Iso.fun = ACwF→CCwF Ctx
  ACwF-Iso-CCwF .Iso.inv = CCwF→ACwF Ctx
  ACwF-Iso-CCwF .Iso.sec Cw =
    Categorical.makeCCwFPath Ctx RT Cw
    refl  -- emptyContext≡
    Ty≡
    Tm≡
    refl  -- ▹≡
    refl  -- p≡
    refl  -- q≡
    where
      open Category
      open CategoryStr
      open isCategory
      open Functor
      open FunctorStr
      open isFunctor
      RT : Categorical.CwF Ctx ℓTy ℓTm
      RT = ACwF→CCwF Ctx (CCwF→ACwF Ctx Cw)
      Ty≡ = (Functor≡ (λ c → refl) (λ f → refl))
      Tm≡ : PathP (λ i → Presheaf (∫ (Ty≡ i)) ℓTm)
                  (RT .Categorical.CwF.Tm) (Cw .Categorical.CwF.Tm)
      -- `RT.Tm ⟪ σ , prf ⟫ t` is `subst _ prf (Cw.Tm ⟪ σ , refl ⟫ t)`: the two
      -- ∫-morphisms differ only in their *source*, by `prf`.
      TmHom : {x y : (∫ (Ty≡ i0)) .str .ob} (f : ((∫ (Ty≡ i0)) ^op) [ x , y ])
            → RT .Categorical.CwF.Tm .fun .F-hom f ≡ Cw .Categorical.CwF.Tm .fun .F-hom f
      TmHom {Γ , A} {Δ , B} (σ , prf) = funExt λ t →
        fromPathP (congP (λ i g → Cw .Categorical.CwF.Tm .fun .F-hom g t)
          (ElementHomPathP (Cw .Categorical.CwF.Ty) (σ , refl) (σ , prf)
                           (λ i → Δ , prf i) refl refl))

      -- the proof looks like that of Functor≡, but its a PathP
      Tm≡ i .fun .F-ob x = Cw .Categorical.CwF.Tm .fun .F-ob x
      Tm≡ i .fun .F-hom f = TmHom f i
      Tm≡ i .isFun .F-id {x} =
        isProp→PathP
          (λ j → (SET ℓTm) .isCat .isSetHom
                   (Tm≡ j .fun .F-hom (((∫ (Ty≡ j)) ^op) .str .id {x}))
                   ((SET ℓTm) .str .id))
          (RT .Categorical.CwF.Tm .isFun .F-id) (Cw .Categorical.CwF.Tm .isFun .F-id) i
      Tm≡ i .isFun .F-seq f g =
        isProp→PathP
          (λ j → (SET ℓTm) .isCat .isSetHom
                   (Tm≡ j .fun .F-hom (((∫ (Ty≡ j)) ^op) .str ._⋆_ f g))
                   (λ t → Tm≡ j .fun .F-hom g (Tm≡ j .fun .F-hom f t)))
          (RT .Categorical.CwF.Tm .isFun .F-seq f g)
          (Cw .Categorical.CwF.Tm .isFun .F-seq f g) i
  ACwF-Iso-CCwF .Iso.ret Cw =
    Algebraic.makeACwFPath Ctx (CCwF→ACwF Ctx (ACwF→CCwF Ctx Cw)) Cw
    refl  -- ⟨⟩≡
    refl  -- Ty≡
    refl  -- []Ty≡
    refl  -- Tm≡
    -- []Tm≡: the only transport the round trip introduces
    (λ i x σ → substRefl {B = λ z → z} (Cw .Algebraic.CwF._[_]Tm x σ) i)
    refl  -- ▹≡
    refl  -- p≡
    refl  -- q≡
    (λ i {Γ} {Δ} {A} σ → RoundTrip.wkPath Cw {Γ} {Δ} {A} σ i)  -- ⁺≡
    (λ i {Γ} {A} a → RoundTrip.extPath Cw {Γ} {A} a i)         -- ⟨⟩'≡
    (λ i {Γ} {Δ} {A} σ a → RoundTrip.pairPath Cw {Γ} {Δ} {A} σ a i)  -- ⟪⟫≡

  ACwF≃CCwF : Algebraic.CwF Ctx ℓTy ℓTm ≃ Categorical.CwF Ctx ℓTy ℓTm
  ACwF≃CCwF = isoToEquiv ACwF-Iso-CCwF
