module ACwF.Id where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_)

  private variable
    Δ Γ : Ctx

  -- | Intensional identity types with based path induction/J
  record Id-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      IdTy : (A : Ty Γ) (a b : Tm Γ A)
           → --------------------------
             Ty Γ

      Id[]Ty : (A : Ty Γ) (a b : Tm Γ A) (σ : Δ ⟶ Γ)
             → -------------------------------------------------------------
               IdTy A a b [ σ ]Ty ≡ IdTy (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)

      reflId : {A : Ty Γ} (a : Tm Γ A)
             → ------------------------
               Tm Γ (IdTy A a a)

      reflId[]Tm : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                 → -----------------------------------------------------
                    PathP (λ i → Tm Δ (Id[]Ty A a a σ i))
                          (reflId a [ σ ]Tm) (reflId (a [ σ ]Tm))

    IdCtx : (A : Ty Γ) (a : Tm Γ A) → Ctx
    IdCtx {Γ} A a = Γ ▹ A ▹ IdTy (A [ p ]Ty) (a [ p ]Tm) q

    -- fields for Fording
    field
      reflSub : {A : Ty Γ} (a : Tm Γ A) → Γ ⟶ IdCtx A a
      -- (a,refl a)

      -- TODO: is this really needed?
      p∘reflSub : {A : Ty Γ} (a : Tm Γ A) → p ∘ reflSub a ≡ ⟨ a ⟩

      IdCtxSub : {A : Ty Δ} (σ : Γ ⟶ Δ) (a : Tm Δ A)
               → IdCtx (A [ σ ]Ty) (a [ σ ]Tm) ⟶ IdCtx A a

      reflSubPath : {A : Ty Γ} {a : Tm Γ A} (C : Ty (IdCtx A a)) (σ : Δ ⟶ Γ)
                  → C [ reflSub a ]Ty [ σ ]Ty ≡ C [ IdCtxSub σ a ]Ty [ reflSub (a [ σ ]Tm) ]Ty


    field
      elimId : {A : Ty Γ} (a : Tm Γ A) (C : Ty (IdCtx A a))
               (d : Tm Γ (C [ reflSub a ]Ty))
             → --------------------------------------------
               Tm (IdCtx A a) C

      elimIdβ : {A : Ty Γ} (a : Tm Γ A) (C : Ty (IdCtx A a))
                (d : Tm Γ (C [ reflSub a ]Ty))
              → --------------------------------------------
                elimId a C d [ reflSub a ]Tm ≡ d

      elimId[]Tm : {A : Ty Δ} (a : Tm Δ A) (C : Ty (IdCtx A a))
                   (d : Tm Δ (C [ reflSub a ]Ty))
                   (σ : Γ ⟶ Δ)
                   {d' : Tm Γ (C [ IdCtxSub σ a ]Ty [ reflSub (a [ σ ]Tm) ]Ty)}
                   (pd : PathP (λ i → Tm Γ (reflSubPath C σ i)) (d [ σ ]Tm) d')
                 → ------------------------------------------------------------------------------
                   elimId a C d [ IdCtxSub σ a ]Tm ≡ elimId (a [ σ ]Tm) (C [ IdCtxSub σ a ]Ty) d'

