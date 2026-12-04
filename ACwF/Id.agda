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
             → -----------------------
               Tm Γ (IdTy A a a)

      reflId[]Tm : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                 → -----------------------------------------------------------------------------
                   PathP (λ i → Tm Δ (Id[]Ty A a a σ i)) (reflId a [ σ ]Tm) (reflId (a [ σ ]Tm))

      -- variant of refl in the form ⟪_,_⟫ needs (Fording)
      reflId' : {A : Ty Γ} (a : Tm Γ A)
              → -------------------------------------------------
                Tm Γ (IdTy (A [ p ]Ty) (a [ p ]Tm) q [ ⟨ a ⟩ ]Ty)

      reflId≡reflId' : {A : Ty Γ} (a : Tm Γ A)
                       (p : IdTy A a a ≡ IdTy (A [ p ]Ty) (a [ p ]Tm) q [ ⟨ a ⟩ ]Ty)
                     → -------------------------------------------------------------
                       PathP (λ i → Tm Γ (p i)) (reflId a) (reflId' a)

    -- The context with a free endpoint and a path to it from a used
    -- in the type of the motive in elim
    IdCtx : (A : Ty Γ) (a : Tm Γ A) → Ctx
    IdCtx {Γ} A a = Γ ▹ A ▹ IdTy (A [ p ]Ty) (a [ p ]Tm) q

    reflSub : {A : Ty Γ} (a : Tm Γ A) → Γ ⟶ IdCtx A a
    reflSub a = ⟪ ⟨ a ⟩ , reflId' a ⟫

    field
      -- the last type of IdCtx under σ ⁺ (Fording)
      IdCtx[⁺]Ty : (A : Ty Γ) (a : Tm Γ A) (σ : Δ ⟶ Γ)
                 → ----------------------------------------------------------------------------------
                   IdTy (A [ p ]Ty) (a [ p ]Tm) q [ σ ⁺ ]Ty ≡ IdTy (A [ σ ]Ty [ p ]Ty) (a [ σ ]Tm [ p ]Tm) q

      elimId : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx A a))
               (d : Tm Γ (P [ reflSub a ]Ty))
             → --------------------------------------------
               Tm (IdCtx A a) P

      elimIdβ : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx A a))
                (d : Tm Γ (P [ reflSub a ]Ty))
              → --------------------------------------------
                elimId a P d [ reflSub a ]Tm ≡ d

      elimId[]Tm : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx A a))
                   (d : Tm Γ (P [ reflSub a ]Ty))
                   (σ : Δ ⟶ Γ)
                   -- the motive
                   {P' : Ty (IdCtx (A [ σ ]Ty) (a [ σ ]Tm))}
                   (pP : PathP (λ i → Ty (Δ ▹ A [ σ ]Ty ▹ IdCtx[⁺]Ty A a σ i)) (P [ (σ ⁺) ⁺ ]Ty) P')
                   -- the method
                   {d' : Tm Δ (P' [ reflSub (a [ σ ]Tm) ]Ty)}
                   (ed : P [ reflSub a ]Ty [ σ ]Ty ≡ P' [ reflSub (a [ σ ]Tm) ]Ty)
                   (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
                 → ------------------------------------------------------------------------------------------------
                   PathP (λ i → Tm (Δ ▹ A [ σ ]Ty ▹ IdCtx[⁺]Ty A a σ i) (pP i))
                         (elimId a P d [ (σ ⁺) ⁺ ]Tm)
                         (elimId (a [ σ ]Tm) P' d')
