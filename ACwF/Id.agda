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
           → -------------------------
             Ty Γ

      Id[]Ty : (A : Ty Γ) (a b : Tm Γ A) (σ : Δ ⟶ Γ)
             → -------------------------------------------------------------
               IdTy A a b [ σ ]Ty ≡ IdTy (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)

      reflId : {A : Ty Γ} (a : Tm Γ A)
             → -----------------------
               Tm Γ (IdTy A a a)

      reflId[]Tm : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                 → ---------------------------------------
                   reflId a [ σ ]Tm ≡Tm reflId (a [ σ ]Tm)

      -- variant of refl in the form ⟪_,_⟫ needs (Forded)
      reflId' : {A : Ty Γ} (a : Tm Γ A)
              → -------------------------------------------------
                Tm Γ (IdTy (A [ p ]Ty) (a [ p ]Tm) q [ ⟨ a ⟩ ]Ty)

      reflId≡reflId' : {A : Ty Γ} (a : Tm Γ A)
                     → -----------------------
                       reflId a ≡Tm reflId' a

    -- The context with a free endpoint and a path to it from a used
    -- in the type of the motive in elim
    IdCtx : (A : Ty Γ) (a : Tm Γ A)
          → -----------------------
            Ctx
    IdCtx {Γ} A a = Γ ▹ A ▹ IdTy (A [ p ]Ty) (a [ p ]Tm) q

    reflSub : {A : Ty Γ} (a : Tm Γ A)
            → -----------------------
              Γ ⟶ IdCtx A a
    reflSub a = ⟪ ⟨ a ⟩ , reflId' a ⟫

    -- The variable for the path, retyped for weakening into IdCtx (Forded)
    field
      qId : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
          → ---------------------------------------------------------------------------------
            Tm (IdCtx (A [ σ ]Ty) (a [ σ ]Tm)) (IdTy (A [ p ]Ty) (a [ p ]Tm) q [ σ ⁺ ∘ p ]Ty)

      qId≡q : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
            → -----------------------------------
              qId a σ ≡Tm q

    -- Weakening into IdCtx
    _⁺Id : {A : Ty Γ} {a : Tm Γ A} (σ : Δ ⟶ Γ)
         → -----------------------------------------
           IdCtx (A [ σ ]Ty) (a [ σ ]Tm) ⟶ IdCtx A a
    _⁺Id {a = a} σ = ⟪ σ ⁺ ∘ p , qId a σ ⟫

    field
      Id-elim : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx A a))
                (d : Tm Γ (P [ reflSub a ]Ty))
              → ---------------------------------------------
                Tm (IdCtx A a) P

      Id-elimβ : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx A a))
                 (d : Tm Γ (P [ reflSub a ]Ty))
               → ---------------------------------------------
                 Id-elim a P d [ reflSub a ]Tm ≡ d

      Id-elim[]Tm : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx A a))
                    (d : Tm Γ (P [ reflSub a ]Ty))
                    (σ : Δ ⟶ Γ)
                    {d' : Tm Δ (P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm) ]Ty)}
                    (dd' : d [ σ ]Tm ≡Tm d')
                  → ------------------------------------------------------------------
                    Id-elim a P d [ σ ⁺Id ]Tm ≡ Id-elim (a [ σ ]Tm) (P [ σ ⁺Id ]Ty) d'
