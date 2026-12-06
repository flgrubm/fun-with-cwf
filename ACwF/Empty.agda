module ACwF.Empty where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import CategoryTheory.Category
open import ACwF.Base
open import ACwF.Eq

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open CategoryStr (Category.str C) using (_∘_)

  private variable
    Δ Γ : Ctx

  record ⊥-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      ⊥Ty : Ty Γ

      ⊥[]Ty : (σ : Δ ⟶ Γ)
            → -----------------
              ⊥Ty [ σ ]Ty ≡ ⊥Ty

    -- The variable, retyped for weakening into Δ ▹ ⊥Ty (Forded)
    field
      q⊥ : (σ : Δ ⟶ Γ)
         → ----------------------------------
           Tm (Δ ▹ ⊥Ty) (⊥Ty [ σ ∘ p ]Ty)

      q⊥≡q : (σ : Δ ⟶ Γ)
           → -------------
             q⊥ σ ≡Tm q

    -- Weakening into Δ ▹ ⊥Ty
    _⁺⊥ : (σ : Δ ⟶ Γ)
        → ---------------------
          Δ ▹ ⊥Ty ⟶ Γ ▹ ⊥Ty
    σ ⁺⊥ = ⟪ σ ∘ p , q⊥ σ ⟫

    field
      ⊥-elim : (A : Ty (Γ ▹ ⊥Ty))
             → ------------------
               Tm (Γ ▹ ⊥Ty) A

      ⊥-elim[]Tm : (A : Ty (Γ ▹ ⊥Ty)) (σ : Δ ⟶ Γ)
                 → -------------------------------------------
                   ⊥-elim A [ σ ⁺⊥ ]Tm ≡ ⊥-elim (A [ σ ⁺⊥ ]Ty)

  record ⊥-Strong (⊥ : ⊥-Structure) : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    open ⊥-Structure ⊥

    field
      ⊥-elimη : (A : Ty (Γ ▹ ⊥Ty)) (x : Tm (Γ ▹ ⊥Ty) A)
              → ----------------------------------------
                x ≡ ⊥-elim A

  ⊥-Eq+Weak→Strong : Eq-Structure cwf → (⊥ : ⊥-Structure) → ⊥-Strong ⊥
  ⊥-Eq+Weak→Strong E ⊥ .⊥-Strong.⊥-elimη A x =
    eqElim (⊥-elim (EqTy A x (⊥-elim A)))
    where
      open Eq-Structure E
      open ⊥-Structure ⊥
