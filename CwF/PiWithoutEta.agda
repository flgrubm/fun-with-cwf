-- Π-types without η
--
-- Function types with abstraction, application and the β-rule, but where a
-- function need not be the abstraction of its application.  Π-types with η
-- (CwF.Pi) are an instance.
module CwF.PiWithoutEta where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Pi

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf

  private variable
    Δ Γ : Ctx

  record ΠWithoutEta-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      ΠTy : (A : Ty Γ) (B : Ty (Γ ▹ A))
          → -----------------------------
            Ty Γ

      Π[]Ty : (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Δ ⟶ Γ)
            → -------------------------------------------------
              ΠTy A B [ σ ]Ty ≡ ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)

      lam : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B)
          → -----------------------------------------------
            Tm Γ (ΠTy A B)

      app : {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (ΠTy A B))
          → -------------------------------------------------
            Tm (Γ ▹ A) B

      Πβ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B)
         → -----------------------------------------------
           app (lam f) ≡ f

      lam[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (σ : Δ ⟶ Γ)
              → -----------------------------------------------------------
                lam f [ σ ]Tm ≡Tm lam (f [ σ ⁺ ]Tm)

      -- without η, naturality of app does not follow from that of lam
      app[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (ΠTy A B)) (σ : Δ ⟶ Γ)
                {F' : Tm Δ (ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))}
              → F [ σ ]Tm ≡Tm F'
              → ------------------------
                app F [ σ ⁺ ]Tm ≡ app F'

  -- Π-types with η are in particular Π-types without η
  Π→ΠWithoutEta : Π-Structure cwf → ΠWithoutEta-Structure
  Π→ΠWithoutEta S .ΠWithoutEta-Structure.ΠTy     = S .Π-Structure.ΠTy
  Π→ΠWithoutEta S .ΠWithoutEta-Structure.Π[]Ty   = S .Π-Structure.Π[]Ty
  Π→ΠWithoutEta S .ΠWithoutEta-Structure.lam     = Π-Structure.lam S
  Π→ΠWithoutEta S .ΠWithoutEta-Structure.app     = Π-Structure.app S
  Π→ΠWithoutEta S .ΠWithoutEta-Structure.Πβ      = Π-Structure.Πβ S
  Π→ΠWithoutEta S .ΠWithoutEta-Structure.lam[]Tm = S .Π-Structure.lam[]Tm
  Π→ΠWithoutEta S .ΠWithoutEta-Structure.app[]Tm = Π-Structure.app[]Tm S
