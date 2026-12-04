module ACwF.Pi where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category

open import ACwF.Base

open Iso

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf

  private variable
    Δ Γ : Ctx

  record Π-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      ΠTy : (A : Ty Γ) (B : Ty (Γ ▹ A))
          → -----------------------------
            Ty Γ

      Π[]Ty : (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Δ ⟶ Γ)
            → -------------------------------------------------
              ΠTy A B [ σ ]Ty ≡ ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)

      ΠTmIso : (A : Ty Γ) (B : Ty (Γ ▹ A))
             → -------------------------------------
               Iso (Tm Γ (ΠTy A B)) (Tm (Γ ▹ A) B)

    app : {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (ΠTy A B))
        → -------------------------------------------------
          Tm (Γ ▹ A) B
    app {A = A} {B} = ΠTmIso A B .fun

    lam : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B)
        → -----------------------------------------------
          Tm Γ (ΠTy A B)
    lam {A = A} {B} = ΠTmIso A B .inv

    Πβ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B)
       → -----------------------------------------------
         app (lam f) ≡ f
    Πβ {A = A} {B} = ΠTmIso A B .sec

    Πη : {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (ΠTy A B))
       → -------------------------------------------------
         lam (app F) ≡ F
    Πη {A = A} {B} = ΠTmIso A B .ret

    field
      lam[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (σ : Δ ⟶ Γ)
              → -----------------------------------------------------------
                lam f [ σ ]Tm ≡Tm lam (f [ σ ⁺ ]Tm)

    -- Naturality of app follows from that of lam
    app[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (ΠTy A B)) (σ : Δ ⟶ Γ)
              {F' : Tm Δ (ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))}
            → F [ σ ]Tm ≡Tm F'
            → ------------------------
              app F [ σ ⁺ ]Tm ≡ app F'
    app[]Tm F σ pF' =
        sym (Πβ (app F [ σ ⁺ ]Tm))
      ∙ cong app (≡Tm→≡ (symTm r ∙Tm pF'))
      where
        r : F [ σ ]Tm ≡Tm lam (app F [ σ ⁺ ]Tm)
        r = cong[]Tm (≡→≡Tm (sym (Πη F))) refl ∙Tm lam[]Tm (app F) σ
