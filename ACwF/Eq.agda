module ACwF.Eq where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Categories.Category
open import ACwF.Base

module _ {ℓTy ℓTm ℓOb ℓHom : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf

  private variable
    Δ Γ : Ctx

  record Eq-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      EqTy : (A : Ty Γ) (a b : Tm Γ A)
           → -------------------------
             Ty Γ

      Eq[]Ty : (A : Ty Γ) (a b : Tm Γ A) (σ : Δ ⟶ Γ)
             → -------------------------------------------------------------
               EqTy A a b [ σ ]Ty ≡ EqTy (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)

      EqTmIso : (A : Ty Γ) (a b : Tm Γ A)
              → ----------------------------------
                Iso (Tm Γ (EqTy A a b)) (a ≡ b)

    -- equality reflection
    eqElim : {A : Ty Γ} {a b : Tm Γ A} (t : Tm Γ (EqTy A a b))
           → ---------------------------------------------------
             a ≡ b
    eqElim = EqTmIso _ _ _ .Iso.fun

    eqIntro : {A : Ty Γ} {a b : Tm Γ A} (e : a ≡ b)
            → ---------------------------------------
              Tm Γ (EqTy A a b)
    eqIntro = EqTmIso _ _ _ .Iso.inv

    Eqβ : {A : Ty Γ} {a b : Tm Γ A} (e : a ≡ b)
        → ---------------------------------------
          eqElim (eqIntro e) ≡ e
    Eqβ = EqTmIso _ _ _ .Iso.sec

    Eqη : {A : Ty Γ} {a b : Tm Γ A} (t : Tm Γ (EqTy A a b))
        → ---------------------------------------------------
          eqIntro (eqElim t) ≡ t
    Eqη = EqTmIso _ _ _ .Iso.ret

    field
      eqIntro[]Tm : {A : Ty Γ} {a b : Tm Γ A} (e : a ≡ b) (σ : Δ ⟶ Γ)
                  → -----------------------------------------------------
                    eqIntro e [ σ ]Tm ≡Tm eqIntro (cong (_[ σ ]Tm) e)
