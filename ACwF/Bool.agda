module ACwF.Bool where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism

open import CategoryTheory.Category

open import Cubical.Data.Bool
open import Cubical.Data.Sigma

open import ACwF.Base
open import ACwF.Eq

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open CategoryStr (Category.str C) using (_∘_)

  private variable
    Δ Γ : Ctx

  record Bool-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      BoolTy : Ty Γ

      Bool[]Ty : (σ : Δ ⟶ Γ)
               → -----------------------
                 BoolTy [ σ ]Ty ≡ BoolTy

      Btrue : Tm Γ BoolTy

      Bfalse : Tm Γ BoolTy

      Btrue[]Tm : (σ : Δ ⟶ Γ)
                → ---------------------
                  Btrue [ σ ]Tm ≡Tm Btrue

      Bfalse[]Tm : (σ : Δ ⟶ Γ)
                 → -----------------------
                   Bfalse [ σ ]Tm ≡Tm Bfalse

    -- The variable, retyped for weakening into Δ ▹ BoolTy (Forded)
    field
      qBool : (σ : Δ ⟶ Γ)
            → ----------------------------------------
              Tm (Δ ▹ BoolTy) (BoolTy [ σ ∘ p ]Ty)

      qBool≡q : (σ : Δ ⟶ Γ)
              → ----------------
                qBool σ ≡Tm q

    -- Weakening into Δ ▹ BoolTy
    _⁺Bool : (σ : Δ ⟶ Γ)
           → ---------------------------
             Δ ▹ BoolTy ⟶ Γ ▹ BoolTy
    σ ⁺Bool = ⟪ σ ∘ p , qBool σ ⟫

    BoolCases : (A : Ty (Γ ▹ BoolTy)) (a : Tm (Γ ▹ BoolTy) A)
              → ---------------------------------------------------------
                Tm Γ (A [ ⟨ Btrue ⟩ ]Ty) × Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty)
    BoolCases A a = a [ ⟨ Btrue ⟩ ]Tm , a [ ⟨ Bfalse ⟩ ]Tm

    field
      Bool-elim : (A : Ty (Γ ▹ BoolTy))
                  (tf : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty) × Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
                → -----------------------------------------------------------
                  Tm (Γ ▹ BoolTy) A

      Bool-elimβ : (A : Ty (Γ ▹ BoolTy))
                 → ------------------------------------
                   section (BoolCases A) (Bool-elim A)

      Bool-elim[]Tm : (A : Ty (Γ ▹ BoolTy))
                      (tf : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty) × Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
                      (σ : Δ ⟶ Γ)
                      -- the cases
                      {tf' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty) × Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)}
                      (pt : tf .fst [ σ ]Tm ≡Tm tf' .fst)
                      (pf : tf .snd [ σ ]Tm ≡Tm tf' .snd)
                    → ------------------------------------------------------------------
                      Bool-elim A tf [ σ ⁺Bool ]Tm ≡ Bool-elim (A [ σ ⁺Bool ]Ty) tf'

  record Bool-Strong (B : Bool-Structure) : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    open Bool-Structure B

    field
      Bool-elimη : (A : Ty (Γ ▹ BoolTy))
                 → ------------------------------------
                   retract (BoolCases A) (Bool-elim A)

  Bool-Eq+Weak→Strong : Eq-Structure cwf → (B : Bool-Structure) → Bool-Strong B
  Bool-Eq+Weak→Strong E B .Bool-Strong.Bool-elimη A a =
    -- funny reasoning in the model
    eqElim                                    -- equality reflection
      (Bool-elim Eq (true-case , false-case)) -- elimination of bool
    where
      open Bool-Structure B
      open Eq-Structure E
      a' = Bool-elim A (BoolCases A a)
      β = Bool-elimβ A (BoolCases A a)
      Eq = EqTy A a' a
      -- reason on each case, true or false.
      -- each case is refl.
      case : (b : Tm _ BoolTy) → a' [ ⟨ b ⟩ ]Tm ≡ a [ ⟨ b ⟩ ]Tm → Tm _ (Eq [ ⟨ b ⟩ ]Ty)
      case b eq = subst⁻ (Tm _) (Eq[]Ty _ _ _ ⟨ b ⟩) (eqIntro eq)
      true-case : Tm _ (EqTy A a' a [ ⟨ Btrue ⟩ ]Ty)
      true-case = case Btrue (cong fst β)
      false-case : Tm _ (EqTy A a' a [ ⟨ Bfalse ⟩ ]Ty)
      false-case = case Bfalse (cong snd β)
