module ACwF.Nat where

open import Cubical.Foundations.Prelude

open import CategoryTheory.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open CategoryStr (Category.str C) using (_∘_)

  private variable
    Δ Γ : Ctx

  record Nat-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      NatTy : Ty Γ

      Nat[]Ty : (σ : Δ ⟶ Γ)
              → ---------------------
                NatTy [ σ ]Ty ≡ NatTy

      Nzero : Tm Γ NatTy

      Nzero[]Tm : (σ : Δ ⟶ Γ)
                → ---------------------
                  Nzero [ σ ]Tm ≡Tm Nzero

    -- The variable, retyped for weakening into Δ ▹ NatTy (Forded)
    field
      qNat : (σ : Δ ⟶ Γ)
           → --------------------------------------
             Tm (Δ ▹ NatTy) (NatTy [ σ ∘ p ]Ty)

      qNat≡q : (σ : Δ ⟶ Γ)
             → ---------------
               qNat σ ≡Tm q

    -- Weakening into Δ ▹ NatTy
    _⁺Nat : (σ : Δ ⟶ Γ)
          → -------------------------
            Δ ▹ NatTy ⟶ Γ ▹ NatTy
    σ ⁺Nat = ⟪ σ ∘ p , qNat σ ⟫

    field
      -- The successor of the last variable
      Nsuc : Tm (Γ ▹ NatTy) (NatTy [ p ]Ty)

      Nsuc[]Tm : (σ : Δ ⟶ Γ)
               → -------------------------
                 Nsuc [ σ ⁺Nat ]Tm ≡Tm Nsuc

    -- the substitution (γ , n) ↦ (γ , suc n)
    suc⁺ : Γ ▹ NatTy ⟶ Γ ▹ NatTy
    suc⁺ = ⟪ p , Nsuc ⟫

    -- to go from `A n` to `A (suc n)`
    sucσ : {A : Ty (Γ ▹ NatTy)} → Γ ▹ NatTy ▹ A ⟶ Γ ▹ NatTy
    sucσ = suc⁺ ∘ p

    field
      Nat-elim : (A : Ty (Γ ▹ NatTy))
                 (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                 (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
               → ---------------------------------------
                 Tm (Γ ▹ NatTy) A

      Nat-elimβ-z : (A : Ty (Γ ▹ NatTy))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                  → ---------------------------------------
                    Nat-elim A Az As [ ⟨ Nzero ⟩ ]Tm ≡ Az

      Nat-elimβ-s : (A : Ty (Γ ▹ NatTy))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                    (n : Tm Γ NatTy)
                  → --------------------------------------------------------
                    As [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Tm
                    ≡Tm Nat-elim A Az As [ suc⁺ ∘ ⟨ n ⟩ ]Tm

      Nat-elim[]Tm : (A : Ty (Γ ▹ NatTy))
                     (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                     (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                     (σ : Δ ⟶ Γ)
                     -- the zero case
                     {Az' : Tm Δ (A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)}
                     (pz : Az [ σ ]Tm ≡Tm Az')
                     -- the successor case
                     {As' : Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (A [ σ ⁺Nat ]Ty [ sucσ ]Ty)}
                     (ps : As [ (σ ⁺Nat) ⁺ ]Tm ≡Tm As')
                   → -----------------------------------------------------------------------
                     Nat-elim A Az As [ σ ⁺Nat ]Tm ≡ Nat-elim (A [ σ ⁺Nat ]Ty) Az' As'
