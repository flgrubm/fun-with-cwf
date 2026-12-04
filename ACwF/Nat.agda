module ACwF.Nat where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_)

  private variable
    Δ Γ : Ctx

  record Nat-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      NatTy : Ty Γ

      Nat[]Ty : (σ : Δ ⟶ Γ) → NatTy [ σ ]Ty ≡ NatTy

      Nzero : Tm Γ NatTy

      Nzero[]Tm : (σ : Δ ⟶ Γ) → PathP (λ i → Tm Δ (Nat[]Ty σ i)) (Nzero [ σ ]Tm) Nzero

    -- The variable, retyped for weakening into Δ ▹ NatTy (Forded)
    field
      qNat : (σ : Δ ⟶ Γ) → Tm (Δ ▹ NatTy) (NatTy [ σ ∘ p ]Ty)

      qNat≡q : (σ : Δ ⟶ Γ) (e : NatTy [ σ ∘ p ]Ty ≡ NatTy [ p ]Ty)
           → PathP (λ i → Tm (Δ ▹ NatTy) (e i)) (qNat σ) q

    -- Weakening into Δ ▹ NatTy
    _⁺Nat : (σ : Δ ⟶ Γ) → Δ ▹ NatTy ⟶ Γ ▹ NatTy
    σ ⁺Nat = ⟪ σ ∘ p , qNat σ ⟫

    field
      -- The successor of the last variable
      Nsuc : Tm (Γ ▹ NatTy) (NatTy [ p ]Ty)

      Nsuc[]Tm : (σ : Δ ⟶ Γ)
                 (e : NatTy [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy [ p ]Ty)
               → PathP (λ i → Tm (Δ ▹ NatTy) (e i)) (Nsuc [ σ ⁺Nat ]Tm) Nsuc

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
               → Tm (Γ ▹ NatTy) A

      Nat-elimβ-z : (A : Ty (Γ ▹ NatTy))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                  → Nat-elim A Az As [ ⟨ Nzero ⟩ ]Tm ≡ Az

      Nat-elimβ-s : (A : Ty (Γ ▹ NatTy))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                    (n : Tm Γ NatTy)
                    (e : A [ sucσ ]Ty [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Ty ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty)
                  → PathP (λ i → Tm Γ (e i))
                          (As [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Tm)
                          (Nat-elim A Az As [ suc⁺ ∘ ⟨ n ⟩ ]Tm)

      Nat-elim[]Tm : (A : Ty (Γ ▹ NatTy))
                     (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                     (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                     (σ : Δ ⟶ Γ)
                     -- the zero case
                     {Az' : Tm Δ (A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)}
                     (ez : A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)
                     (pz : PathP (λ i → Tm Δ (ez i)) (Az [ σ ]Tm) Az')
                     -- the successor case
                     {As' : Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (A [ σ ⁺Nat ]Ty [ sucσ ]Ty)}
                     (es : A [ sucσ ]Ty [ (σ ⁺Nat) ⁺ ]Ty ≡ A [ σ ⁺Nat ]Ty [ sucσ ]Ty)
                     (ps : PathP (λ i → Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (es i))
                                 (As [ (σ ⁺Nat) ⁺ ]Tm) As')
                   → Nat-elim A Az As [ σ ⁺Nat ]Tm ≡ Nat-elim (A [ σ ⁺Nat ]Ty) Az' As'
