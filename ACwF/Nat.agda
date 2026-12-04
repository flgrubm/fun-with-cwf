module ACwF.Nat where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Category C hiding (_⋆_)
  open Algebraic C
  open CwF cwf

  private variable
    Θ Δ Γ : Ctx

  record Nat-Ops : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where
    field
      NatTy : Ty Γ
      Nzero : Tm Γ NatTy
      -- an internal definition of suc. morally "suc n" is `NatSuc [ ⟨ n ⟩ ]`.
      Nsuc : Tm (Γ ▹ NatTy) (NatTy [ p ]Ty)

      Nat[]Ty : (σ : Δ ⟶ Γ) → NatTy [ σ ]Ty ≡ NatTy

    _↑ : (σ : Δ ⟶ Γ) → Δ ▹ NatTy ⟶ Γ ▹ NatTy
    σ ↑ = subst (λ X → _ ▹ X ⟶ _ ▹ NatTy) (Nat[]Ty σ) (σ ⁺)
    -- the substitution (γ, n) ↦ (γ, suc n)
    suc⁺ : Γ ▹ NatTy ⟶ Γ ▹ NatTy
    suc⁺ =  p ⁺ ∘ ⟨ Nsuc ⟩
    -- to go from `A n` to `A (suc n)`
    sucσ : ∀ {A} → Γ ▹ NatTy ▹ A ⟶ Γ ▹ NatTy
    sucσ = suc⁺ ∘ p

  module _ (Nat-Ops-field : Nat-Ops) where
    open Nat-Ops Nat-Ops-field

    Nat-ElimTy : Type (ℓ-max ℓOb (ℓ-max ℓTy ℓTm))
    Nat-ElimTy = ∀ {Γ} A
      → (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
      → (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
      → Tm (Γ ▹ NatTy) A

    -- naturality of `elim` along `σ ↑`, the reindexed arguments being related
    -- to the new ones over the type paths `P` and `Q`
    Nat-ElimNatOver : (elim : Nat-ElimTy) (A : Ty (Γ ▹ NatTy)) (σ : Δ ⟶ Γ)
      (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty)) (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
      → A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ↑ ]Ty [ ⟨ Nzero ⟩ ]Ty
      → A [ sucσ {A = A} ]Ty [ σ ↑ ⁺ ]Ty ≡ A [ σ ↑ ]Ty [ sucσ {A = A [ σ ↑ ]Ty} ]Ty
      → Type ℓTm
    Nat-ElimNatOver elim A σ Az As P Q = ∀ Az' As'
      → PathP (λ i → Tm _ (P i)) (Az [ σ ]Tm) Az'
      → PathP (λ i → Tm _ (Q i)) (As [ σ ↑ ⁺ ]Tm) As'
      → elim A Az As [ σ ↑ ]Tm ≡ elim (A [ σ ↑ ]Ty) Az' As'

    -- types form a set, so `Nat-ElimNatOver` may be proved over any type paths
    mkElimNatOver : ∀ {elim : Nat-ElimTy} {A} {σ : Δ ⟶ Γ} {Az As P Q P' Q'}
      → Nat-ElimNatOver elim A σ Az As P Q → Nat-ElimNatOver elim A σ Az As P' Q'
    mkElimNatOver h Az' As' pz ps = h Az' As' (reindex pz) (reindex ps)

  record Nat-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where
    field
      Nat-Ops-field : Nat-Ops
    open Nat-Ops Nat-Ops-field public
    field
      -- this is equivalent to `zero [ σ ] ≡ zero` (over naturality of NatTy)
      Nzero[] : (σ : Δ ⟶ Γ) → ⟨ Nzero ⟩ ∘ σ ≡ σ ↑ ∘ ⟨ Nzero ⟩
      -- same, but along `σ ↑`
      Nsuc[]  : (σ : Δ ⟶ Γ) → suc⁺ ∘ σ ↑ ≡ σ ↑ ∘ suc⁺

    -- `sucσ ∘ ⟨ a ⟩` forgets `a`, leaving `suc⁺`
    [sucσ][⟨⟩]Ty : (A : Ty (Γ ▹ NatTy)) (a : Tm (Γ ▹ NatTy) A)
                 → A [ sucσ ]Ty [ ⟨ a ⟩ ]Ty ≡ A [ suc⁺ ]Ty
    [sucσ][⟨⟩]Ty A a = sym ([][]Ty A ⟨ a ⟩ sucσ)
      ∙ cong (A [_]Ty) (sym (⋆Assoc ⟨ a ⟩ p suc⁺) ∙ cong (suc⁺ ∘_) (p∘⟨⟩≡id a) ∙ ⋆IdL suc⁺)

    [⟨zero⟩][]Ty : (A : Ty (Γ ▹ NatTy)) (σ : Δ ⟶ Γ)
                  → A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ↑ ]Ty [ ⟨ Nzero ⟩ ]Ty
    [⟨zero⟩][]Ty A σ = sym ([][]Ty A σ ⟨ Nzero ⟩) ∙ cong (A [_]Ty) (Nzero[] σ) ∙ [][]Ty A ⟨ Nzero ⟩ (σ ↑)

    -- `sucσ` commutes with lifting `σ`, by `NatSucNat`
    [sucσ][↑⁺]Ty : (A : Ty (Γ ▹ NatTy)) (σ : Δ ⟶ Γ)
                 → A [ sucσ {A = A} ]Ty [ σ ↑ ⁺ ]Ty ≡ A [ σ ↑ ]Ty [ sucσ {A = A [ σ ↑ ]Ty} ]Ty
    [sucσ][↑⁺]Ty A σ = sym ([][]Ty A (σ ↑ ⁺) sucσ)
      ∙ cong (A [_]Ty) ( sym (⋆Assoc (σ ↑ ⁺) p suc⁺)
                       ∙ cong (suc⁺ ∘_) (p∘⁺ (σ ↑))
                       ∙ ⋆Assoc p (σ ↑) suc⁺
                       ∙ cong (_∘ p {A = A [ σ ↑ ]Ty}) (Nsuc[] σ)
                       ∙ sym (⋆Assoc p suc⁺ (σ ↑)))
      ∙ [][]Ty A sucσ (σ ↑)

    field
      Nat-elim : Nat-ElimTy Nat-Ops-field
      Nat-elimβ-z : ∀ A Az As →
        Nat-elim {Γ} A Az As [ ⟨ Nzero ⟩ ]Tm ≡ Az
      Nat-elimβ-s : ∀ A Az As →
        let elim = Nat-elim {Γ} A Az As in
        PathP (λ i → Tm (Γ ▹ NatTy) ([sucσ][⟨⟩]Ty A elim i))
          (As [ ⟨ elim ⟩ ]Tm)
          (elim [ suc⁺ ]Tm)
      -- `mkElimNatOver` lets this be proved over more convenient type paths
      Nat-elimNat : ∀ A (σ : Δ ⟶ Γ) Az As →
        Nat-ElimNatOver Nat-Ops-field Nat-elim A σ Az As ([⟨zero⟩][]Ty A σ) ([sucσ][↑⁺]Ty A σ)
