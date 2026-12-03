module ACwF.Sigma where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf

  private variable
    Θ Δ Γ : Ctx

  record Σ-Structure : Type (ℓ-suc (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy  ℓTm)))) where

    no-eta-equality

    field
      ΣTy : (A : Ty Γ) (B : Ty (Γ ▹ A)) → Ty Γ

      Σ[]Ty : (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Δ ⟶ Γ)
             → (ΣTy A B) [ σ ]Ty ≡ ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)

      ΣTmIso : (A : Ty Γ) (B : Ty (Γ ▹ A))
             → Iso (Tm Γ (ΣTy A B)) (Σ[ a ∈ Tm Γ A ] Tm Γ (B [ ⟨ a ⟩ ]Ty))

    pair : {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
         → Tm Γ (ΣTy A B)
    pair a b = ΣTmIso _ _ .Iso.inv (a , b)

    π₁ : {A : Ty Γ} {B : Ty (Γ ▹ A)} → Tm Γ (ΣTy A B)
       → Tm Γ A
    π₁ t = ΣTmIso _ _ .Iso.fun t .fst

    π₂ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B))
       → Tm Γ (B [ ⟨ π₁ t ⟩ ]Ty)
    π₂ t = ΣTmIso _ _ .Iso.fun t .snd

    Σβ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
       → (π₁ (pair a b) , π₂ (pair a b)) ≡ (a , b)
    Σβ a b = ΣTmIso _ _ .Iso.sec (a , b)

    Ση : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B))
       → pair (π₁ t) (π₂ t) ≡ t
    Ση = ΣTmIso _ _ .Iso.ret

    field
      [⟨⟩][]Ty : (A : Ty Γ) (B : Ty (Γ ▹ A)) (a : Tm Γ A) (σ : Δ ⟶ Γ)
               → B [ ⟨ a ⟩ ]Ty [ σ ]Ty ≡ B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty

      -- stated relationally: `b'` is `b [ σ ]Tm` moved along `[⟨⟩][]Ty`
      pair[]Tm : (A : Ty Γ) (B : Ty (Γ ▹ A)) (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty)) (σ : Δ ⟶ Γ)
                 {b' : Tm Δ (B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)}
               → PathP (λ i → Tm Δ ([⟨⟩][]Ty A B a σ i)) (b [ σ ]Tm) b'
               → PathP (λ i → Tm Δ (Σ[]Ty A B σ i)) (pair a b [ σ ]Tm) (pair (a [ σ ]Tm) b')
