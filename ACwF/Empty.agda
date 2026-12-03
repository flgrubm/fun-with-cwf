module ACwF.Empty where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Categories.Category
open import ACwF.Base
open import ACwF.Eq

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf

  private variable
    Δ Γ : Ctx

  record ⊥-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      ⊥Ty : Ty Γ

      ⊥[]Ty : (σ : Δ ⟶ Γ) → ⊥Ty [ σ ]Ty ≡ ⊥Ty

      ⊥-elim : (A : Ty (Γ ▹ ⊥Ty)) → Tm (Γ ▹ ⊥Ty) A

      -- stated relationally: `A'` is `A [ σ ⁺ ]Ty` moved along `⊥[]Ty`
      ⊥-elim[]Tm : (A : Ty (Γ ▹ ⊥Ty)) (σ : Δ ⟶ Γ)
                   {A' : Ty (Δ ▹ ⊥Ty)}
                   (pA : PathP (λ i → Ty (Δ ▹ ⊥[]Ty σ i)) (A [ σ ⁺ ]Ty) A')
                 → PathP (λ i → Tm (Δ ▹ ⊥[]Ty σ i) (pA i)) (⊥-elim A [ σ ⁺ ]Tm) (⊥-elim A')

  record ⊥-Strong (⊥ : ⊥-Structure) : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    open ⊥-Structure ⊥

    field
      ⊥-elimη : (A : Ty (Γ ▹ ⊥Ty)) (x : Tm (Γ ▹ ⊥Ty) A) → x ≡ ⊥-elim A

  ⊥-Eq+Weak→Strong : Eq-Structure cwf → (⊥ : ⊥-Structure) → ⊥-Strong ⊥
  ⊥-Eq+Weak→Strong E ⊥ .⊥-Strong.⊥-elimη A x =
    EqTmIso A x (⊥-elim A) .Iso.fun
      (⊥-elim (EqTy A x (⊥-elim A)))
    where
      open Eq-Structure E
      open ⊥-Structure ⊥
