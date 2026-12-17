module Statements.UIP where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Model

module _ {ℓOb ℓHom ℓTy ℓTm : Level} (C : Category ℓOb ℓHom) (model : Model C ℓTy ℓTm) where

  open Model model

  hasUIP : Type (ℓ-max ℓOb (ℓ-max ℓTy ℓTm))
  hasUIP = ∀ {Γ} (A : Ty Γ) (a b : Tm Γ A) (e e' : Tm Γ (IdTy A a b))
      → Tm Γ (IdTy (IdTy A a b) e e')
