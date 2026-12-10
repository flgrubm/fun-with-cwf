module Statements.FunExt where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Model

module _ {ℓOb ℓHom ℓTy ℓTm : Level} (C : Category ℓOb ℓHom) (model : Model C ℓTy ℓTm) where
  open Model model

  hasFunExt : Type (ℓ-max ℓOb (ℓ-max ℓTy ℓTm))
  hasFunExt = ∀ {Γ} (A : Ty Γ) (B : Ty (Γ ▹ A)) (f g : Tm Γ (ΠTy A B))
         → Tm Γ (ΠTy A (IdTy B (app f) (app g)))
         → Tm Γ (IdTy (ΠTy A B) f g)
