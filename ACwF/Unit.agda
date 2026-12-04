module ACwF.Unit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Categories.Category
open import Cubical.Data.Unit
open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf

  private variable
    Δ Γ : Ctx

  record Unit-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      UnitTy : Ty Γ

      Unit[]Ty : (σ : Δ ⟶ Γ)
               → ---------------------
                 UnitTy [ σ ]Ty ≡ UnitTy

      UnitTmIso : Iso (Tm Γ UnitTy) Unit

    unit : Tm Γ UnitTy
    unit = UnitTmIso .Iso.inv tt

    Unitη : (t : Tm Γ UnitTy)
          → -----------------
            t ≡ unit
    Unitη t = sym (UnitTmIso .Iso.ret t)

    field
      unit[]Tm : (σ : Δ ⟶ Γ)
               → -------------------
                 unit [ σ ]Tm ≡Tm unit
