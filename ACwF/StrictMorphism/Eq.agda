module ACwF.StrictMorphism.Eq where

open import Agda.Primitive using (_⊔_)

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Eq
open import ACwF.StrictMorphism.Base

open Category
open Functor

module _ {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y) (SX : Eq-Structure X) (SY : Eq-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = Eq-Structure SX
    module SY = Eq-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  private
    variable
      Γ : C .ob

  record Eq-Morphism : Type (ℓOb ⊔ ℓHom ⊔ ℓOb' ⊔ ℓHom' ⊔ ℓTy ⊔ ℓTm ⊔ ℓTy' ⊔ ℓTm') where

    no-eta-equality

    field
      preservesEqTy : (A : X.Ty Γ) (a b : X.Tm Γ A)
                    → ---------------------------------------------------------------------
                      tyMorph (SX.EqTy A a b) ≡ SY.EqTy (tyMorph A) (tmMorph a) (tmMorph b)

      preserves-eqIntro : {A : X.Ty Γ} {a b : X.Tm Γ A} (e : a ≡ b)
                        → --------------------------------------------------------
                          tmMorph (SX.eqIntro e) Y.≡Tm SY.eqIntro (cong tmMorph e)

  isPropEq-Morphism : isProp Eq-Morphism
  isPropEq-Morphism a b i .Eq-Morphism.preservesEqTy A x y =
    Y.isSetTy _ _ _ (a .Eq-Morphism.preservesEqTy A x y) (b .Eq-Morphism.preservesEqTy A x y) i
  isPropEq-Morphism a b i .Eq-Morphism.preserves-eqIntro e =
    Y.isProp≡Tm _ _ (a .Eq-Morphism.preserves-eqIntro e) (b .Eq-Morphism.preserves-eqIntro e) i
