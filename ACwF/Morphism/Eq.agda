module ACwF.Morphism.Eq where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Eq
open import ACwF.Morphism.Base

open Category
open Functor

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y)
         (SX : Eq-Structure X) (SY : Eq-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = Eq-Structure SX
    module SY = Eq-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  -- A morphism of CwFs preserves equality types
  record Eq-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preservesEqTy : {Γ : C .ob} (A : X.Ty Γ) (a b : X.Tm Γ A)
                    → -----------------------------------------------------------------
                      tyMorph (SX.EqTy A a b) ≡ SY.EqTy (tyMorph A) (tmMorph a) (tmMorph b)

      preserves-eqIntro : {Γ : C .ob} {A : X.Ty Γ} {a b : X.Tm Γ A} (e : a ≡ b)
                        → -------------------------------------------------------
                          tmMorph (SX.eqIntro e) Y.≡Tm SY.eqIntro (cong tmMorph e)

  -- preservation is a property
  isPropEq-Morphism : isProp Eq-Morphism
  isPropEq-Morphism a b i .Eq-Morphism.preservesEqTy A x y =
    Y.isSetTy _ _ _ (a .Eq-Morphism.preservesEqTy A x y) (b .Eq-Morphism.preservesEqTy A x y) i
  isPropEq-Morphism a b i .Eq-Morphism.preserves-eqIntro e =
    Y.isProp≡Tm _ _ (a .Eq-Morphism.preserves-eqIntro e) (b .Eq-Morphism.preserves-eqIntro e) i
