module ACwF.Morphism.Unit where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Unit
open import ACwF.Morphism.Base

open Category
open Functor

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y)
         (SX : Unit-Structure X) (SY : Unit-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = Unit-Structure SX
    module SY = Unit-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  -- A morphism of CwFs preserves the unit type (its element is then
  -- preserved automatically, by η)
  record Unit-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preservesUnitTy : {Γ : C .ob}
                      → -------------------------------------
                        tyMorph (SX.UnitTy {Γ}) ≡ SY.UnitTy

  -- preservation is a property
  isPropUnit-Morphism : isProp Unit-Morphism
  isPropUnit-Morphism a b i .Unit-Morphism.preservesUnitTy =
    Y.isSetTy _ _ _ (a .Unit-Morphism.preservesUnitTy) (b .Unit-Morphism.preservesUnitTy) i
