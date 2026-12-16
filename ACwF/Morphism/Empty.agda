module ACwF.Morphism.Empty where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Empty
open import ACwF.Morphism.Base

open Category
open Functor

module _ {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y)
         (SX : ⊥-Structure X) (SY : ⊥-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = ⊥-Structure SX
    module SY = ⊥-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  private
    variable
       Γ : C .ob

  -- contexts extended by the empty type, along a path between the empty types
  preserves▹⊥ : (Γ : C .ob) → tyMorph (SX.⊥Ty {Γ}) ≡ SY.⊥Ty → F₀ (Γ X.▹ SX.⊥Ty) ≡ F₀ Γ Y.▹ SY.⊥Ty
  preserves▹⊥ Γ e = preserves▹ Γ SX.⊥Ty ∙ cong (F₀ Γ Y.▹_) e

  record ⊥-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preserves⊥Ty : tyMorph (SX.⊥Ty {Γ}) ≡ SY.⊥Ty

      -- over any path between the empty types
      preserves-⊥-elim : (A : X.Ty (Γ X.▹ SX.⊥Ty)) (e : tyMorph SX.⊥Ty ≡ SY.⊥Ty)
                         {A' : Y.Ty (F₀ Γ Y.▹ SY.⊥Ty)}
                         (pA : PathP (λ i → Y.Ty (preserves▹⊥ Γ e i)) (tyMorph A) A')
                       → --------------------------------------------------------
                         PathP (λ i → Y.Tm (preserves▹⊥ Γ e i) (pA i))
                               (tmMorph (SX.⊥-elim A)) (SY.⊥-elim A')

  isProp⊥-Morphism : isProp ⊥-Morphism
  isProp⊥-Morphism a b i .⊥-Morphism.preserves⊥Ty =
    Y.isSetTy _ _ _ (a .⊥-Morphism.preserves⊥Ty) (b .⊥-Morphism.preserves⊥Ty) i
  isProp⊥-Morphism a b i .⊥-Morphism.preserves-⊥-elim A e pA =
    isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _
      (a .⊥-Morphism.preserves-⊥-elim A e pA) (b .⊥-Morphism.preserves-⊥-elim A e pA) i
