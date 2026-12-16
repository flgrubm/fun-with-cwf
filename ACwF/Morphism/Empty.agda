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

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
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

  -- A morphism of CwFs preserves the empty type
  record ⊥-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preserves⊥Ty : {Γ : C .ob}
                   → -------------------------------
                     tyMorph (SX.⊥Ty {Γ}) ≡ SY.⊥Ty

    -- contexts extended by the empty type
    preserves▹⊥ : (Γ : C .ob)
                → ------------------------------------
                  F₀ (Γ X.▹ SX.⊥Ty) ≡ F₀ Γ Y.▹ SY.⊥Ty
    preserves▹⊥ Γ = preserves▹ Γ SX.⊥Ty ∙ cong (F₀ Γ Y.▹_) preserves⊥Ty

    field
      preserves-⊥-elim : {Γ : C .ob} (A : X.Ty (Γ X.▹ SX.⊥Ty))
                         {A' : Y.Ty (F₀ Γ Y.▹ SY.⊥Ty)}
                         (pA : PathP (λ i → Y.Ty (preserves▹⊥ Γ i)) (tyMorph A) A')
                       → --------------------------------------------------------
                         PathP (λ i → Y.Tm (preserves▹⊥ Γ i) (pA i))
                               (tmMorph (SX.⊥-elim A)) (SY.⊥-elim A')

  -- preservation is a property
  isProp⊥-Morphism : isProp ⊥-Morphism
  isProp⊥-Morphism a b = path
    where
      module a = ⊥-Morphism a
      module b = ⊥-Morphism b

      pT : {Γ : C .ob} → a.preserves⊥Ty {Γ} ≡ b.preserves⊥Ty
      pT = Y.isSetTy _ _ _ _ _

      ctx : (i : I) (Γ : C .ob) → F₀ (Γ X.▹ SX.⊥Ty) ≡ F₀ Γ Y.▹ SY.⊥Ty
      ctx i Γ = preserves▹ Γ SX.⊥Ty ∙ cong (F₀ Γ Y.▹_) (pT i)

      path : a ≡ b
      path i .⊥-Morphism.preserves⊥Ty = pT i
      path i .⊥-Morphism.preserves-⊥-elim {Γ} A {A'} =
        isProp→PathP {B = λ i → (pA : PathP (λ j → Y.Ty (ctx i Γ j)) (tyMorph A) A')
                              → PathP (λ j → Y.Tm (ctx i Γ j) (pA j))
                                      (tmMorph (SX.⊥-elim A)) (SY.⊥-elim A')}
                     (λ i → isPropΠ λ _ → isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _)
                     (a.preserves-⊥-elim A) (b.preserves-⊥-elim A) i
