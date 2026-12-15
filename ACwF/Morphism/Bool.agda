module ACwF.Morphism.Bool where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Bool
open import ACwF.Morphism.Base

open Category
open Functor

module _ {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y)
         (SX : Bool-Structure X) (SY : Bool-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = Bool-Structure SX
    module SY = Bool-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  private
    variable
      Γ : C .ob

  -- contexts extended by the booleans, along a path between the booleans
  preserves▹Bool : (Γ : C .ob) → tyMorph (SX.BoolTy {Γ}) ≡ SY.BoolTy
                 → F₀ (Γ X.▹ SX.BoolTy) ≡ F₀ Γ Y.▹ SY.BoolTy
  preserves▹Bool Γ e = preserves▹ Γ SX.BoolTy ∙ cong (F₀ Γ Y.▹_) e

  record Bool-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preservesBoolTy  : tyMorph (SX.BoolTy {Γ}) ≡ SY.BoolTy
      preserves-Btrue  : tmMorph (SX.Btrue {Γ}) Y.≡Tm SY.Btrue
      preserves-Bfalse : tmMorph (SX.Bfalse {Γ}) Y.≡Tm SY.Bfalse

      -- over any path between the booleans
      preserves-Bool-elim : (A : X.Ty (Γ X.▹ SX.BoolTy))
                            (tf : X.Tm Γ (A X.[ X.⟨ SX.Btrue ⟩ ]Ty) × X.Tm Γ (A X.[ X.⟨ SX.Bfalse ⟩ ]Ty))
                            (e : tyMorph SX.BoolTy ≡ SY.BoolTy)
                            -- the motive
                            {A' : Y.Ty (F₀ Γ Y.▹ SY.BoolTy)}
                            (pA : PathP (λ i → Y.Ty (preserves▹Bool Γ e i)) (tyMorph A) A')
                            -- the cases
                            {tf' : Y.Tm (F₀ Γ) (A' Y.[ Y.⟨ SY.Btrue ⟩ ]Ty) × Y.Tm (F₀ Γ) (A' Y.[ Y.⟨ SY.Bfalse ⟩ ]Ty)}
                            (pt : tmMorph (tf .fst) Y.≡Tm tf' .fst)
                            (pf : tmMorph (tf .snd) Y.≡Tm tf' .snd)
                          → ---------------------------------------------------------
                            PathP (λ i → Y.Tm (preserves▹Bool Γ e i) (pA i))
                                  (tmMorph (SX.Bool-elim A tf)) (SY.Bool-elim A' tf')

  isPropBool-Morphism : isProp Bool-Morphism
  isPropBool-Morphism a b i .Bool-Morphism.preservesBoolTy =
    Y.isSetTy _ _ _ (a .Bool-Morphism.preservesBoolTy) (b .Bool-Morphism.preservesBoolTy) i
  isPropBool-Morphism a b i .Bool-Morphism.preserves-Btrue =
    Y.isProp≡Tm _ _ (a .Bool-Morphism.preserves-Btrue) (b .Bool-Morphism.preserves-Btrue) i
  isPropBool-Morphism a b i .Bool-Morphism.preserves-Bfalse =
    Y.isProp≡Tm _ _ (a .Bool-Morphism.preserves-Bfalse) (b .Bool-Morphism.preserves-Bfalse) i
  isPropBool-Morphism a b i .Bool-Morphism.preserves-Bool-elim A tf e pA pt pf =
    isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _
      (a .Bool-Morphism.preserves-Bool-elim A tf e pA pt pf)
      (b .Bool-Morphism.preserves-Bool-elim A tf e pA pt pf) i
