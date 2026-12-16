module ACwF.Morphism.Nat where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Nat
open import ACwF.Morphism.Base

open Category
open Functor

module _ {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y)
         (SX : Nat-Structure X) (SY : Nat-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = Nat-Structure SX
    module SY = Nat-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  private
    variable
      Γ : C .ob

  -- contexts extended by the natural numbers, along a path between the
  -- natural numbers ...
  preserves▹Nat : (Γ : C .ob) → tyMorph (SX.NatTy {Γ}) ≡ SY.NatTy
                → F₀ (Γ X.▹ SX.NatTy) ≡ F₀ Γ Y.▹ SY.NatTy
  preserves▹Nat Γ e = preserves▹ Γ SX.NatTy ∙ cong (F₀ Γ Y.▹_) e

  -- ... and then by a motive
  preserves▹Nat▹ : (Γ : C .ob) (e : tyMorph (SX.NatTy {Γ}) ≡ SY.NatTy)
                   (A : X.Ty (Γ X.▹ SX.NatTy)) {A' : Y.Ty (F₀ Γ Y.▹ SY.NatTy)}
                 → PathP (λ i → Y.Ty (preserves▹Nat Γ e i)) (tyMorph A) A'
                 → F₀ (Γ X.▹ SX.NatTy X.▹ A) ≡ F₀ Γ Y.▹ SY.NatTy Y.▹ A'
  preserves▹Nat▹ Γ e A pA = preserves▹ (Γ X.▹ SX.NatTy) A ∙ (λ i → preserves▹Nat Γ e i Y.▹ pA i)

  record Nat-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preservesNatTy  : tyMorph (SX.NatTy {Γ}) ≡ SY.NatTy
      preserves-Nzero : tmMorph (SX.Nzero {Γ}) Y.≡Tm SY.Nzero

      -- over any path between the natural numbers, and between the types
      preserves-Nsuc : (e : tyMorph (SX.NatTy {Γ}) ≡ SY.NatTy)
                       (es : PathP (λ i → Y.Ty (preserves▹Nat Γ e i))
                                   (tyMorph (SX.NatTy X.[ X.p ]Ty)) (SY.NatTy Y.[ Y.p ]Ty))
                     → --------------------------------------------------------------
                       PathP (λ i → Y.Tm (preserves▹Nat Γ e i) (es i)) (tmMorph SX.Nsuc) SY.Nsuc

      preserves-Nat-elim : (A : X.Ty (Γ X.▹ SX.NatTy))
                           (Az : X.Tm Γ (A X.[ X.⟨ SX.Nzero ⟩ ]Ty))
                           (As : X.Tm (Γ X.▹ SX.NatTy X.▹ A) (A X.[ SX.sucσ ]Ty))
                           (e : tyMorph SX.NatTy ≡ SY.NatTy)
                           -- the motive
                           {A' : Y.Ty (F₀ Γ Y.▹ SY.NatTy)}
                           (pA : PathP (λ i → Y.Ty (preserves▹Nat Γ e i)) (tyMorph A) A')
                           -- the zero case
                           {Az' : Y.Tm (F₀ Γ) (A' Y.[ Y.⟨ SY.Nzero ⟩ ]Ty)}
                           (pz : tmMorph Az Y.≡Tm Az')
                           -- the successor case, over any path between the types
                           {As' : Y.Tm (F₀ Γ Y.▹ SY.NatTy Y.▹ A') (A' Y.[ SY.sucσ ]Ty)}
                           (es : PathP (λ i → Y.Ty (preserves▹Nat▹ Γ e A pA i))
                                       (tyMorph (A X.[ SX.sucσ ]Ty)) (A' Y.[ SY.sucσ ]Ty))
                           (ps : PathP (λ i → Y.Tm (preserves▹Nat▹ Γ e A pA i) (es i)) (tmMorph As) As')
                         → -------------------------------------------------------------
                           PathP (λ i → Y.Tm (preserves▹Nat Γ e i) (pA i))
                                 (tmMorph (SX.Nat-elim A Az As)) (SY.Nat-elim A' Az' As')

  isPropNat-Morphism : isProp Nat-Morphism
  isPropNat-Morphism a b i .Nat-Morphism.preservesNatTy =
    Y.isSetTy _ _ _ (a .Nat-Morphism.preservesNatTy) (b .Nat-Morphism.preservesNatTy) i
  isPropNat-Morphism a b i .Nat-Morphism.preserves-Nzero =
    Y.isProp≡Tm _ _ (a .Nat-Morphism.preserves-Nzero) (b .Nat-Morphism.preserves-Nzero) i
  isPropNat-Morphism a b i .Nat-Morphism.preserves-Nsuc e es =
    isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _
      (a .Nat-Morphism.preserves-Nsuc e es) (b .Nat-Morphism.preserves-Nsuc e es) i
  isPropNat-Morphism a b i .Nat-Morphism.preserves-Nat-elim A Az As e pA pz es ps =
    isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _
      (a .Nat-Morphism.preserves-Nat-elim A Az As e pA pz es ps)
      (b .Nat-Morphism.preserves-Nat-elim A Az As e pA pz es ps) i
