module ACwF.Morphism.Nat where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Nat
open import ACwF.Morphism.Base

open Category
open Functor

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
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

  -- A morphism of CwFs preserves the natural numbers
  record Nat-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preservesNatTy : {Γ : C .ob}
                     → -----------------------------------
                       tyMorph (SX.NatTy {Γ}) ≡ SY.NatTy

      preserves-Nzero : {Γ : C .ob}
                      → --------------------------------------
                        tmMorph (SX.Nzero {Γ}) Y.≡Tm SY.Nzero

    -- contexts extended by the natural numbers
    preserves▹Nat : (Γ : C .ob)
                  → ----------------------------------------
                    F₀ (Γ X.▹ SX.NatTy) ≡ F₀ Γ Y.▹ SY.NatTy
    preserves▹Nat Γ = preserves▹ Γ SX.NatTy ∙ cong (F₀ Γ Y.▹_) preservesNatTy

    -- ... and then by a motive
    preserves▹Nat▹ : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.NatTy))
                     {A' : Y.Ty (F₀ Γ Y.▹ SY.NatTy)}
                   → PathP (λ i → Y.Ty (preserves▹Nat Γ i)) (tyMorph A) A'
                   → ----------------------------------------------------
                     F₀ (Γ X.▹ SX.NatTy X.▹ A) ≡ F₀ Γ Y.▹ SY.NatTy Y.▹ A'
    preserves▹Nat▹ Γ A pA = preserves▹ (Γ X.▹ SX.NatTy) A ∙ (λ i → preserves▹Nat Γ i Y.▹ pA i)

    field
      -- over any path between the types
      preserves-Nsuc : {Γ : C .ob}
                       (e : PathP (λ i → Y.Ty (preserves▹Nat Γ i))
                                  (tyMorph (SX.NatTy X.[ X.p ]Ty)) (SY.NatTy Y.[ Y.p ]Ty))
                     → --------------------------------------------------------------
                       PathP (λ i → Y.Tm (preserves▹Nat Γ i) (e i)) (tmMorph SX.Nsuc) SY.Nsuc

      preserves-Nat-elim : {Γ : C .ob} (A : X.Ty (Γ X.▹ SX.NatTy))
                           (Az : X.Tm Γ (A X.[ X.⟨ SX.Nzero ⟩ ]Ty))
                           (As : X.Tm (Γ X.▹ SX.NatTy X.▹ A) (A X.[ SX.sucσ ]Ty))
                           -- the motive
                           {A' : Y.Ty (F₀ Γ Y.▹ SY.NatTy)}
                           (pA : PathP (λ i → Y.Ty (preserves▹Nat Γ i)) (tyMorph A) A')
                           -- the zero case
                           {Az' : Y.Tm (F₀ Γ) (A' Y.[ Y.⟨ SY.Nzero ⟩ ]Ty)}
                           (pz : tmMorph Az Y.≡Tm Az')
                           -- the successor case, over any path between the types
                           {As' : Y.Tm (F₀ Γ Y.▹ SY.NatTy Y.▹ A') (A' Y.[ SY.sucσ ]Ty)}
                           (es : PathP (λ i → Y.Ty (preserves▹Nat▹ Γ A pA i))
                                       (tyMorph (A X.[ SX.sucσ ]Ty)) (A' Y.[ SY.sucσ ]Ty))
                           (ps : PathP (λ i → Y.Tm (preserves▹Nat▹ Γ A pA i) (es i)) (tmMorph As) As')
                         → -------------------------------------------------------------
                           PathP (λ i → Y.Tm (preserves▹Nat Γ i) (pA i))
                                 (tmMorph (SX.Nat-elim A Az As)) (SY.Nat-elim A' Az' As')
