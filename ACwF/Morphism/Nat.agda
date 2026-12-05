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

  -- preservation is a property
  isPropNat-Morphism : isProp Nat-Morphism
  isPropNat-Morphism a b = path
    where
      module a = Nat-Morphism a
      module b = Nat-Morphism b

      pT : {Γ : C .ob} → a.preservesNatTy {Γ} ≡ b.preservesNatTy
      pT = Y.isSetTy _ _ _ _ _

      ctx : (i : I) (Γ : C .ob) → F₀ (Γ X.▹ SX.NatTy) ≡ F₀ Γ Y.▹ SY.NatTy
      ctx i Γ = preserves▹ Γ SX.NatTy ∙ cong (F₀ Γ Y.▹_) (pT i)

      ctx▹ : (i : I) (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.NatTy)) {A' : Y.Ty (F₀ Γ Y.▹ SY.NatTy)}
           → PathP (λ j → Y.Ty (ctx i Γ j)) (tyMorph A) A'
           → F₀ (Γ X.▹ SX.NatTy X.▹ A) ≡ F₀ Γ Y.▹ SY.NatTy Y.▹ A'
      ctx▹ i Γ A pA = preserves▹ (Γ X.▹ SX.NatTy) A ∙ (λ j → ctx i Γ j Y.▹ pA j)

      path : a ≡ b
      path i .Nat-Morphism.preservesNatTy  = pT i
      path i .Nat-Morphism.preserves-Nzero = Y.isProp≡Tm _ _ a.preserves-Nzero b.preserves-Nzero i
      path i .Nat-Morphism.preserves-Nsuc {Γ} =
        isProp→PathP {B = λ i → (e : PathP (λ j → Y.Ty (ctx i Γ j))
                                           (tyMorph (SX.NatTy X.[ X.p ]Ty)) (SY.NatTy Y.[ Y.p ]Ty))
                              → PathP (λ j → Y.Tm (ctx i Γ j) (e j)) (tmMorph SX.Nsuc) SY.Nsuc}
                     (λ i → isPropΠ λ _ → isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _)
                     a.preserves-Nsuc b.preserves-Nsuc i
      path i .Nat-Morphism.preserves-Nat-elim {Γ} A Az As {A'} =
        isProp→PathP {B = λ i → (pA : PathP (λ j → Y.Ty (ctx i Γ j)) (tyMorph A) A')
                                {Az' : Y.Tm (F₀ Γ) (A' Y.[ Y.⟨ SY.Nzero ⟩ ]Ty)}
                                (pz : tmMorph Az Y.≡Tm Az')
                                {As' : Y.Tm (F₀ Γ Y.▹ SY.NatTy Y.▹ A') (A' Y.[ SY.sucσ ]Ty)}
                                (es : PathP (λ j → Y.Ty (ctx▹ i Γ A pA j))
                                            (tyMorph (A X.[ SX.sucσ ]Ty)) (A' Y.[ SY.sucσ ]Ty))
                                (ps : PathP (λ j → Y.Tm (ctx▹ i Γ A pA j) (es j)) (tmMorph As) As')
                              → PathP (λ j → Y.Tm (ctx i Γ j) (pA j))
                                      (tmMorph (SX.Nat-elim A Az As)) (SY.Nat-elim A' Az' As')}
                     (λ i → isPropΠ λ _ → isPropImplicitΠ λ _ → isPropΠ λ _ → isPropImplicitΠ λ _ →
                            isPropΠ2 λ _ _ → isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _)
                     (λ pA {Az'} pz {As'} es ps → a.preserves-Nat-elim A Az As pA {Az'} pz {As'} es ps)
                     (λ pA {Az'} pz {As'} es ps → b.preserves-Nat-elim A Az As pA {Az'} pz {As'} es ps) i
