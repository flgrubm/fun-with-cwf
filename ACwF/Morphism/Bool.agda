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

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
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

  -- A morphism of CwFs preserves the booleans
  record Bool-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preservesBoolTy : {Γ : C .ob}
                      → -------------------------------------
                        tyMorph (SX.BoolTy {Γ}) ≡ SY.BoolTy

      preserves-Btrue : {Γ : C .ob}
                      → --------------------------------------
                        tmMorph (SX.Btrue {Γ}) Y.≡Tm SY.Btrue

      preserves-Bfalse : {Γ : C .ob}
                       → ----------------------------------------
                         tmMorph (SX.Bfalse {Γ}) Y.≡Tm SY.Bfalse

    -- contexts extended by the booleans
    preserves▹Bool : (Γ : C .ob)
                   → ------------------------------------------
                     F₀ (Γ X.▹ SX.BoolTy) ≡ F₀ Γ Y.▹ SY.BoolTy
    preserves▹Bool Γ = preserves▹ Γ SX.BoolTy ∙ cong (F₀ Γ Y.▹_) preservesBoolTy

    field
      preserves-Bool-elim : {Γ : C .ob} (A : X.Ty (Γ X.▹ SX.BoolTy))
                            (tf : X.Tm Γ (A X.[ X.⟨ SX.Btrue ⟩ ]Ty) × X.Tm Γ (A X.[ X.⟨ SX.Bfalse ⟩ ]Ty))
                            -- the motive
                            {A' : Y.Ty (F₀ Γ Y.▹ SY.BoolTy)}
                            (pA : PathP (λ i → Y.Ty (preserves▹Bool Γ i)) (tyMorph A) A')
                            -- the cases
                            {tf' : Y.Tm (F₀ Γ) (A' Y.[ Y.⟨ SY.Btrue ⟩ ]Ty) × Y.Tm (F₀ Γ) (A' Y.[ Y.⟨ SY.Bfalse ⟩ ]Ty)}
                            (pt : tmMorph (tf .fst) Y.≡Tm tf' .fst)
                            (pf : tmMorph (tf .snd) Y.≡Tm tf' .snd)
                          → ---------------------------------------------------------
                            PathP (λ i → Y.Tm (preserves▹Bool Γ i) (pA i))
                                  (tmMorph (SX.Bool-elim A tf)) (SY.Bool-elim A' tf')

  -- preservation is a property
  isPropBool-Morphism : isProp Bool-Morphism
  isPropBool-Morphism a b = path
    where
      module a = Bool-Morphism a
      module b = Bool-Morphism b

      pT : {Γ : C .ob} → a.preservesBoolTy {Γ} ≡ b.preservesBoolTy
      pT = Y.isSetTy _ _ _ _ _

      ctx : (i : I) (Γ : C .ob) → F₀ (Γ X.▹ SX.BoolTy) ≡ F₀ Γ Y.▹ SY.BoolTy
      ctx i Γ = preserves▹ Γ SX.BoolTy ∙ cong (F₀ Γ Y.▹_) (pT i)

      path : a ≡ b
      path i .Bool-Morphism.preservesBoolTy  = pT i
      path i .Bool-Morphism.preserves-Btrue  = Y.isProp≡Tm _ _ a.preserves-Btrue b.preserves-Btrue i
      path i .Bool-Morphism.preserves-Bfalse = Y.isProp≡Tm _ _ a.preserves-Bfalse b.preserves-Bfalse i
      path i .Bool-Morphism.preserves-Bool-elim {Γ} A tf {A'} =
        isProp→PathP {B = λ i → (pA : PathP (λ j → Y.Ty (ctx i Γ j)) (tyMorph A) A')
                                {tf' : Y.Tm (F₀ Γ) (A' Y.[ Y.⟨ SY.Btrue ⟩ ]Ty) × Y.Tm (F₀ Γ) (A' Y.[ Y.⟨ SY.Bfalse ⟩ ]Ty)}
                                (pt : tmMorph (tf .fst) Y.≡Tm tf' .fst)
                                (pf : tmMorph (tf .snd) Y.≡Tm tf' .snd)
                              → PathP (λ j → Y.Tm (ctx i Γ j) (pA j))
                                      (tmMorph (SX.Bool-elim A tf)) (SY.Bool-elim A' tf')}
                     (λ i → isPropΠ λ _ → isPropImplicitΠ λ _ → isPropΠ2 λ _ _ →
                              isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _)
                     (λ pA {tf'} pt pf → a.preserves-Bool-elim A tf pA {tf'} pt pf)
                     (λ pA {tf'} pt pf → b.preserves-Bool-elim A tf pA {tf'} pt pf) i
