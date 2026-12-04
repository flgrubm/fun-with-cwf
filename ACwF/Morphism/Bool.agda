module ACwF.Morphism.Bool where

open import Cubical.Foundations.Prelude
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
