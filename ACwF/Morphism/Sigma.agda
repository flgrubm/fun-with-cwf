module ACwF.Morphism.Sigma where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Sigma
open import ACwF.Morphism.Base

open Category
open Functor

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y)
         (SX : Σ-Structure X) (SY : Σ-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = Σ-Structure SX
    module SY = Σ-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  -- A morphism of CwFs preserves Σ-types
  record Σ-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preservesΣTy : {Γ : C .ob} (A : X.Ty Γ) (B : X.Ty (Γ X.▹ A))
                     {B' : Y.Ty (F₀ Γ Y.▹ tyMorph A)}
                   → PathP (λ i → Y.Ty (preserves▹ Γ A i)) (tyMorph B) B'
                   → ------------------------------------------------------
                     tyMorph (SX.ΣTy A B) ≡ SY.ΣTy (tyMorph A) B'

      preserves-pair : {Γ : C .ob} {A : X.Ty Γ} {B : X.Ty (Γ X.▹ A)}
                       (a : X.Tm Γ A) (b : X.Tm Γ (B X.[ X.⟨ a ⟩ ]Ty))
                       {B' : Y.Ty (F₀ Γ Y.▹ tyMorph A)}
                       (pB : PathP (λ i → Y.Ty (preserves▹ Γ A i)) (tyMorph B) B')
                       {b' : Y.Tm (F₀ Γ) (B' Y.[ Y.⟨ tmMorph a ⟩ ]Ty)}
                     → tmMorph b Y.≡Tm b'
                     → ------------------------------------------------
                       tmMorph (SX.pair a b) Y.≡Tm SY.pair (tmMorph a) b'
