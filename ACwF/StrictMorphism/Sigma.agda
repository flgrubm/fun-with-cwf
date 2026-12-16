module ACwF.StrictMorphism.Sigma where

open import Agda.Primitive using (_⊔_)

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Sigma
open import ACwF.StrictMorphism.Base

open Category
open Functor

module _ {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y) (SX : Σ-Structure X) (SY : Σ-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = Σ-Structure SX
    module SY = Σ-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  private
    variable
      Γ : C .ob

  record Σ-Morphism : Type (ℓOb ⊔ ℓHom ⊔ ℓOb' ⊔ ℓHom' ⊔ ℓTy ⊔ ℓTm ⊔ ℓTy' ⊔ ℓTm') where

    no-eta-equality

    field
      preservesΣTy : (A : X.Ty Γ) (B : X.Ty (Γ X.▹ A))
                     {B' : Y.Ty (F₀ Γ Y.▹ tyMorph A)}
                   → PathP (λ i → Y.Ty (preserves▹ Γ A i)) (tyMorph B) B'
                   → ------------------------------------------------------
                     tyMorph (SX.ΣTy A B) ≡ SY.ΣTy (tyMorph A) B'

      preserves-pair : {A : X.Ty Γ} {B : X.Ty (Γ X.▹ A)}
                       (a : X.Tm Γ A) (b : X.Tm Γ (B X.[ X.⟨ a ⟩ ]Ty))
                       {B' : Y.Ty (F₀ Γ Y.▹ tyMorph A)}
                       (pB : PathP (λ i → Y.Ty (preserves▹ Γ A i)) (tyMorph B) B')
                       {b' : Y.Tm (F₀ Γ) (B' Y.[ Y.⟨ tmMorph a ⟩ ]Ty)}
                     → tmMorph b Y.≡Tm b'
                     → ------------------------------------------------
                       tmMorph (SX.pair a b) Y.≡Tm SY.pair (tmMorph a) b'

  isPropΣ-Morphism : isProp Σ-Morphism
  isPropΣ-Morphism a b i .Σ-Morphism.preservesΣTy A B pB =
    Y.isSetTy _ _ _ (a .Σ-Morphism.preservesΣTy A B pB) (b .Σ-Morphism.preservesΣTy A B pB) i
  isPropΣ-Morphism a b i .Σ-Morphism.preserves-pair x y pB pb =
    Y.isProp≡Tm _ _ (a .Σ-Morphism.preserves-pair x y pB pb)
                    (b .Σ-Morphism.preserves-pair x y pB pb) i
