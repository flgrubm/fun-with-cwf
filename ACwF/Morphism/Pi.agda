module ACwF.Morphism.Pi where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Pi
open import ACwF.Morphism.Base

open Category
open Functor

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y)
         (SX : Π-Structure X) (SY : Π-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = Π-Structure SX
    module SY = Π-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  -- A morphism of CwFs preserves Π-types.  A type over `Γ ▹ A` and its image
  -- live in contexts that are only equal along `preserves▹`, so they are
  -- related by a path over it.
  record Π-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preservesΠTy : {Γ : C .ob} (A : X.Ty Γ) (B : X.Ty (Γ X.▹ A))
                     {B' : Y.Ty (F₀ Γ Y.▹ tyMorph A)}
                   → PathP (λ i → Y.Ty (preserves▹ Γ A i)) (tyMorph B) B'
                   → ------------------------------------------------------
                     tyMorph (SX.ΠTy A B) ≡ SY.ΠTy (tyMorph A) B'

      preserves-lam : {Γ : C .ob} {A : X.Ty Γ} {B : X.Ty (Γ X.▹ A)} (f : X.Tm (Γ X.▹ A) B)
                      {B' : Y.Ty (F₀ Γ Y.▹ tyMorph A)}
                      (pB : PathP (λ i → Y.Ty (preserves▹ Γ A i)) (tyMorph B) B')
                      {f' : Y.Tm (F₀ Γ Y.▹ tyMorph A) B'}
                    → PathP (λ i → Y.Tm (preserves▹ Γ A i) (pB i)) (tmMorph f) f'
                    → ------------------------------------------------------------
                      tmMorph (SX.lam f) Y.≡Tm SY.lam f'

  -- preservation is a property
  isPropΠ-Morphism : isProp Π-Morphism
  isPropΠ-Morphism a b i .Π-Morphism.preservesΠTy A B pB =
    Y.isSetTy _ _ _ (a .Π-Morphism.preservesΠTy A B pB) (b .Π-Morphism.preservesΠTy A B pB) i
  isPropΠ-Morphism a b i .Π-Morphism.preserves-lam f pB pf =
    Y.isProp≡Tm _ _ (a .Π-Morphism.preserves-lam f pB pf) (b .Π-Morphism.preserves-lam f pB pf) i
