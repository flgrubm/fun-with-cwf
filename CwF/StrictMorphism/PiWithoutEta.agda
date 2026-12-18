module CwF.StrictMorphism.PiWithoutEta where

open import Agda.Primitive using (_⊔_)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import CwF.Base
open import CwF.PiWithoutEta
open import CwF.StrictMorphism.Base

open Category
open Functor

module _ {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y)
         (SX : ΠWithoutEta-Structure X) (SY : ΠWithoutEta-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = ΠWithoutEta-Structure SX
    module SY = ΠWithoutEta-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  private
    variable
      Γ : C .ob

  record ΠWithoutEta-Morphism : Type (ℓOb ⊔ ℓHom ⊔ ℓOb' ⊔ ℓHom' ⊔ ℓTy ⊔ ℓTm ⊔ ℓTy' ⊔ ℓTm') where

    no-eta-equality

    field
      preservesΠTy : (A : X.Ty Γ) (B : X.Ty (Γ X.▹ A))
                     {B' : Y.Ty (F₀ Γ Y.▹ tyMorph A)}
                   → PathP (λ i → Y.Ty (preserves▹ Γ A i)) (tyMorph B) B'
                   → ----------------------------------------------------
                     tyMorph (SX.ΠTy A B) ≡ SY.ΠTy (tyMorph A) B'

      preserves-lam : {A : X.Ty Γ} {B : X.Ty (Γ X.▹ A)} (f : X.Tm (Γ X.▹ A) B)
                      {B' : Y.Ty (F₀ Γ Y.▹ tyMorph A)}
                      (pB : PathP (λ i → Y.Ty (preserves▹ Γ A i)) (tyMorph B) B')
                      {f' : Y.Tm (F₀ Γ Y.▹ tyMorph A) B'}
                    → PathP (λ i → Y.Tm (preserves▹ Γ A i) (pB i)) (tmMorph f) f'
                    → -----------------------------------------------------------
                      tmMorph (SX.lam f) Y.≡Tm SY.lam f'

      -- without η, preservation of app does not follow from that of lam
      preserves-app : {A : X.Ty Γ} {B : X.Ty (Γ X.▹ A)} (t : X.Tm Γ (SX.ΠTy A B))
                      {B' : Y.Ty (F₀ Γ Y.▹ tyMorph A)}
                      (pB : PathP (λ i → Y.Ty (preserves▹ Γ A i)) (tyMorph B) B')
                      {t' : Y.Tm (F₀ Γ) (SY.ΠTy (tyMorph A) B')}
                    → tmMorph t Y.≡Tm t'
                    → ----------------------------------------------------------------------
                      PathP (λ i → Y.Tm (preserves▹ Γ A i) (pB i)) (tmMorph (SX.app t)) (SY.app t')

  open ΠWithoutEta-Morphism

  isPropΠWithoutEta-Morphism : isProp ΠWithoutEta-Morphism
  isPropΠWithoutEta-Morphism a b i .preservesΠTy A B pB =
    Y.isSetTy _ _ _ (a .preservesΠTy A B pB) (b .preservesΠTy A B pB) i
  isPropΠWithoutEta-Morphism a b i .preserves-lam f pB pf =
    Y.isProp≡Tm _ _ (a .preserves-lam f pB pf) (b .preserves-lam f pB pf) i
  isPropΠWithoutEta-Morphism a b i .preserves-app t pB pt =
    isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _ (a .preserves-app t pB pt) (b .preserves-app t pB pt) i
