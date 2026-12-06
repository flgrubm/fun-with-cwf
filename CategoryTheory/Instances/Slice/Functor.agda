-- Composition with a morphism, as a functor between slice categories
module CategoryTheory.Instances.Slice.Functor where

open import Cubical.Foundations.Prelude

open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.Instances.Slice.Base

open CategoryStr
open isCategory
open Category
open FunctorStr
open isFunctor
open Functor

private
  variable
    ℓ ℓ' : Level
    C : Category ℓ ℓ'

infix 40 ∑_

∑_ : ∀ {c d} (f : C [ c , d ]) → Functor (SliceCat C c) (SliceCat C d)
(∑_ {C = C} f) .fun .F-ob (sliceob x)     = sliceob (x ⋆⟨ C ⟩ f)
(∑_ {C = C} f) .fun .F-hom (slicehom h p) =
  slicehom h (sym (C .isCat .⋆Assoc _ _ _) ∙ cong (λ v → v ⋆⟨ C ⟩ f) p)
(∑_ {C = C} f) .isFun .F-id               = SliceHom-≡-intro' C _ refl
(∑_ {C = C} f) .isFun .F-seq _ _          = SliceHom-≡-intro' C _ refl
