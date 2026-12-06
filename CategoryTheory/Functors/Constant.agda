-- Constant functors
module CategoryTheory.Functors.Constant where

open import Cubical.Foundations.Prelude

open import CategoryTheory.Category
open import CategoryTheory.Functor

open CategoryStr
open isCategory
open Category
open FunctorStr
open isFunctor
open Functor

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

private opaque
  Constant-seq : (D : Category ℓD ℓD') {d : D .str .ob}
               → D .str .id {d} ≡ D .str .id ⋆⟨ D ⟩ D .str .id
  Constant-seq D = sym (D .isCat .⋆IdR _)

Constant : (C : Category ℓC ℓC') (D : Category ℓD ℓD') (d : D .str .ob) → Functor C D
Constant C D d .fun .F-ob c      = d
Constant C D d .fun .F-hom f     = D .str .id
Constant C D d .isFun .F-id      = refl
Constant C D d .isFun .F-seq f g = Constant-seq D
