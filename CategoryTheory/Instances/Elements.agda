-- The category of elements of a presheaf
module CategoryTheory.Instances.Elements where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.Instances.Sets
open import CategoryTheory.Presheaf

open CategoryStr
open isCategory
open Category
open FunctorStr
open isFunctor
open Functor

module Contravariant {ℓ ℓ'} {C : Category ℓ ℓ'} where

  module _ {ℓS} (P : Presheaf C ℓS) where
    private
      module P = PresheafNotation P

    ∫Str : CategoryStr (ℓ-max ℓ ℓS) (ℓ-max ℓ' ℓS)
    ∫Str .ob                       = Σ[ x ∈ C .str .ob ] P.p[ x ]
    ∫Str .Hom[_,_] (x , p) (y , q) = Σ[ f ∈ C [ x , y ] ] (f P.⋆ q) ≡ p
    ∫Str .id                       = C .str .id , P.⋆IdL _
    ∫Str ._⋆_ (f , fy≡x) (g , gz≡y) =
      (f ⋆⟨ C ⟩ g) , (P.⋆Assoc _ _ _ ∙∙ cong (f P.⋆_) gz≡y ∙∙ fy≡x)

    -- morphisms are equal as long as the morphisms in C are equal
    ElementHomPathP : ∀ {o1 o1' o2 o2'} (f : ∫Str .Hom[_,_] o1 o2) (g : ∫Str .Hom[_,_] o1' o2')
            → (p : o1 ≡ o1') (q : o2 ≡ o2')
            → (eqInC : PathP (λ i → C [ fst (p i) , fst (q i) ]) (fst f) (fst g))
            → PathP (λ i → ∫Str .Hom[_,_] (p i) (q i)) f g
    ElementHomPathP _ _ _ _ = ΣPathPProp (λ f → P.isSetPsh _ _)

    ElementHom≡ : ∀ {o1 o2} {f g : ∫Str .Hom[_,_] o1 o2} → fst f ≡ fst g → f ≡ g
    ElementHom≡ p = ElementHomPathP _ _ refl refl p

    opaque
      isCategory∫ : isCategory ∫Str
      isCategory∫ .⋆IdL f       = ElementHom≡ (C .isCat .⋆IdL _)
      isCategory∫ .⋆IdR f       = ElementHom≡ (C .isCat .⋆IdR _)
      isCategory∫ .⋆Assoc f g h = ElementHom≡ (C .isCat .⋆Assoc _ _ _)
      isCategory∫ .isSetHom     =
        isSetΣ (C .isCat .isSetHom) (λ _ → isProp→isSet (P.isSetPsh _ _))

  infix 50 ∫_
  ∫_ : ∀ {ℓS} → Presheaf C ℓS → Category (ℓ-max ℓ ℓS) (ℓ-max ℓ' ℓS)
  ∫ P = category (∫Str P) (isCategory∫ P)
