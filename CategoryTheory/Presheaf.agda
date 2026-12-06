-- Presheaves: functors from the opposite category to sets
module CategoryTheory.Presheaf where

open import Cubical.Foundations.Prelude

open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.Instances.Functors
open import CategoryTheory.Instances.Sets

open CategoryStr using (ob ; id)
open Category
open FunctorStr
open isFunctor
open Functor

private
  variable
    ℓ ℓ' ℓS : Level

Presheaf : Category ℓ ℓ' → (ℓS : Level) → Type (ℓ-max (ℓ-max ℓ ℓ') (ℓ-suc ℓS))
Presheaf C ℓS = Functor (C ^op) (SET ℓS)

PresheafCategory : Category ℓ ℓ' → (ℓS : Level)
                 → Category (ℓ-max (ℓ-max ℓ ℓ') (ℓ-suc ℓS)) (ℓ-max (ℓ-max ℓ ℓ') ℓS)
PresheafCategory C ℓS = FUNCTOR (C ^op) (SET ℓS)

module PresheafNotation {ℓo ℓh} {C : Category ℓo ℓh} {ℓp} (P : Presheaf C ℓp) where

  p[_] : C .str .ob → Type ℓp
  p[ x ] = P .fun .F-ob x .fst

  infixr 9 _⋆_
  _⋆_ : ∀ {x y} (f : C [ x , y ]) (g : p[ y ]) → p[ x ]
  f ⋆ g = P .fun .F-hom f g

  ⋆IdL : ∀ {x} (g : p[ x ]) → C .str .id ⋆ g ≡ g
  ⋆IdL = funExt⁻ (P .isFun .F-id)

  ⋆Assoc : ∀ {x y z} (f : C [ x , y ]) (g : C [ y , z ]) (h : p[ z ])
         → (f ⋆⟨ C ⟩ g) ⋆ h ≡ f ⋆ (g ⋆ h)
  ⋆Assoc f g = funExt⁻ (P .isFun .F-seq g f)

  ⟨_⟩⋆⟨_⟩ : ∀ {x y} {f f' : C [ x , y ]} {g g' : p[ y ]}
          → f ≡ f' → g ≡ g' → f ⋆ g ≡ f' ⋆ g'
  ⟨ f≡f' ⟩⋆⟨ g≡g' ⟩ = cong₂ _⋆_ f≡f' g≡g'

  ⟨⟩⋆⟨_⟩ : ∀ {x y} {f : C [ x , y ]} {g g' : p[ y ]}
         → g ≡ g' → f ⋆ g ≡ f ⋆ g'
  ⟨⟩⋆⟨_⟩ = ⟨ refl ⟩⋆⟨_⟩

  ⟨_⟩⋆⟨⟩ : ∀ {x y} {f f' : C [ x , y ]} {g : p[ y ]}
         → f ≡ f' → f ⋆ g ≡ f' ⋆ g
  ⟨_⟩⋆⟨⟩ = ⟨_⟩⋆⟨ refl ⟩

  isSetPsh : ∀ {x} → isSet (p[ x ])
  isSetPsh {x} = P .fun .F-ob x .snd
