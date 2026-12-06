-- Slice categories
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

open import CategoryTheory.Category

open CategoryStr
open isCategory
open Category
open Iso

module CategoryTheory.Instances.Slice.Base {ℓ ℓ' : Level} (C : Category ℓ ℓ') (c : C .str .ob) where

-- The objects and morphisms are records with η: they are data, and functions
-- on them are defined by matching on the constructors.
record SliceOb : Type (ℓ-max ℓ ℓ') where
  constructor sliceob
  field
    {S-ob} : C .str .ob
    S-arr  : C [ S-ob , c ]

open SliceOb public

record SliceHom (a b : SliceOb) : Type ℓ' where
  constructor slicehom
  field
    S-hom  : C [ S-ob a , S-ob b ]
    -- commutative diagram
    S-comm : S-hom ⋆⟨ C ⟩ S-arr b ≡ S-arr a

open SliceHom public

SliceHom-≡-intro' : ∀ {a b} {f g : C [ a .S-ob , b .S-ob ]} {c₁} {c₂}
                  → (p : f ≡ g)
                  → slicehom f c₁ ≡ slicehom g c₂
SliceHom-≡-intro' {a} {b} {f} {g} {c₁} {c₂} p i = slicehom (p i) (c₁≡c₂ i)
  where
    c₁≡c₂ : PathP (λ i → p i ⋆⟨ C ⟩ b .S-arr ≡ a .S-arr) c₁ c₂
    c₁≡c₂ = isProp→PathP (λ i → C .isCat .isSetHom _ _) c₁ c₂

-- SliceHom is isomorphic to the Sigma type with the same components
SliceHom-Σ-Iso : ∀ {a b}
               → Iso (SliceHom a b) (Σ[ h ∈ C [ S-ob a , S-ob b ] ] h ⋆⟨ C ⟩ S-arr b ≡ S-arr a)
SliceHom-Σ-Iso .fun (slicehom h c) = h , c
SliceHom-Σ-Iso .inv (h , c)        = slicehom h c
SliceHom-Σ-Iso .sec _              = refl
SliceHom-Σ-Iso .ret _              = refl

SliceCatStr : CategoryStr (ℓ-max ℓ ℓ') ℓ'
SliceCatStr .ob       = SliceOb
SliceCatStr .Hom[_,_] = SliceHom
SliceCatStr .id       = slicehom (C .str .id) (C .isCat .⋆IdL _)
SliceCatStr ._⋆_ {sliceob j} {sliceob k} {sliceob l} (slicehom f p) (slicehom g p') =
  slicehom
    (f ⋆⟨ C ⟩ g)
    ( (f ⋆⟨ C ⟩ g) ⋆⟨ C ⟩ l
    ≡⟨ C .isCat .⋆Assoc _ _ _ ⟩
      f ⋆⟨ C ⟩ (g ⋆⟨ C ⟩ l)
    ≡⟨ cong (λ v → f ⋆⟨ C ⟩ v) p' ⟩
      f ⋆⟨ C ⟩ k
    ≡⟨ p ⟩
      j
    ∎)

opaque
  isCategorySliceCat : isCategory SliceCatStr
  isCategorySliceCat .⋆IdL _       = SliceHom-≡-intro' (C .isCat .⋆IdL _)
  isCategorySliceCat .⋆IdR _       = SliceHom-≡-intro' (C .isCat .⋆IdR _)
  isCategorySliceCat .⋆Assoc _ _ _ = SliceHom-≡-intro' (C .isCat .⋆Assoc _ _ _)
  isCategorySliceCat .isSetHom     =
    isSetRetract (SliceHom-Σ-Iso .fun) (SliceHom-Σ-Iso .inv) (SliceHom-Σ-Iso .ret)
      (isSetΣSndProp (C .isCat .isSetHom) (λ _ → C .isCat .isSetHom _ _))

SliceCat : Category (ℓ-max ℓ ℓ') ℓ'
SliceCat = category SliceCatStr isCategorySliceCat
