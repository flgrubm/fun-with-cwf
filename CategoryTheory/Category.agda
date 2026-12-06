{-
  Categories with hom-sets, split into

    CategoryStr   the data: objects, morphisms, identities, composition
    isCategory    the laws, for some data
    Category      a CategoryStr with a proof of isCategory

  All records have no-eta-equality, and the instances of isCategory in this
  library are opaque.
-}
module CategoryTheory.Category where

open import Cubical.Foundations.Prelude

private
  variable
    ℓ ℓ' : Level

record CategoryStr (ℓ ℓ' : Level) : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
  no-eta-equality
  field
    ob       : Type ℓ
    Hom[_,_] : ob → ob → Type ℓ'
    id       : ∀ {x} → Hom[ x , x ]
    _⋆_      : ∀ {x y z} (f : Hom[ x , y ]) (g : Hom[ y , z ]) → Hom[ x , z ]

  -- composition: alternative to diagrammatic order
  _∘_ : ∀ {x y z} (g : Hom[ y , z ]) (f : Hom[ x , y ]) → Hom[ x , z ]
  g ∘ f = f ⋆ g

  ⟨_⟩⋆⟨_⟩ : {x y z : ob} {f f' : Hom[ x , y ]} {g g' : Hom[ y , z ]}
          → f ≡ f' → g ≡ g' → f ⋆ g ≡ f' ⋆ g'
  ⟨ ≡f ⟩⋆⟨ ≡g ⟩ = cong₂ _⋆_ ≡f ≡g

  ⟨_⟩⋆⟨⟩ : {x y z : ob} {f f' : Hom[ x , y ]} {g : Hom[ y , z ]}
         → f ≡ f' → f ⋆ g ≡ f' ⋆ g
  ⟨ ≡f ⟩⋆⟨⟩ = cong (_⋆ _) ≡f

  ⟨⟩⋆⟨_⟩ : {x y z : ob} {f : Hom[ x , y ]} {g g' : Hom[ y , z ]}
         → g ≡ g' → f ⋆ g ≡ f ⋆ g'
  ⟨⟩⋆⟨ ≡g ⟩ = cong (_ ⋆_) ≡g

  infixr 9 _⋆_
  infixr 9 _∘_

record isCategory (C : CategoryStr ℓ ℓ') : Type (ℓ-max ℓ ℓ') where
  no-eta-equality
  open CategoryStr C
  field
    ⋆IdL     : ∀ {x y} (f : Hom[ x , y ]) → id ⋆ f ≡ f
    ⋆IdR     : ∀ {x y} (f : Hom[ x , y ]) → f ⋆ id ≡ f
    ⋆Assoc   : ∀ {x y z w} (f : Hom[ x , y ]) (g : Hom[ y , z ]) (h : Hom[ z , w ])
             → (f ⋆ g) ⋆ h ≡ f ⋆ (g ⋆ h)
    isSetHom : ∀ {x y} → isSet Hom[ x , y ]

record Category (ℓ ℓ' : Level) : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
  no-eta-equality
  constructor category
  field
    str   : CategoryStr ℓ ℓ'
    isCat : isCategory str

open CategoryStr
open isCategory
open Category

-- Notation, for categories
_[_,_] : (C : Category ℓ ℓ') (x y : C .str .ob) → Type ℓ'
C [ x , y ] = C .str .Hom[_,_] x y

seq' : (C : Category ℓ ℓ') {x y z : C .str .ob} (f : C [ x , y ]) (g : C [ y , z ]) → C [ x , z ]
seq' C = C .str ._⋆_

infixl 15 seq'
syntax seq' C f g = f ⋆⟨ C ⟩ g

comp' : (C : Category ℓ ℓ') {x y z : C .str .ob} (g : C [ y , z ]) (f : C [ x , y ]) → C [ x , z ]
comp' C g f = C .str ._⋆_ f g

infixr 16 comp'
syntax comp' C g f = g ∘⟨ C ⟩ f

-- Opposite category.  The laws are those of C, so nothing is hidden.
_^op : Category ℓ ℓ' → Category ℓ ℓ'
(C ^op) .str .ob             = C .str .ob
(C ^op) .str .Hom[_,_] x y   = C .str .Hom[_,_] y x
(C ^op) .str .id             = C .str .id
(C ^op) .str ._⋆_ f g        = C .str ._⋆_ g f
(C ^op) .isCat .⋆IdL         = C .isCat .⋆IdR
(C ^op) .isCat .⋆IdR         = C .isCat .⋆IdL
(C ^op) .isCat .⋆Assoc f g h = sym (C .isCat .⋆Assoc h g f)
(C ^op) .isCat .isSetHom     = C .isCat .isSetHom
