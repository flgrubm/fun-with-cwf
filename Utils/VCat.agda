module Utils.VCat where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import CategoryTheory.Category
open import Cubical.Data.IterativeSets.Base renaming (V⁰ to V ; El⁰ to El ; isSetEl⁰ to isSetEl)

open Category
open CategoryStr
open isCategory

module _ (ℓ : Level) where
  VCat : Category (ℓ-suc ℓ) ℓ
  VCat .str .ob       = V
  VCat .str .Hom[_,_] = λ Δ Γ → El Δ → El Γ
  VCat .str .id       = λ x → x
  VCat .str ._⋆_      = λ f g x → g (f x)
  VCat .isCat .⋆IdL     = λ _ → refl
  VCat .isCat .⋆IdR     = λ _ → refl
  VCat .isCat .⋆Assoc   = λ _ _ _ → refl
  VCat .isCat .isSetHom {y = y} = isSet→ (isSetEl y)
