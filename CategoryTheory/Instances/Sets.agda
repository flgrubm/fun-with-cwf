-- The category of sets
module CategoryTheory.Instances.Sets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import CategoryTheory.Category

open CategoryStr
open isCategory

module _ (ℓ : Level) where
  SETStr : CategoryStr (ℓ-suc ℓ) ℓ
  SETStr .ob           = hSet ℓ
  SETStr .Hom[_,_] A B = A .fst → B .fst
  SETStr .id x         = x
  SETStr ._⋆_ f g x    = g (f x)

  opaque
    isCategorySET : isCategory SETStr
    isCategorySET .⋆IdL f             = refl
    isCategorySET .⋆IdR f             = refl
    isCategorySET .⋆Assoc f g h       = refl
    isCategorySET .isSetHom {y = B}   = isSetΠ λ _ → B .snd

  SET : Category (ℓ-suc ℓ) ℓ
  SET = category SETStr isCategorySET
