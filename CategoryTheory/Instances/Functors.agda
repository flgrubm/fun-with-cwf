-- The category of functors and natural transformations
module CategoryTheory.Instances.Functors where

open import Cubical.Foundations.Prelude

open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.NaturalTransformation

open CategoryStr
open isCategory
open Category
open NatTrans

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

module _ (C : Category ℓC ℓC') (D : Category ℓD ℓD') where

  FUNCTORStr : CategoryStr (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) (ℓ-max (ℓ-max ℓC ℓC') ℓD')
  FUNCTORStr .ob       = Functor C D
  FUNCTORStr .Hom[_,_] = NatTrans
  FUNCTORStr .id {F}   = idTrans F
  FUNCTORStr ._⋆_      = seqTrans

  opaque
    isCategoryFUNCTOR : isCategory FUNCTORStr
    isCategoryFUNCTOR .⋆IdL α       = makeNatTransPath (funExt λ x → D .isCat .⋆IdL (α .N-ob x))
    isCategoryFUNCTOR .⋆IdR α       = makeNatTransPath (funExt λ x → D .isCat .⋆IdR (α .N-ob x))
    isCategoryFUNCTOR .⋆Assoc α β γ =
      makeNatTransPath (funExt λ x → D .isCat .⋆Assoc (α .N-ob x) (β .N-ob x) (γ .N-ob x))
    isCategoryFUNCTOR .isSetHom     = isSetNatTrans

  FUNCTOR : Category (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) (ℓ-max (ℓ-max ℓC ℓC') ℓD')
  FUNCTOR = category FUNCTORStr isCategoryFUNCTOR
