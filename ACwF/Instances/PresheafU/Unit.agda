module ACwF.Instances.PresheafU.Unit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import SetUniverse.Base
open import SetUniverse.Properties
open import Utils.PresheafU
open import ACwF.Base
open import ACwF.Unit
open import ACwF.Instances.PresheafU.Base

open Category
open Functor
open NatTrans

module _ {ℓob ℓhom ℓU ℓEl : Level} (C : Category ℓob ℓhom) {U : Type ℓU} (𝒰 : SetUniverse ℓEl U) (hasUnit𝒰 : hasUnit 𝒰) (hasΣ𝒰 : hasΣ 𝒰) where
  open SetUniverse 𝒰
  open hasUnit hasUnit𝒰
  open hasΣ hasΣ𝒰
  open Algebraic (PRESHEAFU C 𝒰)
  open CwF (Psh-CwF C 𝒰 hasUnit𝒰 hasΣ𝒰)

  Psh-Unit-structure : Unit-Structure (Psh-CwF C 𝒰 hasUnit𝒰 hasΣ𝒰)
  Psh-Unit-structure .Unit-Structure.UnitTy                         = Psh-UnitType C 𝒰 hasUnit𝒰 hasΣ𝒰
  Psh-Unit-structure .Unit-Structure.Unit[]Ty _                     = Functor≡ (λ _ → refl) (λ _ → refl)
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.fun _           = tt
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.inv _ .N-ob _ _ = isContrElUnit .fst
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.inv _ .N-hom _  = refl
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.sec _           = refl
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.ret a           =
    makeNatTransPath (funExt λ _ → funExt λ x → isContrElUnit .snd (a .N-ob _ x))
  Psh-Unit-structure .Unit-Structure.unit[]Tm _                    =
    Functor≡ (λ _ → refl) (λ _ → refl) , makeNatTransPathP refl _ refl
