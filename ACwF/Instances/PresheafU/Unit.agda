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

module _ {ℓob ℓhom ℓU ℓEl : Level} (C : Category ℓob ℓhom) {Code : Type ℓU} (U : SetUniverse ℓEl Code) (hasUnitU : hasUnit U) (hasΣU : hasΣ U) where
  open SetUniverse U
  open hasUnit hasUnitU
  open hasΣ hasΣU
  open Algebraic (PRESHEAFU C U)
  open CwF (Psh-CwF C U hasUnitU hasΣU)

  Psh-Unit-structure : Unit-Structure (Psh-CwF C U hasUnitU hasΣU)
  Psh-Unit-structure .Unit-Structure.UnitTy                         = Psh-UnitType C U hasUnitU hasΣU
  Psh-Unit-structure .Unit-Structure.Unit[]Ty _                     = Functor≡ (λ _ → refl) (λ _ → refl)
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.fun _           = tt
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.inv _ .N-ob _ _ = isContrElUnit .fst
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.inv _ .N-hom _  = refl
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.sec _           = refl
  Psh-Unit-structure .Unit-Structure.UnitTmIso .Iso.ret a           =
    makeNatTransPath (funExt λ _ → funExt λ x → isContrElUnit .snd (a .N-ob _ x))
  Psh-Unit-structure .Unit-Structure.unit[]Tm _                    =
    Functor≡ (λ _ → refl) (λ _ → refl) , makeNatTransPathP refl _ refl
