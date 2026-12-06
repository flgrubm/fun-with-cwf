module ACwF.Instances.PresheafU.Eq where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import SetUniverse.Base
open import SetUniverse.Properties
open import Utils.PresheafU
open import ACwF.Base
open import ACwF.Eq
open import ACwF.Instances.PresheafU.Base

open Category
open Functor
open NatTrans

module _ {ℓob ℓhom ℓU ℓEl : Level} (C : Category ℓob ℓhom) {Code : Type ℓU} (U : SetUniverse ℓEl Code) (hasUnitU : hasUnit U) (hasΣU : hasΣ U)  where
  open SetUniverse U
  open hasUnit hasUnitU
  open hasΣ hasΣU
  open Algebraic (PRESHEAFU C U)
  open CwF (Psh-CwF C U hasUnitU hasΣU)

  module _ (hasEqU : hasEq U) where
    open hasEq hasEqU
    private
      ttU = isContrElUnit .fst
      isPropElEq : ∀ A a b → isProp (El (Eq A a b))
      isPropElEq A a b = isOfHLevelRetractFromIso 1 (EqIso A a b) (isSetEl A a b)

    Psh-EqTy : {Γ : Ctx} (A : Ty Γ) → Tm Γ A → Tm Γ A → Ty Γ
    Psh-EqTy A a b .F-ob ρ    = Eq (A .F-ob ρ) (a .N-ob ρ ttU) (b .N-ob ρ ttU)
    Psh-EqTy A a b .F-hom f e = eqIntro
      (funExt⁻ (a .N-hom f) ttU
      ∙∙ cong (A .F-hom f) (eqElim e)
      ∙∙ sym (funExt⁻ (b .N-hom f) ttU))
    Psh-EqTy A a b .F-id      = funExt λ _ → isPropElEq _ _ _ _ _
    Psh-EqTy A a b .F-seq _ _ = funExt λ _ → isPropElEq _ _ _ _ _

    Psh-Eq-structure : Eq-Structure (Psh-CwF C U hasUnitU hasΣU)
    Psh-Eq-structure .Eq-Structure.EqTy                               = Psh-EqTy
    Psh-Eq-structure .Eq-Structure.Eq[]Ty _ _ _ _                     = Functor≡ (λ _ → refl) (λ _ → refl)
    Psh-Eq-structure .Eq-Structure.EqTmIso A a b .Iso.fun M           = makeNatTransPath (funExt λ ρ → funExt λ u →
      cong (a .N-ob ρ) (sym (isContrElUnit .snd u))
      ∙∙ eqElim (M .N-ob ρ ttU)
      ∙∙ cong (b .N-ob ρ) (isContrElUnit .snd u))
    Psh-Eq-structure .Eq-Structure.EqTmIso A a b .Iso.inv p .N-ob ρ _ = eqIntro (λ i → p i .N-ob ρ ttU)
    Psh-Eq-structure .Eq-Structure.EqTmIso A a b .Iso.inv p .N-hom _  = funExt λ _ → isPropElEq _ _ _ _ _
    Psh-Eq-structure .Eq-Structure.EqTmIso A a b .Iso.sec _           = isSetNatTrans _ _ _ _
    Psh-Eq-structure .Eq-Structure.EqTmIso A a b .Iso.ret _           =
      makeNatTransPath (funExt λ _ → funExt λ _ → isPropElEq _ _ _ _ _)
    Psh-Eq-structure .Eq-Structure.eqIntro[]Tm _ _                    =
      Functor≡ (λ _ → refl) (λ _ → refl) ,
      makeNatTransPathP refl _ (funExt λ _ → funExt λ _ → isPropElEq _ _ _ _ _)
