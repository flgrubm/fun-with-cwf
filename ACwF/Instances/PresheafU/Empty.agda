module ACwF.Instances.PresheafU.Empty where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Functors.Constant
open import Cubical.Categories.NaturalTransformation
open import SetUniverse.Base
open import SetUniverse.Properties
open import Utils.PresheafU
open import ACwF.Base
open import ACwF.Empty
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

  module _ (has⊥U : has⊥ U) where
    open has⊥ has⊥U

    private
      ⊥T : {Γ : Ctx} → Ty Γ
      ⊥T = Constant _ _ Empty

      -- terms over a context extended by ⊥: there is one of every type...
      absurdTm : {Γ : Ctx} (A : Ty (Γ ▹ ⊥T)) → Tm (Γ ▹ ⊥T) A
      absurdTm _ .N-ob (_ , x) _  = ⊥.rec (EmptyIso .Iso.fun (sndSigma x))
      absurdTm _ .N-hom {_ , x} _ = ⊥.rec (EmptyIso .Iso.fun (sndSigma x))

      -- ... and any two are equal
      absurdTm≡ : {Γ : Ctx} {A : Ty (Γ ▹ ⊥T)} (M N : Tm (Γ ▹ ⊥T) A) → M ≡ N
      absurdTm≡ M N = makeNatTransPath (funExt λ (_ , x) → ⊥.rec (EmptyIso .Iso.fun (sndSigma x)))

    Psh-⊥-structure : ⊥-Structure (Psh-CwF C U hasUnitU hasΣU)
    Psh-⊥-structure .⊥-Structure.⊥Ty            = ⊥T
    Psh-⊥-structure .⊥-Structure.⊥[]Ty σ        = Functor≡ (λ _ → refl) (λ _ → refl)
    Psh-⊥-structure .⊥-Structure.q⊥ _           = absurdTm _
    Psh-⊥-structure .⊥-Structure.q⊥≡q _         =
      Functor≡ (λ _ → refl) (λ _ → refl) , isProp→PathP (λ _ → absurdTm≡) _ _
    Psh-⊥-structure .⊥-Structure.⊥-elim         = absurdTm
    Psh-⊥-structure .⊥-Structure.⊥-elim[]Tm _ _ = absurdTm≡ _ _
