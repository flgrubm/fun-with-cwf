module ACwF.Instances.TarskiPresheaf.Empty where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥ using (⊥)
open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.Functors.Constant
open import CategoryTheory.NaturalTransformation
open import TarskiUniverse.Base
open import TarskiUniverse.Properties
open import Utils.TarskiPresheaf
open import ACwF.Base
open import ACwF.Empty
open import ACwF.Instances.TarskiPresheaf.Base

open Category
open CategoryStr
open isCategory
open Functor
open FunctorStr
open isFunctor
open NatTrans
open isNatTrans

module _ {ℓob ℓhom ℓU ℓEl : Level} (C : Category ℓob ℓhom) {U : Type ℓU} (Univ : TarskiUniverse ℓEl U)  where
  open TarskiUniverse Univ
  open Algebraic (PRESHEAFU C TU)
  open CwF (Psh-CwF C Univ)

  module _ (hasEmptyTU : hasEmpty TU) where
    open hasEmpty hasEmptyTU

    private
      ⊥T : {Γ : Ctx} → Ty Γ
      ⊥T = Constant _ _ Empty

      -- terms over a context extended by ⊥: there is one of every type...
      absurdTm : {Γ : Ctx} (A : Ty (Γ ▹ ⊥T)) → Tm (Γ ▹ ⊥T) A
      absurdTm _ .N-ob (_ , x) _  = ⊥.rec (EmptyIso .Iso.fun (sndSigma x))
      absurdTm _ .isNat .N-hom {_ , x} _ = ⊥.rec (EmptyIso .Iso.fun (sndSigma x))

      -- ... and any two are equal
      absurdTm≡ : {Γ : Ctx} {A : Ty (Γ ▹ ⊥T)} (M N : Tm (Γ ▹ ⊥T) A) → M ≡ N
      absurdTm≡ M N = makeNatTransPath (funExt λ (_ , x) → ⊥.rec (EmptyIso .Iso.fun (sndSigma x)))

    Psh-⊥-structure : ⊥-Structure (Psh-CwF C Univ)
    Psh-⊥-structure .⊥-Structure.⊥Ty            = ⊥T
    Psh-⊥-structure .⊥-Structure.⊥[]Ty σ        = Functor≡ (λ _ → refl) (λ _ → refl)
    Psh-⊥-structure .⊥-Structure.q⊥ _           = absurdTm _
    Psh-⊥-structure .⊥-Structure.q⊥≡q _         =
      Functor≡ (λ _ → refl) (λ _ → refl) , isProp→PathP (λ _ → absurdTm≡) _ _
    Psh-⊥-structure .⊥-Structure.⊥-elim         = absurdTm
    Psh-⊥-structure .⊥-Structure.⊥-elim[]Tm _ _ = absurdTm≡ _ _
