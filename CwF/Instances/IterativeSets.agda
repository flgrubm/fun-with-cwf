{-# OPTIONS --lossy-unification #-}
module CwF.Instances.IterativeSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism

open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Data.Nat using (ℕ ; zero ; suc)

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Sigma
open import CwF.Pi
open import CwF.Eq
open import CwF.Id
open import CwF.EqToId
open import CwF.Nat
open import CwF.Unit
open import CwF.Bool
open import CwF.Empty
open import CwF.Models

open import Cubical.Data.IterativeSets.Base renaming (V⁰ to V ; El⁰ to El ; isSetEl⁰ to isSetEl)
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Identity
open import Cubical.Data.IterativeSets.Nat
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Bool

open import Utils.VCat -- TODO: upstream?

open import CwF.Instances.SetUniverse
open import SetUniverse.Properties using (UCat)
open import SetUniverse.Instances.IterativeSets

open Category hiding (_∘_)
open Algebraic
open Iso
open Σ-Structure
open Π-Structure
open Eq-Structure

private
  variable
    ℓ : Level

VCwF : CwF (VCat _) (ℓ-suc ℓ) ℓ
VCwF .CwF.⟨⟩                 = unit⁰ , λ _ → (λ _ → lift tt) , λ _ _ _ → lift tt
VCwF .CwF.Ty Γ               = El Γ → V
VCwF .CwF.isSetTy Γ          = isSet→ isSetV⁰
VCwF .CwF._[_]Ty A σ x       = A (σ x)
VCwF .CwF.[id]Ty _           = refl
VCwF .CwF.[][]Ty _ _ _       = refl
VCwF .CwF.Tm Γ A             = (x : El Γ) → El (A x)
VCwF .CwF.isSetTm Γ A        = isSetΠ (λ _ → isSetEl _)
VCwF .CwF._[_]Tm a σ x       = a (σ x)
VCwF .CwF.[id]Tm _           = refl , refl
VCwF .CwF.[][]Tm _ _ _       = refl , refl
VCwF .CwF._▹_                = Σ⁰
VCwF .CwF.p                  = fst
VCwF .CwF.q                  = snd
VCwF .CwF._⁺ σ (x , _) .fst  = σ x
VCwF .CwF._⁺ _ (_ , y) .snd  = y
VCwF .CwF.⟨_⟩ _ x .fst       = x
VCwF .CwF.⟨_⟩ a x .snd       = a x
VCwF .CwF.⟨⟩∘ a σ            = refl
VCwF .CwF.p⁺∘⟨q⟩≡id          = refl
VCwF .CwF.∘⁺ σ' σ            = refl
VCwF .CwF.id⁺                = refl
VCwF .CwF.p∘⁺ σ              = refl
VCwF .CwF.q[⁺]Tm σ           = refl , refl
VCwF .CwF.p∘⟨⟩≡id a          = refl
VCwF .CwF.q[⟨⟩]Tm a          = refl , refl
VCwF .CwF.⟪_,_⟫ σ a x        = σ x , a x
VCwF .CwF.⟪⟫≡⁺∘⟨⟩ σ a        = refl

private
  -- the operations and derived laws of VCwF, at any level
  open module VCwFOps {ℓ : Level} = CwF (VCwF {ℓ})

V-Σ-Structure : Σ-Structure (VCwF {ℓ})
V-Σ-Structure .ΣTy A B x          = Σ⁰ (A x) (λ y → B (x , y))
V-Σ-Structure .Σ[]Ty A B σ        = refl
V-Σ-Structure .ΣTmIso A B         = Σ-Π-Iso
V-Σ-Structure .pair[]Tm a _ σ pb' = refl , λ i x → a (σ x) , ≡Tm→≡ pb' i x

V-Π-Structure : Π-Structure (VCwF {ℓ})
V-Π-Structure .ΠTy {Γ = Γ} A B x = Π⁰ (A x) λ y → B (x , y)
V-Π-Structure .Π[]Ty _ _ _       = refl
V-Π-Structure .ΠTmIso _ _        = invIso curryIso
V-Π-Structure .lam[]Tm _ _       = refl , refl

V-Eq-Structure : Eq-Structure (VCwF {ℓ})
V-Eq-Structure .EqTy A a b x    = Id⁰ (A x) (a x) (b x)
V-Eq-Structure .Eq[]Ty _ _ _ _  = refl
V-Eq-Structure .EqTmIso _ _ _   = funExtIso
V-Eq-Structure .eqIntro[]Tm _ _ = refl , refl

V-Id-Structure : Id-Structure (VCwF {ℓ})
V-Id-Structure = Eq→Id V-Eq-Structure

V-⊥-Structure : ⊥-Structure (VCwF {ℓ})
V-⊥-Structure .⊥-Structure.⊥Ty _   = empty⁰
V-⊥-Structure .⊥-Structure.⊥[]Ty _ = refl
V-⊥-Structure .⊥-Structure.q⊥ _    = q
V-⊥-Structure .⊥-Structure.q⊥≡q _  = refl , refl
V-⊥-Structure .⊥-Structure.⊥-elim A (_ , lift ())
V-⊥-Structure .⊥-Structure.⊥-elim[]Tm A σ i (_ , lift ())

V-Unit-Structure : Unit-Structure (VCwF {ℓ})
V-Unit-Structure .Unit-Structure.UnitTy _               = unit⁰
V-Unit-Structure .Unit-Structure.Unit[]Ty _             = refl
V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.fun _   = tt
V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.inv _ _ = tt*
V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.sec tt  = refl
V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.ret _   = funExt (λ _ → refl)
V-Unit-Structure .Unit-Structure.unit[]Tm σ             = refl , refl

V-Bool-Structure : Bool-Structure (VCwF {ℓ})
V-Bool-Structure .Bool-Structure.BoolTy _                                    = bool⁰
V-Bool-Structure .Bool-Structure.Bool[]Ty _                                  = refl
V-Bool-Structure .Bool-Structure.Btrue _                                     = true*
V-Bool-Structure .Bool-Structure.Bfalse _                                    = false*
V-Bool-Structure .Bool-Structure.Btrue[]Tm _                                 = refl , refl
V-Bool-Structure .Bool-Structure.Bfalse[]Tm _                                = refl , refl
V-Bool-Structure .Bool-Structure.qBool _                                     = q
V-Bool-Structure .Bool-Structure.qBool≡q _                                   = refl , refl
V-Bool-Structure .Bool-Structure.Bool-elim _ (at , _) (x , lift true)        = at x
V-Bool-Structure .Bool-Structure.Bool-elim _ (_ , af) (x , lift false)       = af x
V-Bool-Structure .Bool-Structure.Bool-elimβ _ _                              = refl
V-Bool-Structure .Bool-Structure.Bool-elim[]Tm _ _ _ pt _ i (x , lift true)  = ≡Tm→≡ pt i x
V-Bool-Structure .Bool-Structure.Bool-elim[]Tm _ _ _ _ pf i (x , lift false) = ≡Tm→≡ pf i x

private
  V-Nat-elim : ∀ {Γ : V {ℓ}} A
             → Tm Γ (A [ ⟨ (λ _ → lift zero) ⟩ ]Ty)
             → Tm (Γ ▹ (λ _ → ℕ⁰) ▹ A) (A [ (λ ((x , lift n) , _) → x , lift (suc n)) ]Ty)
             → Tm (Γ ▹ (λ _ → ℕ⁰)) A
  V-Nat-elim _ Az _  (x , lift zero)    = Az x
  V-Nat-elim A Az As (x , lift (suc n)) = As ((x , lift n) , V-Nat-elim A Az As (x , lift n))

  -- substituting into the eliminator substitutes into its cases
  V-Nat-elim[] : ∀ {Γ Δ : V {ℓ}} A Az As (σ : El Δ → El Γ)
                 {Az' : Tm Δ (λ x → A (σ x , lift zero))} (pz : (λ x → Az (σ x)) ≡ Az')
                 {As' : Tm (Δ ▹ (λ _ → ℕ⁰) ▹ (λ (x , n) → A (σ x , n)))
                           (λ ((x , lift n) , _) → A (σ x , lift (suc n)))}
                 (ps : (λ ((x , n) , a) → As ((σ x , n) , a)) ≡ As')
                 (s : El (Σ⁰ Δ (λ _ → ℕ⁰)))
               → V-Nat-elim {Γ = Γ} A Az As (σ (s .fst) , s .snd) ≡ V-Nat-elim (λ (x , n) → A (σ x , n)) Az' As' s
  V-Nat-elim[] _ _ _ _ pz _ (x , lift zero) i       = pz i x
  V-Nat-elim[] A Az As σ pz ps (x , lift (suc n)) i =
    ps i ((x , lift n) , V-Nat-elim[] A Az As σ pz ps (x , lift n) i)

V-Nat-Structure : Nat-Structure (VCwF {ℓ})
V-Nat-Structure .Nat-Structure.NatTy _             = ℕ⁰
V-Nat-Structure .Nat-Structure.Nat[]Ty _           = refl
V-Nat-Structure .Nat-Structure.Nzero _             = lift zero
V-Nat-Structure .Nat-Structure.Nzero[]Tm _         = refl , refl
V-Nat-Structure .Nat-Structure.qNat _              = q
V-Nat-Structure .Nat-Structure.qNat≡q _            = refl , refl
V-Nat-Structure .Nat-Structure.Nsuc (_ , lift n)   = lift (suc n)
V-Nat-Structure .Nat-Structure.Nsuc[]Tm _          = refl , refl
V-Nat-Structure .Nat-Structure.Nat-elim            = V-Nat-elim
V-Nat-Structure .Nat-Structure.Nat-elimβ-z _ _ _   = refl
V-Nat-Structure .Nat-Structure.Nat-elimβ-s _ _ _ _ = refl , refl
V-Nat-Structure .Nat-Structure.Nat-elim[]Tm A Az As σ pz ps =
  funExt (V-Nat-elim[] A Az As σ (≡Tm→≡ pz) (≡Tm→≡ ps))

-- Now package everything up
V-Model : (fs : TypeFormers) → Model (VCat ℓ) fs (ℓ-suc ℓ) ℓ
V-Model fs .Model.cwf             = VCwF
V-Model fs .Model.str Π-types   _ = V-Π-Structure
V-Model fs .Model.str Σ-types   _ = V-Σ-Structure
V-Model fs .Model.str ⊥-type    _ = V-⊥-Structure
V-Model fs .Model.str Unit-type _ = V-Unit-Structure
V-Model fs .Model.str Bool-type _ = V-Bool-Structure
V-Model fs .Model.str Nat-type  _ = V-Nat-Structure
V-Model fs .Model.str Eq-types  _ = V-Eq-Structure
V-Model fs .Model.str Id-types  _ = V-Id-Structure

-- | The same model through the set universe of iterative sets
--
-- The iterative sets form a set universe with all the structures, so the
-- general construction of CwF.Instances.SetUniverse applies to them as well.
-- The laws hold by refl for the direct construction above, which is why it
-- is the one to use; this one is for comparison.

VU-Cat : (ℓ : Level) → Category (ℓ-suc ℓ) ℓ
VU-Cat ℓ = UCat (SetUniverseV ℓ)

VU-CwF : CwF (VU-Cat ℓ) (ℓ-suc ℓ) ℓ
VU-CwF {ℓ} = UCwF (SetUniverseV ℓ) (hasUnitV ℓ) (hasΣV ℓ)

VU-Model : (fs : TypeFormers) → Model (VU-Cat ℓ) fs (ℓ-suc ℓ) ℓ
VU-Model {ℓ} fs =
  U-Model (SetUniverseV ℓ) (hasUnitV ℓ) (hasΣV ℓ) fs
    (λ f _ → supportsAll (SetUniverseV ℓ) (hasUnitV ℓ) (hasΣV ℓ)
               (hasΠV ℓ) (hasEqV ℓ) (has⊥V ℓ) (hasBoolV ℓ) (hasℕV ℓ) f)

