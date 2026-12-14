{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.IterativeSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Data.Nat using (ℕ ; zero ; suc)

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Sigma
open import ACwF.Pi
open import ACwF.Eq
open import ACwF.Id
open import ACwF.Nat
open import ACwF.Unit
open import ACwF.Bool
open import ACwF.Empty
open import ACwF.Models

open import Cubical.Data.IterativeSets.Base renaming (V⁰ to V ; El⁰ to El ; isSetEl⁰ to isSetEl)
open import Utils.VCat
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Identity
open import Cubical.Data.IterativeSets.Nat
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Bool

open Category hiding (_∘_)

module _ {ℓ : Level} where

  open Algebraic
  open CwF
  open Iso

  VCwF : CwF (VCat _) (ℓ-suc ℓ) ℓ
  VCwF .⟨⟩                 = unit⁰ , λ _ → (λ _ → lift tt) , λ _ _ _ → lift tt
  VCwF .Ty Γ               = El Γ → V {ℓ}
  VCwF .isSetTy Γ          = isSet→ isSetV⁰
  VCwF ._[_]Ty A σ x       = A (σ x)
  VCwF .[id]Ty _           = refl
  VCwF .[][]Ty _ _ _       = refl
  VCwF .Tm Γ A             = (x : El Γ) → El (A x)
  VCwF .isSetTm Γ A        = isSetΠ (λ _ → isSetEl _)
  VCwF ._[_]Tm a σ x       = a (σ x)
  VCwF .[id]Tm _           = refl , refl
  VCwF .[][]Tm _ _ _       = refl , refl
  VCwF ._▹_                = Σ⁰
  VCwF .p                  = fst
  VCwF .q                  = snd
  VCwF ._⁺ σ (x , _) .fst  = σ x
  VCwF ._⁺ _ (_ , y) .snd  = y
  VCwF .⟨_⟩ _ x .fst       = x
  VCwF .⟨_⟩ a x .snd       = a x
  VCwF .⟨⟩∘ a σ            = refl
  VCwF .p⁺∘⟨q⟩≡id          = refl
  VCwF .∘⁺ σ' σ            = refl
  VCwF .id⁺                = refl
  VCwF .p∘⁺ σ              = refl
  VCwF .q[⁺]Tm σ           = refl , refl
  VCwF .p∘⟨⟩≡id a          = refl
  VCwF .q[⟨⟩]Tm a          = refl , refl
  VCwF .⟪_,_⟫ σ a x        = σ x , a x
  VCwF .⟪⟫≡⁺∘⟨⟩ σ a        = refl

module _ {ℓHom : Level} where

  open Algebraic
  open CwF {ℓHom = ℓHom} VCwF

  open Σ-Structure

  V-Σ-Structure : Σ-Structure {ℓHom = ℓHom} VCwF
  V-Σ-Structure .ΣTy A B x              = Σ⁰ (A x) (λ y → B (x , y))
  V-Σ-Structure .Σ[]Ty A B σ            = refl
  V-Σ-Structure .ΣTmIso A B             = Σ-Π-Iso
  V-Σ-Structure .pair[]Tm a _ σ pb' =
    refl , λ i x → a (σ x) , ≡Tm→≡ pb' i x

module _ {ℓHom : Level} where

  open Algebraic
  open CwF {ℓHom = ℓHom} VCwF

  open Π-Structure

  V-Π-Structure : Π-Structure {ℓHom = ℓHom} VCwF
  V-Π-Structure .ΠTy {Γ = Γ} A B x = Π⁰ (A x) λ y → B (x , y)
  V-Π-Structure .Π[]Ty _ _ _       = refl
  V-Π-Structure .ΠTmIso _ _        = invIso curryIso
  V-Π-Structure .lam[]Tm _ _       = refl , refl

module _ {ℓHom : Level} where

  open Algebraic
  open CwF {ℓHom = ℓHom} VCwF

  open Eq-Structure

  V-Eq-Structure : Eq-Structure {ℓHom = ℓHom} VCwF
  V-Eq-Structure .EqTy A a b x           = Id⁰ (A x) (a x) (b x)
  V-Eq-Structure .Eq[]Ty _ _ _ _         = refl
  V-Eq-Structure .EqTmIso _ _ _          = funExtIso
  V-Eq-Structure .eqIntro[]Tm _ _        = refl , refl

  open Id-Structure

  -- elements of `Id⁰` are paths, so `reflId` is `refl` and the eliminator is `J`
  V-Id-Structure : Id-Structure {ℓHom = ℓHom} VCwF
  V-Id-Structure .IdTy A a b x                            = Id⁰ (A x) (a x) (b x)
  V-Id-Structure .Id[]Ty _ _ _ _                          = refl
  V-Id-Structure .reflId _ _                              = refl
  V-Id-Structure .reflId[]Tm _ _                          = refl , refl
  V-Id-Structure .reflId' _ _                             = refl
  V-Id-Structure .reflId≡reflId' _                        = refl , refl
  V-Id-Structure .qId _ _                                 = q
  V-Id-Structure .qId≡q _ _                               = refl , refl
  V-Id-Structure .Id-elim a P d ((x , y) , e)             = J (λ y e → El (P ((x , y) , e))) (d x) e
  V-Id-Structure .Id-elimβ a P d                          = funExt λ x → JRefl (λ y e → El (P ((x , y) , e))) (d x)
  V-Id-Structure .Id-elim[]Tm a P d σ dd' i ((x , y) , e) = J (λ y e → El (P ((σ x , y) , e))) (≡Tm→≡ dd' i x) e

  V-⊥-Structure : ⊥-Structure {ℓHom = ℓHom} VCwF
  V-⊥-Structure .⊥-Structure.⊥Ty _     = empty⁰
  V-⊥-Structure .⊥-Structure.⊥[]Ty _   = refl
  V-⊥-Structure .⊥-Structure.q⊥ _      = q
  V-⊥-Structure .⊥-Structure.q⊥≡q _    = refl , refl
  V-⊥-Structure .⊥-Structure.⊥-elim A (_ , lift ())
  V-⊥-Structure .⊥-Structure.⊥-elim[]Tm A σ i (_ , lift ())

  V-Unit-Structure : Unit-Structure {ℓHom = ℓHom} VCwF
  V-Unit-Structure .Unit-Structure.UnitTy _               = unit⁰
  V-Unit-Structure .Unit-Structure.Unit[]Ty _             = refl
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.fun _   = tt
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.inv _ _ = tt*
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.sec tt  = refl
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.ret _   = funExt (λ _ → refl)
  V-Unit-Structure .Unit-Structure.unit[]Tm σ             = refl , refl

  private
    V-Bool-elim : ∀ {Γ} A
      → Tm Γ (A [ ⟨ (λ _ → true*) ⟩ ]Ty) × Tm Γ (A [ ⟨ (λ _ → false*) ⟩ ]Ty)
      → Tm (Γ ▹ (λ _ → bool⁰)) A
    V-Bool-elim _ (_ , af) (x , lift false) = af x
    V-Bool-elim _ (at , _) (x , lift true)  = at x

    V-Bool-elimβ : ∀ {Γ} A tf
      → (V-Bool-elim {Γ} A tf [ ⟨ (λ _ → true*) ⟩ ]Tm , V-Bool-elim A tf [ ⟨ (λ _ → false*) ⟩ ]Tm) ≡ tf
    V-Bool-elimβ _ _ = refl

  V-Bool-Structure : Bool-Structure {ℓHom = ℓHom} VCwF
  V-Bool-Structure .Bool-Structure.BoolTy _      = bool⁰
  V-Bool-Structure .Bool-Structure.Bool[]Ty _    = refl
  V-Bool-Structure .Bool-Structure.Btrue _       = true*
  V-Bool-Structure .Bool-Structure.Bfalse _      = false*
  V-Bool-Structure .Bool-Structure.Btrue[]Tm _   = refl , refl
  V-Bool-Structure .Bool-Structure.Bfalse[]Tm _  = refl , refl
  V-Bool-Structure .Bool-Structure.qBool _       = q
  V-Bool-Structure .Bool-Structure.qBool≡q _     = refl , refl
  V-Bool-Structure .Bool-Structure.Bool-elim     = V-Bool-elim
  V-Bool-Structure .Bool-Structure.Bool-elimβ    = V-Bool-elimβ
  V-Bool-Structure .Bool-Structure.Bool-elim[]Tm _ _ _ pt _ i (x , lift true)  = ≡Tm→≡ pt i x
  V-Bool-Structure .Bool-Structure.Bool-elim[]Tm _ _ _ _ pf i (x , lift false) = ≡Tm→≡ pf i x

  private
    V-Nat-elim : ∀ {Γ} A
      → Tm Γ (A [ ⟨ (λ _ → lift zero) ⟩ ]Ty)
      → Tm (Γ ▹ (λ _ → ℕ⁰) ▹ A) (A [ (λ ((x , lift n) , _) → x , lift (suc n)) ]Ty)
      → Tm (Γ ▹ (λ _ → ℕ⁰)) A
    V-Nat-elim _ Az _  (x , lift zero)    = Az x
    V-Nat-elim A Az As (x , lift (suc n)) = As ((x , lift n) , V-Nat-elim A Az As (x , lift n))

    -- substituting into the eliminator substitutes into its cases
    V-Nat-elim[] : ∀ {Γ Δ} A Az As (σ : El Δ → El Γ)
      {Az' : Tm Δ (λ x → A (σ x , lift zero))} (pz : (λ x → Az (σ x)) ≡ Az')
      {As' : Tm (Δ ▹ (λ _ → ℕ⁰) ▹ (λ (x , n) → A (σ x , n)))
                (λ ((x , lift n) , _) → A (σ x , lift (suc n)))}
      (ps : (λ ((x , n) , a) → As ((σ x , n) , a)) ≡ As')
      (s : El (Σ⁰ Δ (λ _ → ℕ⁰)))
      → V-Nat-elim {Γ} A Az As (σ (s .fst) , s .snd) ≡ V-Nat-elim (λ (x , n) → A (σ x , n)) Az' As' s
    V-Nat-elim[] _ _ _ _ pz _ (x , lift zero) i = pz i x
    V-Nat-elim[] A Az As σ pz ps (x , lift (suc n)) i =
      ps i ((x , lift n) , V-Nat-elim[] A Az As σ pz ps (x , lift n) i)

  V-Nat-Structure : Nat-Structure {ℓHom = ℓHom} VCwF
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
  -- the types of the cases agree strictly, so `pz` and `ps` are plain paths
  V-Nat-Structure .Nat-Structure.Nat-elim[]Tm A Az As σ pz ps =
    funExt (V-Nat-elim[] A Az As σ (≡Tm→≡ pz) (≡Tm→≡ ps))

-- | The V⁰ families model as a model of type theory without universes

module _ {ℓ : Level} where

  -- the extensional theory: equality types, and no identity types of its own
  V-ETT₀ : ETT₀ (VCat ℓ) (ℓ-suc ℓ) ℓ
  V-ETT₀ .Model.cwf   = VCwF
  V-ETT₀ .Model.Πs    = V-Π-Structure
  V-ETT₀ .Model.Σs    = V-Σ-Structure
  V-ETT₀ .Model.⊥s    = V-⊥-Structure
  V-ETT₀ .Model.Units = V-Unit-Structure
  V-ETT₀ .Model.Bools = V-Bool-Structure
  V-ETT₀ .Model.Nats  = V-Nat-Structure
  V-ETT₀ .Model.Eqs _ = V-Eq-Structure
  V-ETT₀ .Model.Ids ()

  -- the intensional theory: its identity types are the equality types
  V-ITT₀ : ITT₀ (VCat ℓ) (ℓ-suc ℓ) ℓ
  V-ITT₀ = ETT₀→ITT₀ (VCat ℓ) (ℓ-suc ℓ) ℓ V-ETT₀

  -- the core theory
  V-TT₀ : TT₀ (VCat ℓ) (ℓ-suc ℓ) ℓ
  V-TT₀ .Model.cwf   = VCwF
  V-TT₀ .Model.Πs    = V-Π-Structure
  V-TT₀ .Model.Σs    = V-Σ-Structure
  V-TT₀ .Model.⊥s    = V-⊥-Structure
  V-TT₀ .Model.Units = V-Unit-Structure
  V-TT₀ .Model.Bools = V-Bool-Structure
  V-TT₀ .Model.Nats  = V-Nat-Structure
  V-TT₀ .Model.Eqs ()
  V-TT₀ .Model.Ids ()
