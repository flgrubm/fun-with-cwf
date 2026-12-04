{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.IterativeSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Data.Nat using (zero ; suc)

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Sigma
open import ACwF.Pi
open import ACwF.Eq
open import ACwF.Nat
open import ACwF.Unit
open import ACwF.Bool
open import ACwF.Empty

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
  VCwF .⟨⟩                = unit⁰ , λ _ → (λ _ → lift tt) , λ _ _ _ → lift tt
  VCwF .Ty Γ              = El Γ → V {ℓ}
  VCwF .isSetTy Γ         = isSet→ isSetV⁰
  VCwF ._[_]Ty A σ x      = A (σ x)
  VCwF .[id]Ty _          = refl
  VCwF .[][]Ty _ _ _      = refl
  VCwF .Tm Γ A            = (x : El Γ) → El (A x)
  VCwF .isSetTm Γ A       = isSetΠ (λ _ → isSetEl _)
  VCwF ._[_]Tm a σ x      = a (σ x)
  VCwF .[id]Tm _          = refl
  VCwF .[][]Tm _ _ _      = refl
  VCwF ._▹_               = Σ⁰
  VCwF .p                 = fst
  VCwF .q                 = snd
  VCwF ._⁺ σ (x , _) .fst = σ x
  VCwF ._⁺ _ (_ , y) .snd = y
  VCwF .⟨_⟩ _ x .fst      = x
  VCwF .⟨_⟩ a x .snd      = a x
  VCwF .⟨⟩∘ a σ           = refl
  VCwF .p⁺∘⟨q⟩≡id         = refl
  VCwF .∘⁺ σ' σ           = refl
  VCwF .id⁺               = refl
  VCwF .p∘⁺ σ             = refl
  VCwF .[p][⁺]Ty B σ      = refl
  VCwF .q[⁺]Tm σ          = refl
  VCwF .p∘⟨⟩≡id a         = refl
  VCwF .[p][⟨⟩]Ty B a     = refl
  VCwF .q[⟨⟩]Tm a         = refl
  VCwF .⟪_,_⟫ σ a x        = σ x , a x
  VCwF .p⟪⟫ σ a            = refl
  VCwF .[p][⟪⟫]Ty σ a      = refl
  VCwF .q⟪⟫ σ a            = refl
  VCwF .⟪⟫∘ σ' σ a pa' i x = σ (σ' x) , pa' (~ i) x
  VCwF .⟪p,q⟫ A            = refl

module _ {ℓHom : Level} where

  open Algebraic
  open CwF {ℓHom = ℓHom} VCwF

  open Σ-Structure

  V-Σ-Structure : Σ-Structure {ℓHom = ℓHom} VCwF
  V-Σ-Structure .ΣTy A B x              = Σ⁰ (A x) (λ y → B (x , y))
  V-Σ-Structure .Σ[]Ty A B σ            = refl
  V-Σ-Structure .ΣTmIso A B             = Σ-Π-Iso
  V-Σ-Structure .[⟨⟩][]Ty A B a σ       = refl
  V-Σ-Structure .pair[]Tm _ _ _ _ σ pb' = funExt λ x → ΣPathP (refl , funExt⁻ pb' x)

module _ {ℓHom : Level} where

  open Algebraic
  open CwF {ℓHom = ℓHom} VCwF

  open Π-Structure

  V-Π-Structure : Π-Structure {ℓHom = ℓHom} VCwF
  V-Π-Structure .ΠTy {Γ = Γ} A B x    = Π⁰ (A x) λ y → B (x , y)

  V-Π-Structure .Π[]Ty _ _ _          = refl
  V-Π-Structure .ΠTmIso _ _           = invIso curryIso
  V-Π-Structure .lam[]Tm _ _ _ _      = refl

module _ {ℓHom : Level} where

  open Algebraic
  open CwF {ℓHom = ℓHom} VCwF

  open Eq-Structure

  V-Eq-Structure : Eq-Structure {ℓHom = ℓHom} VCwF
  V-Eq-Structure .EqTy A a b x             = Id⁰ (A x) (a x) (b x)
  V-Eq-Structure .Eq[]Ty _ _ _ _           = refl
  V-Eq-Structure .EqTmIso _ _ _            = funExtIso
  V-Eq-Structure .EqTmIsoInv[]Tm _ _ _ _ _ = refl

  V-⊥-Structure : ⊥-Structure {ℓHom = ℓHom} VCwF
  V-⊥-Structure .⊥-Structure.⊥Ty _         = empty⁰
  V-⊥-Structure .⊥-Structure.⊥[]Ty _       = refl
  V-⊥-Structure .⊥-Structure.⊥-elim A (_ , lift ())
  V-⊥-Structure .⊥-Structure.⊥-elim[]Tm A σ pA i (_ , lift ())

  V-Unit-Structure : Unit-Structure {ℓHom = ℓHom} VCwF
  V-Unit-Structure .Unit-Structure.UnitTy _               = unit⁰
  V-Unit-Structure .Unit-Structure.Unit[]Ty _             = refl
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.fun _   = tt
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.inv _ _ = tt*
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.sec tt  = refl
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.ret _   = funExt (λ _ → refl)
  V-Unit-Structure .Unit-Structure.unit[]Tm σ             = refl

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
  V-Bool-Structure .Bool-Structure.BoolTy _       = bool⁰
  V-Bool-Structure .Bool-Structure.Bool[]Ty _     = refl
  V-Bool-Structure .Bool-Structure.Btrue _        = true*
  V-Bool-Structure .Bool-Structure.Bfalse _       = false*
  V-Bool-Structure .Bool-Structure.Btrue[]Tm _    = refl
  V-Bool-Structure .Bool-Structure.Bfalse[]Tm _   = refl
  V-Bool-Structure .Bool-Structure.Bool-elim      = V-Bool-elim
  V-Bool-Structure .Bool-Structure.Bool-elimβ     = V-Bool-elimβ
  V-Bool-Structure .Bool-Structure.Bool-elim[]Tm _ _ _ pA _ pt _ _  i (x , lift true)  =
    reindex {e' = λ j → pA j [ ⟨ (λ _ → true*) ⟩ ]Ty} pt i x
  V-Bool-Structure .Bool-Structure.Bool-elim[]Tm _ _ _ pA _ _  _ pf i (x , lift false) =
    reindex {e' = λ j → pA j [ ⟨ (λ _ → false*) ⟩ ]Ty} pf i x

  private
    ℕTy : ∀ {Γ} → Ty Γ
    ℕTy _ = ℕ⁰

    -- the weakening `σ ⁺ℕ`, and `sucσ`, written out
    _⁺V : ∀ {Δ Γ} → (El Δ → El Γ) → El (Δ ▹ ℕTy) → El (Γ ▹ ℕTy)
    (σ ⁺V) w = σ (w .fst) , w .snd

    sucV : ∀ {Γ} {A : Ty (Γ ▹ ℕTy)} → El (Γ ▹ ℕTy ▹ A) → El (Γ ▹ ℕTy)
    sucV w = w .fst .fst , lift (suc (w .fst .snd .lower))

    V-Nat-elim : ∀ {Γ} (A : Ty (Γ ▹ ℕTy))
      → Tm Γ (A [ ⟨ (λ _ → lift zero) ⟩ ]Ty)
      → Tm (Γ ▹ ℕTy ▹ A) (A [ sucV ]Ty)
      → Tm (Γ ▹ ℕTy) A
    V-Nat-elim A Az As (γ , lift zero)    = Az γ
    V-Nat-elim A Az As (γ , lift (suc n)) = As ((γ , lift n) , V-Nat-elim A Az As (γ , lift n))

    -- substituting into the eliminator substitutes into its arguments
    V-Nat-elim⁺ : ∀ {Δ Γ} A (σ : El Δ → El Γ) Az As (x : El (Δ ▹ ℕTy))
      → (V-Nat-elim A Az As [ σ ⁺V ]Tm) x
      ≡ V-Nat-elim (A [ σ ⁺V ]Ty) (Az [ σ ]Tm) (As [ _⁺ {A = A} (σ ⁺V) ]Tm) x
    V-Nat-elim⁺ A σ Az As (δ , lift zero)    = refl
    V-Nat-elim⁺ A σ Az As (δ , lift (suc n)) =
      cong (λ t → As ((σ δ , lift n) , t)) (V-Nat-elim⁺ A σ Az As (δ , lift n))

  V-Nat-Structure : Nat-Structure {ℓHom = ℓHom} VCwF
  V-Nat-Structure .Nat-Structure.NatTy                = ℕTy
  V-Nat-Structure .Nat-Structure.Nat[]Ty _            = refl
  V-Nat-Structure .Nat-Structure.Nzero _              = lift zero
  V-Nat-Structure .Nat-Structure.Nsuc (_ , lift n)    = lift (suc n)
  V-Nat-Structure .Nat-Structure._⁺ℕ                  = _⁺V
  V-Nat-Structure .Nat-Structure.p∘⁺ℕ _               = refl
  V-Nat-Structure .Nat-Structure.q[⁺ℕ]Tm _ _          = reindex refl
  V-Nat-Structure .Nat-Structure.Nzero[]Tm _          = refl
  V-Nat-Structure .Nat-Structure.Nsuc[]Tm _ _         = reindex refl
  V-Nat-Structure .Nat-Structure.Nat-elim             = V-Nat-elim
  V-Nat-Structure .Nat-Structure.Nat-elimβ-z _ _ _    = refl
  V-Nat-Structure .Nat-Structure.Nat-elimβ-s _ _ _ _  = reindex refl
  V-Nat-Structure .Nat-Structure.Nat-elim[]Tm A Az As σ _ pz _ ps =
    funExt (V-Nat-elim⁺ A σ Az As) ∙ cong₂ (V-Nat-elim (A [ σ ⁺V ]Ty)) (reindex pz) (reindex ps)
