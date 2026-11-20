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
open import ACwF.EqToId
open import ACwF.Nat
open import ACwF.Unit
open import ACwF.Bool
open import ACwF.Empty
open import ACwF.Universe
open import ACwF.Models

open import Cubical.Data.IterativeSets.Base renaming (V⁰ to V ; El⁰ to El ; isSetEl⁰ to isSetEl)
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Identity
open import Cubical.Data.IterativeSets.Nat
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Bool
open import Cubical.Data.IterativeSets.Universes
open import SetUniverse.Instances.IterativeSets using (piU⁰ ; decode-piU⁰ ; sigU⁰ ; decode-sigU⁰)

open import Utils.VCat -- TODO: upstream?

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
V-Model : (t : Theory) → Model (VCat ℓ) t (ℓ-suc ℓ) ℓ
V-Model t .Model.cwf   = VCwF
V-Model t .Model.Πs    = V-Π-Structure
V-Model t .Model.Σs    = V-Σ-Structure
V-Model t .Model.⊥s    = V-⊥-Structure
V-Model t .Model.Units = V-Unit-Structure
V-Model t .Model.Bools = V-Bool-Structure
V-Model t .Model.Nats  = V-Nat-Structure
V-Model t .Model.Eqs _ = V-Eq-Structure
V-Model t .Model.Ids _ = V-Id-Structure

V-TT₀ : TT₀ (VCat ℓ) (ℓ-suc ℓ) ℓ
V-TT₀ = V-Model tt₀

V-ITT₀ : ITT₀ (VCat ℓ) (ℓ-suc ℓ) ℓ
V-ITT₀ = V-Model itt₀

V-ETT₀ : ETT₀ (VCat ℓ) (ℓ-suc ℓ) ℓ
V-ETT₀ = V-Model ett₀

-- | At a successor level, families of iterative sets have a universe: the
-- codes are the constant family `universe⁰`, and a code decodes by raising.
-- Substituting only precomposes, so the naturality laws are `refl`, and
-- `ElNat` is chosen pointwise so that the closure laws are plain compositions
-- of the given paths.
module _ {ℓ : Level} where

  open Algebraic
  open CwF {ℓHom = ℓ-suc ℓ} VCwF

  V-Univ-Structure : Univ-Structure (VCwF {ℓ-suc ℓ})
  V-Univ-Structure .Univ-Structure.UTy _         = universe⁰ {ℓ}
  V-Univ-Structure .Univ-Structure.UTyNat _      = refl
  V-Univ-Structure .Univ-Structure.ElTy (_ , c)  = lift-V⁰ (ℓ-suc ℓ) c
  V-Univ-Structure .Univ-Structure.ElTyNat _     = refl
  V-Univ-Structure .Univ-Structure.ElNat _ e i x = lift-V⁰ (ℓ-suc ℓ) (e i x)

  open Univ-Structure V-Univ-Structure renaming (El to ElU)

  private variable
    Δ Γ : V {ℓ-suc ℓ}

  -- | A code former on the internal universe of V⁰, applied pointwise, is
  -- natural: first move the family along `d [ σ ⁺ ] ≡ d₀`, then code and
  -- family together along `e` and the family's `PathP` over `ElNat σ e`.
  pointwiseUNat : (F : (c : V {ℓ}) → (El (lift-V⁰ (ℓ-suc ℓ) c) → V {ℓ}) → V {ℓ})
                  (σ : El Δ → El Γ) {c : Tm Γ UTy} {c' : Tm Δ UTy} (e : c [ σ ]U≈ c')
                  {d : Tm (Γ ▹ ElU c) UTy} {d' : Tm (Δ ▹ ElU c') UTy}
                → _[_]Fam≈_ VCwF V-Univ-Structure d (σ , e) d'
                → ------------------------------------------------------------------
                  Path (Tm Δ UTy) (λ x → F (c (σ x)) (λ y → d (σ x , y)))
                                  (λ x → F (c' x) (λ y → d' (x , y)))
  pointwiseUNat F σ e (d₀ , e₁ , e₂) =
      (λ i x → F (e i0 x) (λ y → e₁ i (x , y)))
    ∙ (λ i x → F (e i x) (λ y → e₂ i (x , y)))

  module _ where
    open Π-Structure (V-Π-Structure {ℓHom = ℓ-suc ℓ})

    -- `piU` decodes to the Π of the decodings, pointwise
    El-piU-at : (c : Tm Γ UTy) (d : Tm (Γ ▹ ElU c) UTy) (x : El Γ)
              → ---------------------------------------------------------------------
                lift-V⁰ (ℓ-suc ℓ) (piU⁰ ℓ (c x) (λ y → d (x , y)))
              ≡ Π⁰ (lift-V⁰ (ℓ-suc ℓ) (c x)) (λ y → lift-V⁰ (ℓ-suc ℓ) (d (x , y)))
    El-piU-at c d x = decode-piU⁰ ℓ (c x) (λ y → d (x , y))

    V-Univ-Π-Structure : Univ-Π-Structure (VCwF {ℓ-suc ℓ}) V-Univ-Structure V-Π-Structure
    V-Univ-Π-Structure .Univ-Π-Structure.piU c d x                   = piU⁰ ℓ (c x) (λ y → d (x , y))
    V-Univ-Π-Structure .Univ-Π-Structure.El-piU c d                  = funExt (El-piU-at c d)
    V-Univ-Π-Structure .Univ-Π-Structure.piUNat σ {c} {c'} e {d} {d'} = pointwiseUNat (piU⁰ ℓ) σ {c} {c'} e {d} {d'}

  module _ where
    open Σ-Structure (V-Σ-Structure {ℓHom = ℓ-suc ℓ})

    -- `sigU` decodes to the Σ of the decodings, pointwise
    El-sigU-at : (c : Tm Γ UTy) (d : Tm (Γ ▹ ElU c) UTy) (x : El Γ)
               → ---------------------------------------------------------------------
                 lift-V⁰ (ℓ-suc ℓ) (sigU⁰ ℓ (c x) (λ y → d (x , y)))
               ≡ Σ⁰ (lift-V⁰ (ℓ-suc ℓ) (c x)) (λ y → lift-V⁰ (ℓ-suc ℓ) (d (x , y)))
    El-sigU-at c d x = decode-sigU⁰ ℓ (c x) (λ y → d (x , y))

    V-Univ-Σ-Structure : Univ-Σ-Structure (VCwF {ℓ-suc ℓ}) V-Univ-Structure V-Σ-Structure
    V-Univ-Σ-Structure .Univ-Σ-Structure.sigU c d x                   = sigU⁰ ℓ (c x) (λ y → d (x , y))
    V-Univ-Σ-Structure .Univ-Σ-Structure.El-sigU c d                  = funExt (El-sigU-at c d)
    V-Univ-Σ-Structure .Univ-Σ-Structure.sigUNat σ {c} {c'} e {d} {d'} = pointwiseUNat (sigU⁰ ℓ) σ {c} {c'} e {d} {d'}
