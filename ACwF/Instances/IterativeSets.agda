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
open import ACwF.W
open import ACwF.Models

open import Cubical.Data.IterativeSets.Base renaming (V⁰ to V ; El⁰ to El ; isSetEl⁰ to isSetEl)
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Identity
open import Cubical.Data.IterativeSets.Nat
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Bool
open import Cubical.Data.IterativeSets.W
open import Cubical.Data.W.W using (sup-W)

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

-- `El (W⁰ A B)` is `W`, so the constructor is `sup-W` and the eliminator is
-- structural recursion on the tree.
private
  open module VCatOps {ℓ : Level} = Category (VCat ℓ) using (_∘_)
  open module VΠOps {ℓ : Level} = Π-Structure (V-Π-Structure {ℓ}) using () renaming (ΠTy to ΠTyV)

  WTyV : {Γ : V {ℓ}} (A : Ty Γ) (B : Ty (Γ ▹ A))
       → -------------------------------------
         Ty Γ
  WTyV A B x = W⁰ (A x) (λ a → B (x , a))

  NodeV : {Γ : V {ℓ}} (A : Ty Γ) (B : Ty (Γ ▹ A))
        → -------------------------------------
          V
  NodeV A B = _ ▹ A ▹ ΠTyV B (WTyV A B [ p ∘ p ]Ty)

  module _ {Γ : V {ℓ}} {A : Ty Γ} {B : Ty (Γ ▹ A)} where

    supSubV : El (NodeV A B) → El (Γ ▹ WTyV A B)
    supSubV ((x , a) , f) = x , sup-W a f

    branchSubV : El (NodeV A B ▹ B [ p ]Ty) → El (Γ ▹ WTyV A B)
    branchSubV (((x , _) , f) , b) = x , f b

    MethodTyV : (P : Ty (Γ ▹ WTyV A B))
              → ---------------------------
                Ty (NodeV A B)
    MethodTyV P = ΠTyV (ΠTyV (B [ p ]Ty) (P [ branchSubV ]Ty)) (P [ supSubV ]Ty [ p ]Ty)

    -- structural recursion on the tree
    elimV : (P : Ty (Γ ▹ WTyV A B)) (m : Tm (NodeV A B) (MethodTyV P))
            (x : El Γ) (w : El (WTyV A B x))
          → ----------------------------------------------------------
            El (P (x , w))
    elimV P m x (sup-W a f) = m ((x , a) , f) (λ b → elimV P m x (f b))

  -- the eliminator commutes with substitution, given related methods
  elimV[] : {Γ Δ : V {ℓ}} {A : Ty Γ} {B : Ty (Γ ▹ A)} (P : Ty (Γ ▹ WTyV A B))
            (m : Tm (NodeV A B) (MethodTyV P)) (σ : El Δ → El Γ)
            {m' : Tm (NodeV (A [ σ ]Ty) (B [ σ ⁺ ]Ty)) (MethodTyV (P [ σ ⁺ ]Ty))}
            (pm : m [ (λ ((x , a) , f) → (σ x , a) , f) ]Tm ≡ m')
            (x : El Δ) (w : El (WTyV A B (σ x)))
          → -------------------------------------------------------------------
            elimV P m (σ x) w ≡ elimV (P [ σ ⁺ ]Ty) m' x w
  elimV[] P m σ pm x (sup-W a f) =
    cong₂ (λ g ih → g ih) (funExt⁻ pm ((x , a) , f))
          (funExt λ b → elimV[] P m σ pm x (f b))

open W-Structure

V-W-Structure : W-Structure (VCwF {ℓ}) V-Π-Structure
V-W-Structure .WTy                = WTyV
V-W-Structure .W[]Ty _ _ _        = refl
V-W-Structure .qW _               = q
V-W-Structure .qW≡q _             = refl , refl
V-W-Structure .qNode _            = q
V-W-Structure .qNode≡q _          = refl , refl
V-W-Structure .Wsup ((x , a) , f) = sup-W a f
V-W-Structure .Wsup[]Tm _         = refl , refl
V-W-Structure .qSubtrees          = q
V-W-Structure .qSubtrees≡q        = refl , refl
V-W-Structure .W-elim P m (x , w) = elimV P m x w
V-W-Structure .W-elimβ _ _        = refl , refl
V-W-Structure .W-elim[]Tm P m σ pm =
  funExt λ (x , w) → elimV[] P m σ (≡Tm→≡ pm) x w
