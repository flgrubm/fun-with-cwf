{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.IterativeSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (isEquiv)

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
open import ACwF.Quotient
open import ACwF.Models

open import Cubical.Data.IterativeSets.Base renaming (V⁰ to V ; El⁰ to El ; isSetEl⁰ to isSetEl)
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Identity
open import Cubical.Data.IterativeSets.Nat
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Bool
open import Cubical.Data.IterativeSets.Quotient
open import Cubical.HITs.SetQuotients as SQ using ([_] ; eq/)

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

module _ {ℓHom : Level} where

  -- | Quotients of families: pointwise `_/⁰_`, which decodes to the set
  -- quotient on the nose.  `σ ⁺²` is `(σ ⁺) ⁺`, so `⁺²≡` and `QTyNat` are
  -- `refl`; elimination is set-quotient elimination in the fibre.
  private
    V-QTy : {Γ : V} (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
          → -------------------------------------------------
            Ty Γ
    V-QTy A R x = A x /⁰ (λ a b → El (R ((x , a) , b)))

    V-classSub : {Γ : V} {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)}
               → ---------------------------------------------
                 El (Γ ▹ A) → El (Γ ▹ V-QTy A R)
    V-classSub (x , a) = x , [ a ]

    -- related elements have equal classes
    V-classSubSound : {Γ : V} {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)}
                    → ----------------------------------------------------------------------
                      (λ (z : El (Γ ▹ A ▹ A [ p ]Ty ▹ R)) → V-classSub {R = R} (fst (fst z)))
                    ≡ (λ z → V-classSub {R = R} (fst (fst (fst z)) , snd (fst z)))
    V-classSubSound = funExt λ (((x , a) , b) , r) → cong (x ,_) (eq/ a b r)

    module _ {Γ : V} {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (P : Ty (Γ ▹ V-QTy A R)) where

      -- `m` respects `R` pointwise: its values at related elements lie over `eq/`
      V-Respects : Tm (Γ ▹ A) (P [ V-classSub ]Ty) → Type ℓHom
      V-Respects m = (x : El Γ) (a b : El (A x)) (r : El (R ((x , a) , b)))
                   → PathP (λ i → El (P (x , eq/ a b r i))) (m (x , a)) (m (x , b))

      -- the eliminator, by set-quotient elimination in the fibre
      V-quotElim : (m : Tm (Γ ▹ A) (P [ V-classSub ]Ty)) → V-Respects m
                 → --------------------------------------------------
                   Tm (Γ ▹ V-QTy A R) P
      V-quotElim m r (x , u) = SQ.elim (λ u → isSetEl (P (x , u))) (λ a → m (x , a)) (r x) u

      -- A map `f` that sends `t` to `t [ V-classSub ]Tm` together with a proof
      -- of some propositional condition `Resp` that implies `V-Respects` is an
      -- equivalence: its inverse is `V-quotElim`.
      V-isEquivQuotCases : (Resp : Tm (Γ ▹ A) (P [ V-classSub ]Ty) → Type ℓHom)
                           (isPropResp : (m : Tm (Γ ▹ A) (P [ V-classSub ]Ty)) → isProp (Resp m))
                           (pointwise : (m : Tm (Γ ▹ A) (P [ V-classSub ]Ty)) → Resp m → V-Respects m)
                           (f : Tm (Γ ▹ V-QTy A R) P → Σ (Tm (Γ ▹ A) (P [ V-classSub ]Ty)) Resp)
                         → ((t : Tm (Γ ▹ V-QTy A R) P) → f t .fst ≡ t [ V-classSub ]Tm)
                         → ------------------------------------------------------------
                           isEquiv f
      V-isEquivQuotCases Resp isPropResp pointwise f f≡ = isoToIsEquiv quotCasesIso
        where
          quotCasesIso : Iso _ _
          quotCasesIso .Iso.fun          = f
          quotCasesIso .Iso.inv (m , r)  = V-quotElim m (pointwise m r)
          quotCasesIso .Iso.sec (m , r)  = Σ≡Prop isPropResp (f≡ _)
          quotCasesIso .Iso.ret t        = funExt λ (x , u) →
            SQ.elimProp {P = λ u → V-quotElim (f t .fst) (pointwise _ (f t .snd)) (x , u) ≡ t (x , u)}
                        (λ u → isSetEl (P (x , u)) _ _) (λ a i → f≡ t i (x , a)) u

  V-Quot-Structure : Quot-Structure VCwF
  V-Quot-Structure .Quot-Structure.QTy                     = V-QTy
  V-Quot-Structure .Quot-Structure._⁺² σ                   = (σ ⁺) ⁺
  V-Quot-Structure .Quot-Structure.⁺²≡ σ                   = refl
  V-Quot-Structure .Quot-Structure.QTyNat A R σ            = refl
  V-Quot-Structure .Quot-Structure.classTm a x             = [ a x ]
  V-Quot-Structure .Quot-Structure.classTmNat a σ          = refl
  V-Quot-Structure .Quot-Structure.classSub                = V-classSub
  V-Quot-Structure .Quot-Structure.p∘classSub              = refl
  -- the two sides agree on the nose; `classSubTy` is a composite of `refl`s
  V-Quot-Structure .Quot-Structure.q[classSub]             = reindex {e = refl} refl
  V-Quot-Structure .Quot-Structure.classSubSound           = V-classSubSound
  -- `respects` at `(((x , a) , b) , r)` is a path over `eq/ a b r`
  V-Quot-Structure .Quot-Structure.isEquivQuotCases A R P  =
    V-isEquivQuotCases P _ (λ _ → isOfHLevelPathP' 1 (isSetTm _ _) _ _)
      (λ m r x a b rel i → reindex {e' = λ i z → P (V-classSubSound i z)} r i (((x , a) , b) , rel))
      _ (λ _ → refl)
