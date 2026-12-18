-- The model where every type is a proposition
--
-- Contexts and types are propositions and terms are their proofs. The
-- propositions do not contain the booleans or the natural numbers, but they
-- do model them: both are interpreted by the true proposition. This works as
-- all the laws for their eliminators are equations between terms, which hold
-- as any two proofs of a proposition are equal.
--
-- In this model true and false are equal, and so are zero and one. This is
-- the model of Smith, "The Independence of Peano's Fourth Axiom from
-- Martin-Löf's Type Theory Without Universes" (JSL 1988).
module CwF.Instances.hProp where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Bool
open import CwF.Nat
open import CwF.Models
open import CwF.Instances.SetUniverse

open import SetUniverse.Base
open import SetUniverse.Properties
open import SetUniverse.Instances.hProp

private
  variable
    ℓ : Level

hPropCat : (ℓ : Level) → Category (ℓ-suc ℓ) ℓ
hPropCat ℓ = UCat (hProp-SetUniverse ℓ)

hPropCwF : Algebraic.CwF (hPropCat ℓ) (ℓ-suc ℓ) ℓ
hPropCwF {ℓ} = UCwF (hProp-SetUniverse ℓ) (hasUnit-hProp ℓ) (hasΣ-hProp ℓ)

private
  -- the true proposition
  ⊤ : hProp ℓ
  ⊤ = Unit* , isPropUnit*

-- | The booleans are the true proposition, and true and false its proof.
-- Any two terms of a type are equal, which gives all the laws.

hProp-Bool-Structure : Bool-Structure (hPropCwF {ℓ})
hProp-Bool-Structure .Bool-Structure.BoolTy _              = ⊤
hProp-Bool-Structure .Bool-Structure.Bool[]Ty _            = refl
hProp-Bool-Structure .Bool-Structure.Btrue _               = tt*
hProp-Bool-Structure .Bool-Structure.Bfalse _              = tt*
hProp-Bool-Structure .Bool-Structure.Btrue[]Tm _           = refl , refl
hProp-Bool-Structure .Bool-Structure.Bfalse[]Tm _          = refl , refl
hProp-Bool-Structure .Bool-Structure.qBool _               = snd
hProp-Bool-Structure .Bool-Structure.qBool≡q _             = refl , refl
hProp-Bool-Structure .Bool-Structure.Bool-elim A tf x      = tf .fst (x .fst)
hProp-Bool-Structure .Bool-Structure.Bool-elimβ A tf       =
  ΣPathP (refl , funExt (λ γ → A (γ , tt*) .snd _ _))
hProp-Bool-Structure .Bool-Structure.Bool-elim[]Tm A _ σ _ _ =
  funExt (λ x → A (σ (x .fst) , x .snd) .snd _ _)

-- | The natural numbers are the true proposition as well

hProp-Nat-Structure : Nat-Structure (hPropCwF {ℓ})
hProp-Nat-Structure .Nat-Structure.NatTy _               = ⊤
hProp-Nat-Structure .Nat-Structure.Nat[]Ty _             = refl
hProp-Nat-Structure .Nat-Structure.Nzero _               = tt*
hProp-Nat-Structure .Nat-Structure.Nzero[]Tm _           = refl , refl
hProp-Nat-Structure .Nat-Structure.qNat _                = snd
hProp-Nat-Structure .Nat-Structure.qNat≡q _              = refl , refl
hProp-Nat-Structure .Nat-Structure.Nsuc _                = tt*
hProp-Nat-Structure .Nat-Structure.Nsuc[]Tm _            = refl , refl
hProp-Nat-Structure .Nat-Structure.Nat-elim A Az As x    = Az (x .fst)
hProp-Nat-Structure .Nat-Structure.Nat-elimβ-z A Az As   = refl
hProp-Nat-Structure .Nat-Structure.Nat-elimβ-s A Az As n =
  refl , funExt (λ γ → A (γ , tt*) .snd _ _)
hProp-Nat-Structure .Nat-Structure.Nat-elim[]Tm A _ _ σ _ _ =
  funExt (λ x → A (σ (x .fst) , x .snd) .snd _ _)

-- | The model, for any theory

hProp-Model : (fs : TypeFormers) → Model (hPropCat ℓ) fs (ℓ-suc ℓ) ℓ
hProp-Model fs .Model.cwf = hPropCwF
hProp-Model {ℓ} fs .Model.str f _ = str f
  where
    SU = hProp-SetUniverse ℓ
    U  = hasUnit-hProp ℓ
    Σs = hasΣ-hProp ℓ

    str : (f : TypeFormer) → Structure f hPropCwF
    str Π-types   = U-Π.U-Π-Structure SU U Σs (hasΠ-hProp ℓ)
    str Σ-types   = U-Σ.U-Σ-Structure SU U Σs
    str ⊥-type    = U-⊥.U-⊥-Structure SU U Σs (has⊥-hProp ℓ)
    str Unit-type = U-Unit.U-Unit-Structure SU U Σs
    str Bool-type = hProp-Bool-Structure
    str Nat-type  = hProp-Nat-Structure
    str Eq-types  = U-Eq.U-Eq-Structure SU U Σs (hasEq-hProp ℓ)
    str Id-types  = U-Eq.U-Id-Structure SU U Σs (hasEq-hProp ℓ)
