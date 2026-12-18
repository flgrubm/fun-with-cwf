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

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Bool
open import CwF.Nat
open import CwF.Models
open import CwF.Instances.SetUniverse

open import SetUniverse.Properties
open import SetUniverse.Instances.hProp

private
  variable
    ℓ : Level

hPropCat : (ℓ : Level) → Category (ℓ-suc ℓ) ℓ
hPropCat ℓ = UCat (hProp-SetUniverse ℓ)

hPropCwF : Algebraic.CwF (hPropCat ℓ) (ℓ-suc ℓ) ℓ
hPropCwF {ℓ} = UCwF (hProp-SetUniverse ℓ) (hasUnit-hProp ℓ) (hasΣ-hProp ℓ)

-- The booleans and the natural numbers are the true proposition

hProp-Bool-Structure : Bool-Structure (hPropCwF {ℓ})
hProp-Bool-Structure = Prop-Bool-Structure _ _ _ snd

hProp-Nat-Structure : Nat-Structure (hPropCwF {ℓ})
hProp-Nat-Structure = Prop-Nat-Structure _ _ _ snd

-- The model, for any theory
hProp-Model : (fs : TypeFormers) → Model (hPropCat ℓ) fs (ℓ-suc ℓ) ℓ
hProp-Model fs .Model.cwf = hPropCwF
hProp-Model {ℓ} fs .Model.str f _ = str f
  where
    str : (f : TypeFormer) → Structure f hPropCwF
    str Π-types   = U-Structure _ _ _ Π-types (hasΠ-hProp ℓ)
    str Σ-types   = U-Structure _ _ _ Σ-types _
    str ⊥-type    = U-Structure _ _ _ ⊥-type (has⊥-hProp ℓ)
    str Unit-type = U-Structure _ _ _ Unit-type _
    str Bool-type = hProp-Bool-Structure
    str Nat-type  = hProp-Nat-Structure
    str Eq-types  = U-Structure _ _ _ Eq-types (hasEq-hProp ℓ)
    str Id-types  = U-Structure _ _ _ Id-types (hasEq-hProp ℓ)
