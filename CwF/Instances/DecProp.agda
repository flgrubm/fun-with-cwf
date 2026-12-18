-- The model of decidable propositions
--
-- Contexts and types are booleans, standing for the decidable propositions
-- true and false, and terms are their proofs. This is the classical version
-- of the model of propositions (CwF.Instances.hProp), and the smallest model
-- which is not trivial: the empty type has no terms in it.
--
-- As in the model of propositions, the booleans and the natural numbers of
-- the theory are both interpreted by true.
module CwF.Instances.DecProp where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Models
open import CwF.Instances.SetUniverse

open import SetUniverse.Properties
open import SetUniverse.Instances.DecProp

DecPropCat : Category ℓ-zero ℓ-zero
DecPropCat = UCat DecProp-SetUniverse

DecPropCwF : Algebraic.CwF DecPropCat ℓ-zero ℓ-zero
DecPropCwF = UCwF DecProp-SetUniverse hasUnitDecProp hasΣDecProp

-- The model, for any theory
DecProp-Model : (fs : TypeFormers) → Model DecPropCat fs ℓ-zero ℓ-zero
DecProp-Model fs .Model.cwf     = DecPropCwF
DecProp-Model fs .Model.str f _ = str f
  where
    str : (f : TypeFormer) → Structure f DecPropCwF
    str Π-types   = U-Structure _ _ _ Π-types hasΠDecProp
    str Σ-types   = U-Structure _ _ _ Σ-types _
    str ⊥-type    = U-Structure _ _ _ ⊥-type has⊥DecProp
    str Unit-type = U-Structure _ _ _ Unit-type _
    str Bool-type = Prop-Bool-Structure _ _ _ isPropElDecProp
    str Nat-type  = Prop-Nat-Structure _ _ _ isPropElDecProp
    str Eq-types  = U-Structure _ _ _ Eq-types hasEqDecProp
    str Id-types  = U-Structure _ _ _ Id-types hasEqDecProp
