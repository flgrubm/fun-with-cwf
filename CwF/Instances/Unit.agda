-- The trivial model
--
-- There is one context and one type, and it has exactly one term. This is a
-- model of every theory: the unit type models all the types, also the empty
-- type, the booleans and the natural numbers.
module CwF.Instances.Unit where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Unit

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Empty
open import CwF.Bool
open import CwF.Nat
open import CwF.Models
open import CwF.Instances.SetUniverse

open import SetUniverse.Properties
open import SetUniverse.Instances.Unit

private
  variable
    ℓ : Level

UnitCat : (ℓ : Level) → Category ℓ ℓ
UnitCat ℓ = UCat (Unit-SetUniverse ℓ)

UnitCwF : Algebraic.CwF (UnitCat ℓ) ℓ ℓ
UnitCwF {ℓ} = UCwF (Unit-SetUniverse ℓ) (hasUnitUnit ℓ) (hasΣUnit ℓ)

-- The empty type is the unit type: its eliminator only has to give terms,
-- and every type has one
Unit-⊥-Structure : ⊥-Structure (UnitCwF {ℓ})
Unit-⊥-Structure .⊥-Structure.⊥Ty _          = tt*
Unit-⊥-Structure .⊥-Structure.⊥[]Ty _        = refl
Unit-⊥-Structure .⊥-Structure.q⊥ _ _         = tt*
Unit-⊥-Structure .⊥-Structure.q⊥≡q _         = refl , refl
Unit-⊥-Structure .⊥-Structure.⊥-elim _ _     = tt*
Unit-⊥-Structure .⊥-Structure.⊥-elim[]Tm _ _ = refl

-- So are the booleans and the natural numbers

Unit-Bool-Structure : Bool-Structure (UnitCwF {ℓ})
Unit-Bool-Structure = Prop-Bool-Structure _ _ _ (λ _ → isPropUnit*)

Unit-Nat-Structure : Nat-Structure (UnitCwF {ℓ})
Unit-Nat-Structure = Prop-Nat-Structure _ _ _ (λ _ → isPropUnit*)

-- The model, for any theory
Unit-Model : (fs : TypeFormers) → Model (UnitCat ℓ) fs ℓ ℓ
Unit-Model fs .Model.cwf = UnitCwF
Unit-Model {ℓ} fs .Model.str f _ = str f
  where
    str : (f : TypeFormer) → Structure f UnitCwF
    str Π-types   = U-Structure _ _ _ Π-types (hasΠUnit ℓ)
    str Σ-types   = U-Structure _ _ _ Σ-types _
    str ⊥-type    = Unit-⊥-Structure
    str Unit-type = U-Structure _ _ _ Unit-type _
    str Bool-type = Unit-Bool-Structure
    str Nat-type  = Unit-Nat-Structure
    str Eq-types  = U-Structure _ _ _ Eq-types (hasEqUnit ℓ)
    str Id-types  = U-Structure _ _ _ Id-types (hasEqUnit ℓ)
