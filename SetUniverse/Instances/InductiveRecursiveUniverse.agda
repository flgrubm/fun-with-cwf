module SetUniverse.Instances.InductiveRecursiveUniverse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Unit

open import SetUniverse.Base
open import Utils.InductiveRecursiveUniverse

-- The inductive-recursive universe is a set universe with all the structures
module _ {ℓ : Level} where

  SetUniverseIR : SetUniverse ℓ ℓ
  SetUniverseIR .SetUniverse.U         = U
  SetUniverseIR .SetUniverse.isSetU    = isSetU
  SetUniverseIR .SetUniverse.El        = El
  SetUniverseIR .SetUniverse.isSetEl   = isSetElU

  hasΣIR : hasΣ SetUniverseIR
  hasΣIR .hasΣ.SigmaU            = Sig
  hasΣIR .hasΣ.SigmaIso A B      = idIso

  hasΠIR : hasΠ SetUniverseIR
  hasΠIR .hasΠ.PiU          = Pi
  hasΠIR .hasΠ.PiIso A B    = idIso

  hasUnitIR : hasUnit SetUniverseIR
  hasUnitIR .hasUnit.UnitU   = UnitC
  hasUnitIR .hasUnit.UnitIso = idIso

  hasEqIR : hasEq SetUniverseIR
  hasEqIR .hasEq.EqU         = EqC
  hasEqIR .hasEq.EqIso A a b = idIso

  has⊥IR : has⊥ SetUniverseIR
  has⊥IR .has⊥.EmptyU   = EmptyC
  has⊥IR .has⊥.EmptyIso = invIso LiftIso

  hasBoolIR : hasBool SetUniverseIR
  hasBoolIR .hasBool.BoolU   = BoolC
  hasBoolIR .hasBool.BoolIso = invIso LiftIso

  hasℕIR : hasℕ SetUniverseIR
  hasℕIR .hasℕ.NatU   = NatC
  hasℕIR .hasℕ.NatIso = invIso LiftIso
