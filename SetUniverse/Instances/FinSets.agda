module SetUniverse.Instances.FinSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv

open import Cubical.Data.Unit
open import Cubical.Data.SumFin
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (Bool ; true ; false ; Bool→Type)
open import Cubical.Data.Nat.Properties using (+-zero ; ·-identityʳ)

open import SetUniverse.Base

open SetUniverse

module _ where
  SetUniverseℕ : SetUniverse ℓ-zero ℓ-zero
  SetUniverseℕ .U      = ℕ
  SetUniverseℕ .isSetU = isSetℕ
  SetUniverseℕ .El n      = Fin n
  SetUniverseℕ .isSetEl n = isSetFin {k = n}

  hasUnitℕ : hasUnit SetUniverseℕ
  hasUnitℕ .hasUnit.UnitU   = 1
  hasUnitℕ .hasUnit.UnitIso = isContr→Iso isContrSumFin1 isContrUnit*

  hasΣℕ : hasΣ SetUniverseℕ
  hasΣℕ .hasΣ.SigmaU _     = totalSum
  hasΣℕ .hasΣ.SigmaIso _ _ = equivToIso (invEquiv (SumFinΣ≃ _ _))


  hasΠℕ : hasΠ SetUniverseℕ
  hasΠℕ .hasΠ.PiU _     = totalProd
  hasΠℕ .hasΠ.PiIso _ _ = equivToIso (invEquiv (SumFinΠ≃ _ _))

  has⊥ℕ : has⊥ SetUniverseℕ
  has⊥ℕ .has⊥.EmptyU   = 0
  has⊥ℕ .has⊥.EmptyIso = idIso

  hasBoolℕ : hasBool SetUniverseℕ
  hasBoolℕ .hasBool.BoolU   = 2
  hasBoolℕ .hasBool.BoolIso = equivToIso SumFin2≃Bool

  -- the truth value `b` as a finite set
  Bool→ℕ≃ : (b : Bool)
          → ----------------------------
            Fin (Bool→ℕ b) ≃ Bool→Type b
  Bool→ℕ≃ true  = Fin1≃Unit
  Bool→ℕ≃ false = idEquiv _

  hasEqℕ : hasEq SetUniverseℕ
  hasEqℕ .hasEq.EqU n a b   = Bool→ℕ (SumFin≡ n a b)
  hasEqℕ .hasEq.EqIso n a b = equivToIso (compEquiv (Bool→ℕ≃ _) (invEquiv (SumFin≡≃ n a b)))

  -- | The decidable propositions form an internal universe: the codes are `Fin 2`,
  -- decoding to the sizes `0` and `1`.
  decodeProp : Fin 2 → ℕ
  decodeProp fzero        = 0
  decodeProp (fsuc fzero) = 1

  hasUniverseℕ : hasUniverse SetUniverseℕ
  hasUniverseℕ .hasUniverse.Univ   = 2
  hasUniverseℕ .hasUniverse.decode = decodeProp

  -- Π over a proposition: the true proposition over the false one, the single fibre over the true one
  piProp : (c : Fin 2) → (Fin (decodeProp c) → Fin 2) → Fin 2
  piProp fzero        _ = fsuc fzero
  piProp (fsuc fzero) d = d fzero

  -- `piProp` decodes to the product of the decodings
  decode-piProp : (c : Fin 2) (d : Fin (decodeProp c) → Fin 2)
                → -------------------------------------------------------------
                  decodeProp (piProp c d) ≡ totalProd (λ x → decodeProp (d x))
  decode-piProp fzero        _ = refl
  decode-piProp (fsuc fzero) d = sym (·-identityʳ (decodeProp (d fzero)))

  -- Σ over a proposition: the false proposition over the false one, the single fibre over the true one
  sigProp : (c : Fin 2) → (Fin (decodeProp c) → Fin 2) → Fin 2
  sigProp fzero        _ = fzero
  sigProp (fsuc fzero) d = d fzero

  -- `sigProp` decodes to the sum of the decodings
  decode-sigProp : (c : Fin 2) (d : Fin (decodeProp c) → Fin 2)
                 → -----------------------------------------------------------
                   decodeProp (sigProp c d) ≡ totalSum (λ x → decodeProp (d x))
  decode-sigProp fzero        _ = refl
  decode-sigProp (fsuc fzero) d = sym (+-zero (decodeProp (d fzero)))

  hasUniverseΠℕ : hasUniverseΠ SetUniverseℕ hasUniverseℕ hasΠℕ
  hasUniverseΠℕ .hasUniverseΠ.piU        = piProp
  hasUniverseΠℕ .hasUniverseΠ.decode-piU = decode-piProp

  hasUniverseΣℕ : hasUniverseΣ SetUniverseℕ hasUniverseℕ hasΣℕ
  hasUniverseΣℕ .hasUniverseΣ.sigU        = sigProp
  hasUniverseΣℕ .hasUniverseΣ.decode-sigU = decode-sigProp
