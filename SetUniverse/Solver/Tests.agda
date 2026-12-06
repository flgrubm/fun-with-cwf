-- Tests for the `solveCode` macro.  The inductive-recursive universe is the
-- right test bed: it is the only instance providing all four structures, and
-- its `El` *computes* to Σ, Π, _≡_ and Unit*, so it also checks that the solver
-- matches the goal unreduced instead of unfolding `El`.
module SetUniverse.Solver.Tests where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import SetUniverse.Base
open import SetUniverse.Properties
open import SetUniverse.Solver
open import Utils.InductiveRecursiveUniverse hiding (El; isSetU)
open import SetUniverse.Instances.InductiveRecursiveUniverse

private
  variable ℓ : Level

module _ {ℓ : Level} where
  private
    IR = SetUniverseIR {ℓ}
  open SetUniverse IR hiding (U)

  -- Unit
  _ : IR hasCodeFor Unit
  _ = solveCode hasUnitIR

  -- El: must win over unfolding `El (Sig A B)` to a Σ
  _ : (A : U) → IR hasCodeFor (El A)
  _ = λ A → solveCode ε

  _ : (A : U) (B : El A → U) → IR hasCodeFor (El (Sig A B))
  _ = λ A B → solveCode ε

  -- Σ, with the binder path and two `El` leaves
  _ : (A : U) (B : El A → U) → IR hasCodeFor (Σ[ x ∈ El A ] El (B x))
  _ = λ A B → solveCode hasΣIR

  -- Π
  _ : (A : U) (B : El A → U) → IR hasCodeFor ((x : El A) → El (B x))
  _ = λ A B → solveCode hasΠIR

  -- ≡
  _ : (A : U) (a b : El A) → IR hasCodeFor (a ≡ b)
  _ = λ A a b → solveCode hasEqIR

  -- Everything at once, three deep
  _ : (A : U) (B : El A → U)
    → IR hasCodeFor (Σ[ x ∈ El A ] ((y : El (B x)) → Σ[ _ ∈ Unit ] (y ≡ y)))
  _ = λ A B → solveCode (hasΣIR {ℓ} ◂ hasΠIR {ℓ} ◂ hasEqIR {ℓ} ◂ hasUnitIR {ℓ} ◂ ε)

-- Atom hints.  `X` is opaque, so the only way in is the hint `hX`; the Σ case
-- additionally uses it *underneath* a binder, which is what exercises `raise`.
module _ {ℓU ℓEl : Level} (SU : SetUniverse ℓU ℓEl)
         (hasΣSU : hasΣ SU) (hasEqSU : hasEq SU)
         {ℓX : Level} {X : Type ℓX} (hX : SU hasCodeFor X)
         where

  _ : SU hasCodeFor X
  _ = solveCode hX

  _ : (a b : X) → SU hasCodeFor (a ≡ b)
  _ = λ a b → solveCode (hasEqSU ◂ hX ◂ ε)

  _ : SU hasCodeFor (Σ[ _ ∈ X ] X)
  _ = solveCode (hasΣSU ◂ hX ◂ ε)

  _ : SU hasCodeFor (Σ[ a ∈ X ] Σ[ b ∈ X ] (a ≡ b))
  _ = solveCode (hasΣSU ◂ hasEqSU ◂ hX ◂ ε)

-- A Π-shaped hint, instantiated against a concrete instance of its conclusion.
module _ {ℓU ℓEl : Level} (SU : SetUniverse ℓU ℓEl)
         (hasΣSU : hasΣ SU)
         {ℓX : Level} {X : Type ℓX} {P : X → X → Type ℓX}
         (hX : SU hasCodeFor X) (hP : ∀ x y → SU hasCodeFor (P x y))
         where

  _ : (a : X) → SU hasCodeFor (P a a)
  _ = λ a → solveCode (hX ◂ hP ◂ ε)

  _ : SU hasCodeFor (Σ[ a ∈ X ] Σ[ b ∈ X ] P a b)
  _ = solveCode (hasΣSU ◂ hX ◂ hP ◂ ε)
