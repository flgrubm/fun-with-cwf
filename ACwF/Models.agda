module ACwF.Models where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Unit using (Unit)
import Cubical.Data.Empty as Empty

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Pi
open import ACwF.Sigma
open import ACwF.Empty
open import ACwF.Unit
open import ACwF.Bool
open import ACwF.Nat
open import ACwF.Id
open import ACwF.Eq
open import ACwF.EqToId

-- The theories that have models below: the core (no equality type), and
-- intensional and extensional type theory without universes
data Theory : Type where
  tt₀ itt₀ ett₀ : Theory

-- The theories with identity types, and those with equality types
HasId : Theory → Type
HasId tt₀  = Empty.⊥
HasId itt₀ = Unit
HasId ett₀ = Empty.⊥

HasEq : Theory → Type
HasEq tt₀  = Empty.⊥
HasEq itt₀ = Empty.⊥
HasEq ett₀ = Unit

module _ {ℓOb ℓHom : Level} (C : Category ℓOb ℓHom) where

  open Algebraic C

  -- The core: a model of type theory with Π, Σ, ⊥, Unit, Bool and Nat, but
  -- no equality type and no universes
  record TT₀ (ℓTy ℓTm : Level) : Type (ℓ-suc (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm)))) where

    no-eta-equality

    field
      cwf   : CwF ℓTy ℓTm
      Πs    : Π-Structure cwf
      Σs    : Σ-Structure cwf
      ⊥s    : ⊥-Structure cwf
      Units : Unit-Structure cwf
      Bools : Bool-Structure cwf
      Nats  : Nat-Structure cwf

    open CwF cwf public
    open Π-Structure Πs public
    open Σ-Structure Σs public
    open ⊥-Structure ⊥s public
    open Unit-Structure Units public
    open Bool-Structure Bools public
    open Nat-Structure Nats public

  -- Intensional type theory without universes: the core with identity types
  record ITT₀ (ℓTy ℓTm : Level) : Type (ℓ-suc (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm)))) where

    no-eta-equality

    field
      core : TT₀ ℓTy ℓTm

    open TT₀ core public

    field
      Ids : Id-Structure cwf

    open Id-Structure Ids public

  -- Extensional type theory without universes: the core with equality types
  -- (identity types with equality reflection)
  record ETT₀ (ℓTy ℓTm : Level) : Type (ℓ-suc (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm)))) where

    no-eta-equality

    field
      core : TT₀ ℓTy ℓTm

    open TT₀ core public

    field
      Eqs : Eq-Structure cwf

    open Eq-Structure Eqs public


-- TODO: define ITT₁ and ETT₁ with one universe closed under the type formers

-- TODO (maybe): define ITT and ETT with a hierarchy of universes closed under type formers

  -- Every model of extensional type theory is a model of intensional type theory
  ETT₀→ITT₀ : {ℓTy ℓTm : Level} → ETT₀ ℓTy ℓTm → ITT₀ ℓTy ℓTm
  ETT₀→ITT₀ M .ITT₀.core = M .ETT₀.core
  ETT₀→ITT₀ M .ITT₀.Ids  = Eq→Id (M .ETT₀.Eqs)

  -- The models of a theory
  Model : Theory → (ℓTy ℓTm : Level) → Type (ℓ-suc (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))))
  Model tt₀  = TT₀
  Model itt₀ = ITT₀
  Model ett₀ = ETT₀

  -- every model has an underlying model of the core
  Model→TT₀ : (t : Theory) {ℓTy ℓTm : Level} → Model t ℓTy ℓTm → TT₀ ℓTy ℓTm
  Model→TT₀ tt₀  M = M
  Model→TT₀ itt₀ M = M .ITT₀.core
  Model→TT₀ ett₀ M = M .ETT₀.core
