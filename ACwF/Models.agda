module ACwF.Models where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Unit using (Unit; tt)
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

-- A model of the theory `t` over the category `C`: a CwF with Π, Σ, ⊥, Unit,
-- Bool and Nat, and no universes, with identity types if `t` has them and
-- equality types (identity types with equality reflection) if `t` has them
record Model {ℓOb ℓHom : Level} (C : Category ℓOb ℓHom) (t : Theory) (ℓTy ℓTm : Level)
       : Type (ℓ-suc (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))) where

  no-eta-equality

  field
    cwf   : Algebraic.CwF C ℓTy ℓTm
    Πs    : Π-Structure cwf
    Σs    : Σ-Structure cwf
    ⊥s    : ⊥-Structure cwf
    Units : Unit-Structure cwf
    Bools : Bool-Structure cwf
    Nats  : Nat-Structure cwf
    Eqs   : HasEq t → Eq-Structure cwf
    Ids   : HasId t → Id-Structure cwf

-- TODO: define ITT₁ and ETT₁ with one universe closed under the type formers

-- TODO (maybe): define ITT and ETT with a hierarchy of universes closed under type formers

module _ {ℓOb ℓHom : Level} (C : Category ℓOb ℓHom) (ℓTy ℓTm : Level) where

  -- The core, intensional and extensional type theory
  TT₀ ITT₀ ETT₀ : Type (ℓ-suc (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm)))
  TT₀  = Model C tt₀ ℓTy ℓTm
  ITT₀ = Model C itt₀ ℓTy ℓTm
  ETT₀ = Model C ett₀ ℓTy ℓTm

  -- Every model of extensional type theory is a model of intensional type theory
  ETT₀→ITT₀ : ETT₀ → ITT₀
  ETT₀→ITT₀ M .Model.cwf   = M .Model.cwf
  ETT₀→ITT₀ M .Model.Πs    = M .Model.Πs
  ETT₀→ITT₀ M .Model.Σs    = M .Model.Σs
  ETT₀→ITT₀ M .Model.⊥s    = M .Model.⊥s
  ETT₀→ITT₀ M .Model.Units = M .Model.Units
  ETT₀→ITT₀ M .Model.Bools = M .Model.Bools
  ETT₀→ITT₀ M .Model.Nats  = M .Model.Nats
  ETT₀→ITT₀ M .Model.Eqs ()
  ETT₀→ITT₀ M .Model.Ids _ = Eq→Id (M .Model.Eqs tt)
