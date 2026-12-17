module CwF.Models where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.Foundations.Powerset using (ℙ; _∈_; _⊆_)

open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
import Cubical.Data.Empty as Empty

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Pi
open import CwF.Sigma
open import CwF.Empty
open import CwF.Unit
open import CwF.Bool
open import CwF.Nat
open import CwF.Id
open import CwF.Eq
open import CwF.EqToId

-- | Theories

-- The type formers that a theory can have
data TypeFormer : Type where
  Π-types Σ-types ⊥-type Unit-type Bool-type Nat-type Eq-types Id-types : TypeFormer

-- A theory is a set of type formers
TypeTheory : Type₁
TypeTheory = ℙ TypeFormer

-- The theory `t` has the type former `f`
Has : TypeTheory → TypeFormer → Type
Has t f = f ∈ t

private
  yes no : hProp ℓ-zero
  yes = Unit , isPropUnit
  no  = Empty.⊥ , Empty.isProp⊥

-- The core (no equality type), intensional and extensional type theory,
-- without universes
TT₀ ITT₀ ETT₀ : TypeTheory

TT₀ Eq-types = no
TT₀ Id-types = no
TT₀ _        = yes

ITT₀ Eq-types = no
ITT₀ _        = yes

ETT₀ Id-types = no
ETT₀ _        = yes

-- | Models

private
  variable
    ℓOb ℓHom ℓTy ℓTm : Level

-- What it is for a CwF to have a type former
Structure : {C : Category ℓOb ℓHom} → TypeFormer → Algebraic.CwF C ℓTy ℓTm
          → Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm)))
Structure Π-types   = Π-Structure
Structure Σ-types   = Σ-Structure
Structure ⊥-type    = ⊥-Structure
Structure Unit-type = Unit-Structure
Structure Bool-type = Bool-Structure
Structure Nat-type  = Nat-Structure
Structure Eq-types  = Eq-Structure
Structure Id-types  = Id-Structure

-- A model of the theory `t` over the category `C`: a CwF with the type
-- formers of `t` (and no universes)
record Model (C : Category ℓOb ℓHom) (t : TypeTheory) (ℓTy ℓTm : Level)
       : Type (ℓ-suc (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))) where

  no-eta-equality

  field
    cwf : Algebraic.CwF C ℓTy ℓTm
    str : (f : TypeFormer) → Has t f → Structure f cwf

  Πs    = str Π-types
  Σs    = str Σ-types
  ⊥s    = str ⊥-type
  Units = str Unit-type
  Bools = str Bool-type
  Nats  = str Nat-type
  Eqs   = str Eq-types
  Ids   = str Id-types

-- TODO: define ITT₁ and ETT₁ with one universe closed under the type formers

-- TODO (maybe): define ITT and ETT with a hierarchy of universes closed under type formers

-- A model of a theory is a model of every theory with fewer type formers
reduct : {C : Category ℓOb ℓHom} {t t' : TypeTheory}
       → t ⊆ t' → Model C t' ℓTy ℓTm → Model C t ℓTy ℓTm
reduct i M .Model.cwf     = M .Model.cwf
reduct i M .Model.str f w = M .Model.str f (i f w)

-- Every model of extensional type theory is a model of intensional type theory
ETT₀→ITT₀ : {C : Category ℓOb ℓHom} → Model C ETT₀ ℓTy ℓTm → Model C ITT₀ ℓTy ℓTm
ETT₀→ITT₀ M .Model.cwf             = M .Model.cwf
ETT₀→ITT₀ M .Model.str Π-types   w = M .Model.str Π-types w
ETT₀→ITT₀ M .Model.str Σ-types   w = M .Model.str Σ-types w
ETT₀→ITT₀ M .Model.str ⊥-type    w = M .Model.str ⊥-type w
ETT₀→ITT₀ M .Model.str Unit-type w = M .Model.str Unit-type w
ETT₀→ITT₀ M .Model.str Bool-type w = M .Model.str Bool-type w
ETT₀→ITT₀ M .Model.str Nat-type  w = M .Model.str Nat-type w
ETT₀→ITT₀ M .Model.str Id-types  _ = Eq→Id (M .Model.str Eq-types tt)
