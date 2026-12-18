module CwF.Models where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Powerset using (ℙ; _∈_; _⊆_)

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Pi
open import CwF.PiWithoutEta
open import CwF.Sigma
open import CwF.Empty
open import CwF.Unit
open import CwF.Bool
open import CwF.Nat
open import CwF.Id
open import CwF.Eq

-- | Type formers

-- The type formers that a type theory can have
data TypeFormer : Type where
  Π-types Σ-types ⊥-type Unit-type Bool-type Nat-type Eq-types Id-types : TypeFormer
  -- function types without the η-rule
  Π-types-without-η : TypeFormer

TypeFormers : Type₁
TypeFormers = ℙ TypeFormer

-- | Models

private
  variable
    ℓOb ℓHom ℓTy ℓTm : Level

-- What it means for a CwF to have a type former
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
Structure Π-types-without-η = ΠWithoutEta-Structure

-- A model over the category C: a CwF with the type formers of fs
record Model (C : Category ℓOb ℓHom) (fs : TypeFormers) (ℓTy ℓTm : Level)
       : Type (ℓ-suc (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))) where

  no-eta-equality

  field
    cwf : Algebraic.CwF C ℓTy ℓTm
    str : (f : TypeFormer) → f ∈ fs → Structure f cwf

-- A model of a theory is a model of every theory with fewer type formers
reduce : {C : Category ℓOb ℓHom} {t t' : TypeFormers}
       → t ⊆ t' → Model C t' ℓTy ℓTm → Model C t ℓTy ℓTm
reduce i M .Model.cwf     = M .Model.cwf
reduce i M .Model.str f w = M .Model.str f (i f w)
