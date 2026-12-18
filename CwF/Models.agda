module CwF.Models where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Powerset using (ℙ; _∈_; _⊆_)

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

-- | Type formers and theories

-- The type formers that a type theory can have
data TypeFormer : Type where
  Π-types Σ-types ⊥-type Unit-type Bool-type Nat-type Eq-types Id-types : TypeFormer

-- A type theory is a collection of type formers
TypeTheory : Type₁
TypeTheory = ℙ TypeFormer

-- The type theory t has the type former f
Has : TypeTheory → TypeFormer → Type
Has t f = f ∈ t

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

-- A model of t over the category C: a CwF with the type formers of t
record Model (C : Category ℓOb ℓHom) (t : TypeTheory) (ℓTy ℓTm : Level)
       : Type (ℓ-suc (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))) where

  no-eta-equality

  field
    cwf : Algebraic.CwF C ℓTy ℓTm
    str : (f : TypeFormer) → Has t f → Structure f cwf

-- A model of a theory is a model of every theory with fewer type formers
reduce : {C : Category ℓOb ℓHom} {t t' : TypeTheory}
       → t ⊆ t' → Model C t' ℓTy ℓTm → Model C t ℓTy ℓTm
reduce i M .Model.cwf     = M .Model.cwf
reduce i M .Model.str f w = M .Model.str f (i f w)
