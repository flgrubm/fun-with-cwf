-- Morphisms of models: morphisms of CwFs preserving all the type formers
module ACwF.Morphism.Models where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Models
open import ACwF.Morphism.Base
open import ACwF.Morphism.Pi
open import ACwF.Morphism.Sigma
open import ACwF.Morphism.Empty
open import ACwF.Morphism.Unit
open import ACwF.Morphism.Bool
open import ACwF.Morphism.Nat
open import ACwF.Morphism.Id
open import ACwF.Morphism.Eq

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'} where

  -- Morphisms of models of the core
  record TT₀-Morphism (M : TT₀ C ℓTy ℓTm) (N : TT₀ D ℓTy' ℓTm') : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    private
      module M = TT₀ M
      module N = TT₀ N

    field
      cwfMor  : CwFMorphism C D M.cwf N.cwf
      Πmor    : Π-Morphism cwfMor M.Πs N.Πs
      Σmor    : Σ-Morphism cwfMor M.Σs N.Σs
      ⊥mor    : ⊥-Morphism cwfMor M.⊥s N.⊥s
      Unitmor : Unit-Morphism cwfMor M.Units N.Units
      Boolmor : Bool-Morphism cwfMor M.Bools N.Bools
      Natmor  : Nat-Morphism cwfMor M.Nats N.Nats

    open CwFMorphism cwfMor public
    open Π-Morphism Πmor public
    open Σ-Morphism Σmor public
    open ⊥-Morphism ⊥mor public
    open Unit-Morphism Unitmor public
    open Bool-Morphism Boolmor public
    open Nat-Morphism Natmor public

  -- Morphisms of models of intensional type theory
  record ITT₀-Morphism (M : ITT₀ C ℓTy ℓTm) (N : ITT₀ D ℓTy' ℓTm') : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    private
      module M = ITT₀ M
      module N = ITT₀ N

    field
      coreMor : TT₀-Morphism M.core N.core

    open TT₀-Morphism coreMor public

    field
      Idmor : Id-Morphism cwfMor M.Ids N.Ids

    open Id-Morphism Idmor public

  -- Morphisms of models of extensional type theory
  record ETT₀-Morphism (M : ETT₀ C ℓTy ℓTm) (N : ETT₀ D ℓTy' ℓTm') : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    private
      module M = ETT₀ M
      module N = ETT₀ N

    field
      coreMor : TT₀-Morphism M.core N.core

    open TT₀-Morphism coreMor public

    field
      Eqmor : Eq-Morphism cwfMor M.Eqs N.Eqs

    open Eq-Morphism Eqmor public

  -- Morphisms of models of a theory
  Model-Morphism : (t : Theory) → Model C t ℓTy ℓTm → Model D t ℓTy' ℓTm' → Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm')))))))
  Model-Morphism tt₀  = TT₀-Morphism
  Model-Morphism itt₀ = ITT₀-Morphism
  Model-Morphism ett₀ = ETT₀-Morphism
