module ACwF.Model where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Pi
open import ACwF.Sigma
open import ACwF.Empty
open import ACwF.Unit
open import ACwF.Bool
open import ACwF.Nat
open import ACwF.Id

module _ {ℓOb ℓHom : Level} (C : Category ℓOb ℓHom) where

  open Algebraic C

  -- A model of type theory with Π, Σ, ⊥, Unit, Bool and intensional identity types
  record Model (ℓTy ℓTm : Level) : Type (ℓ-suc (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm)))) where

    no-eta-equality

    field
      cwf   : CwF ℓTy ℓTm
      Πs    : Π-Structure cwf
      Σs    : Σ-Structure cwf
      ⊥s    : ⊥-Structure cwf
      Units : Unit-Structure cwf
      Bools : Bool-Structure cwf
      Nats  : Nat-Structure cwf
      Ids   : Id-Structure cwf

    open CwF cwf public
    open Π-Structure Πs public
    open Σ-Structure Σs public
    open ⊥-Structure ⊥s public
    open Unit-Structure Units public
    open Bool-Structure Bools public
    open Nat-Structure Nats public
    open Id-Structure Ids public
