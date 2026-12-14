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

  open TT₀-Morphism
  open ITT₀-Morphism
  open ETT₀-Morphism

  -- Morphisms of models are equal as soon as their morphisms of CwFs are:
  -- preserving the type formers is a property
  TT₀-Morphism≡ : {M : TT₀ C ℓTy ℓTm} {N : TT₀ D ℓTy' ℓTm'} {f g : TT₀-Morphism M N}
                → f .cwfMor ≡ g .cwfMor → f ≡ g
  TT₀-Morphism≡ {M} {N} {f} {g} c i .cwfMor  = c i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Πmor    =
    isProp→PathP (λ i → isPropΠ-Morphism (c i) (M .TT₀.Πs) (N .TT₀.Πs)) (f .Πmor) (g .Πmor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Σmor    =
    isProp→PathP (λ i → isPropΣ-Morphism (c i) (M .TT₀.Σs) (N .TT₀.Σs)) (f .Σmor) (g .Σmor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .⊥mor    =
    isProp→PathP (λ i → isProp⊥-Morphism (c i) (M .TT₀.⊥s) (N .TT₀.⊥s)) (f .⊥mor) (g .⊥mor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Unitmor =
    isProp→PathP (λ i → isPropUnit-Morphism (c i) (M .TT₀.Units) (N .TT₀.Units))
                 (f .Unitmor) (g .Unitmor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Boolmor =
    isProp→PathP (λ i → isPropBool-Morphism (c i) (M .TT₀.Bools) (N .TT₀.Bools))
                 (f .Boolmor) (g .Boolmor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Natmor  =
    isProp→PathP (λ i → isPropNat-Morphism (c i) (M .TT₀.Nats) (N .TT₀.Nats)) (f .Natmor) (g .Natmor) i

  ITT₀-Morphism≡ : {M : ITT₀ C ℓTy ℓTm} {N : ITT₀ D ℓTy' ℓTm'} {f g : ITT₀-Morphism M N}
                 → f .coreMor ≡ g .coreMor → f ≡ g
  ITT₀-Morphism≡ c i .coreMor = c i
  ITT₀-Morphism≡ {M} {N} {f} {g} c i .Idmor   =
    isProp→PathP (λ i → isPropId-Morphism (c i .cwfMor) (M .ITT₀.Ids) (N .ITT₀.Ids))
                 (f .Idmor) (g .Idmor) i

  ETT₀-Morphism≡ : {M : ETT₀ C ℓTy ℓTm} {N : ETT₀ D ℓTy' ℓTm'} {f g : ETT₀-Morphism M N}
                 → f .coreMor ≡ g .coreMor → f ≡ g
  ETT₀-Morphism≡ c i .coreMor = c i
  ETT₀-Morphism≡ {M} {N} {f} {g} c i .Eqmor   =
    isProp→PathP (λ i → isPropEq-Morphism (c i .cwfMor) (M .ETT₀.Eqs) (N .ETT₀.Eqs))
                 (f .Eqmor) (g .Eqmor) i
