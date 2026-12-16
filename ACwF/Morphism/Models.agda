-- Morphisms of models: morphisms of CwFs preserving all the type formers
module ACwF.Morphism.Models where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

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

  -- A morphism of models of `t`: a morphism of CwFs that preserves the type
  -- formers
  record Model-Morphism (t : Theory) (M : Model C t ℓTy ℓTm) (N : Model D t ℓTy' ℓTm')
         : Type (ℓ-max (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))
                       (ℓ-max (ℓ-max ℓOb' ℓHom') (ℓ-max ℓTy' ℓTm'))) where

    no-eta-equality

    private
      module M = Model M
      module N = Model N

    field
      cwfMor  : CwFMorphism C D M.cwf N.cwf
      Unitmor : Unit-Morphism cwfMor M.Units N.Units
      Πmor    : Π-Morphism cwfMor M.Πs N.Πs
      ⊥mor    : ⊥-Morphism cwfMor M.⊥s N.⊥s
      Boolmor : Bool-Morphism cwfMor M.Bools N.Bools
      Natmor  : Nat-Morphism cwfMor M.Nats N.Nats
      Σmor    : Σ-Morphism cwfMor M.Σs N.Σs
      Eqmor   : (w : HasEq t) → Eq-Morphism cwfMor (M.Eqs w) (N.Eqs w)
      Idmor   : (w : HasId t) → Id-Morphism cwfMor (M.Ids w) (N.Ids w)

  open Model-Morphism

  -- Two of them are equal as soon as their morphisms of CwFs are: preserving
  -- a type former is a property
  Model-Morphism≡ : {t : Theory} {M : Model C t ℓTy ℓTm} {N : Model D t ℓTy' ℓTm'}
                    {f g : Model-Morphism t M N} → f .cwfMor ≡ g .cwfMor → f ≡ g
  Model-Morphism≡ {M = M} {N} {f} {g} c = path
    where
      module M = Model M
      module N = Model N

      path : f ≡ g
      path i .cwfMor  = c i
      path i .Unitmor =
        isProp→PathP (λ i → isPropUnit-Morphism (c i) M.Units N.Units) (f .Unitmor) (g .Unitmor) i
      path i .Πmor    = isProp→PathP (λ i → isPropΠ-Morphism (c i) M.Πs N.Πs) (f .Πmor) (g .Πmor) i
      path i .⊥mor    = isProp→PathP (λ i → isProp⊥-Morphism (c i) M.⊥s N.⊥s) (f .⊥mor) (g .⊥mor) i
      path i .Boolmor =
        isProp→PathP (λ i → isPropBool-Morphism (c i) M.Bools N.Bools) (f .Boolmor) (g .Boolmor) i
      path i .Natmor  =
        isProp→PathP (λ i → isPropNat-Morphism (c i) M.Nats N.Nats) (f .Natmor) (g .Natmor) i
      path i .Σmor    = isProp→PathP (λ i → isPropΣ-Morphism (c i) M.Σs N.Σs) (f .Σmor) (g .Σmor) i
      path i .Eqmor   =
        isProp→PathP (λ i → isPropΠ λ w → isPropEq-Morphism (c i) (M.Eqs w) (N.Eqs w))
                     (f .Eqmor) (g .Eqmor) i
      path i .Idmor   =
        isProp→PathP (λ i → isPropΠ λ w → isPropId-Morphism (c i) (M.Ids w) (N.Ids w))
                     (f .Idmor) (g .Idmor) i
