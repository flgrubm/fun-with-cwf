--Strict morphisms of models: morphisms of CwFs preserving all the type formers up to a path
module CwF.StrictMorphism.Models where

open import Agda.Primitive using (_⊔_)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Categories.Category

open import CwF.Base
open import CwF.Models
open import CwF.StrictMorphism.Base
open import CwF.StrictMorphism.Pi
open import CwF.StrictMorphism.Sigma
open import CwF.StrictMorphism.Empty
open import CwF.StrictMorphism.Unit
open import CwF.StrictMorphism.Bool
open import CwF.StrictMorphism.Nat
open import CwF.StrictMorphism.Eq
open import CwF.StrictMorphism.Id

module _ {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'} where

  -- What it is for a morphism of CwFs to preserve a type former
  Morphism : (f : TypeFormer) (F : CwFMorphism C D X Y) → Structure f X → Structure f Y
           → Type (ℓOb ⊔ ℓHom ⊔ ℓOb' ⊔ ℓHom' ⊔ ℓTy ⊔ ℓTm ⊔ ℓTy' ⊔ ℓTm')
  Morphism Π-types   = Π-Morphism
  Morphism Σ-types   = Σ-Morphism
  Morphism ⊥-type    = ⊥-Morphism
  Morphism Unit-type = Unit-Morphism
  Morphism Bool-type = Bool-Morphism
  Morphism Nat-type  = Nat-Morphism
  Morphism Eq-types  = Eq-Morphism
  Morphism Id-types  = Id-Morphism

  -- ... which is a property
  isPropMorphism : (f : TypeFormer) (F : CwFMorphism C D X Y)
                   (SX : Structure f X) (SY : Structure f Y)
                 → isProp (Morphism f F SX SY)
  isPropMorphism Π-types   = isPropΠ-Morphism
  isPropMorphism Σ-types   = isPropΣ-Morphism
  isPropMorphism ⊥-type    = isProp⊥-Morphism
  isPropMorphism Unit-type = isPropUnit-Morphism
  isPropMorphism Bool-type = isPropBool-Morphism
  isPropMorphism Nat-type  = isPropNat-Morphism
  isPropMorphism Eq-types  = isPropEq-Morphism
  isPropMorphism Id-types  = isPropId-Morphism

module _ {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'} where

  record Model-Morphism (t : TypeTheory) (M : Model C t ℓTy ℓTm) (N : Model D t ℓTy' ℓTm')
         : Type (ℓOb ⊔ ℓHom ⊔ ℓOb' ⊔ ℓHom' ⊔ ℓTy ⊔ ℓTm ⊔ ℓTy' ⊔ ℓTm') where

    no-eta-equality

    private
      module M = Model M
      module N = Model N

    field
      cwfMor : CwFMorphism C D M.cwf N.cwf
      mor    : (f : TypeFormer) (w : Has t f) → Morphism f cwfMor (M.str f w) (N.str f w)

    Πmor    = mor Π-types
    Σmor    = mor Σ-types
    ⊥mor    = mor ⊥-type
    Unitmor = mor Unit-type
    Boolmor = mor Bool-type
    Natmor  = mor Nat-type
    Eqmor   = mor Eq-types
    Idmor   = mor Id-types

  open Model-Morphism

  -- Two of them are equal as soon as their morphisms of CwFs are:
  -- preserving a type former is a property
  Model-Morphism≡ : {t : TypeTheory} {M : Model C t ℓTy ℓTm} {N : Model D t ℓTy' ℓTm'}
                    {F G : Model-Morphism t M N} → F .cwfMor ≡ G .cwfMor → F ≡ G
  Model-Morphism≡ c i .cwfMor = c i
  Model-Morphism≡ {M = M} {N} {F} {G} c i .mor f w =
    isProp→PathP (λ i → isPropMorphism f (c i) (M .Model.str f w) (N .Model.str f w))
                 (F .mor f w) (G .mor f w) i
