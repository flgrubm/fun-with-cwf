-- The category of models of a theory over categories whose objects form a
-- set.  (Without that, morphisms of models do not form a set: the action on
-- contexts and the paths `preserves⟨⟩` and `preserves▹` are data in the
-- objects of the target.)
module ACwF.Models.Category where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Embedding
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Functor.Properties using (isSetFunctor)

open import ACwF.Base
open import ACwF.Models
open import ACwF.Morphism.Base
open import ACwF.Morphism.Path
open import ACwF.Morphism.Pi
open import ACwF.Morphism.Sigma
open import ACwF.Morphism.Empty
open import ACwF.Morphism.Unit
open import ACwF.Morphism.Bool
open import ACwF.Morphism.Nat
open import ACwF.Morphism.Id
open import ACwF.Morphism.Eq
open import ACwF.Morphism.Models
open import ACwF.Morphism.Compose

open Category
open Functor
open CwFMorphism

-- | Morphisms of CwFs

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (isSetD : isSet (D .ob)) where

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y

    -- the part of a morphism that determines it (`CwFMorphism≡`), which lives
    -- in a set
    Data : Type _
    Data = Σ[ c ∈ Functor C D ] Σ[ ty ∈ (∀ Γ → X.Ty Γ → Y.Ty (c .F-ob Γ)) ]
             (∀ Γ A → X.Tm Γ A → Y.Tm (c .F-ob Γ) (ty Γ A))
           × (c .F-ob (X.⟨⟩ .fst) ≡ Y.⟨⟩ .fst)
           × (∀ Γ A → c .F-ob (Γ X.▹ A) ≡ c .F-ob Γ Y.▹ ty Γ A)

    isSetData : isSet Data
    isSetData =
      isSetΣ (isSetFunctor isSetD) λ c → isSetΣ (isSetΠ2 λ _ _ → Y.isSetTy _) λ ty →
        isSet× (isSetΠ3 λ _ _ _ → Y.isSetTm _ _)
               (isSet× (isProp→isSet (isSetD _ _)) (isSetΠ2 λ _ _ → isProp→isSet (isSetD _ _)))

    toData : CwFMorphism C D X Y → Data
    toData F = F .ctxMorph , (λ _ → F .tyMorph) , (λ _ _ → F .tmMorph) , F .preserves⟨⟩ , F .preserves▹

    toData-inj : {F G : CwFMorphism C D X Y} → toData F ≡ toData G → F ≡ G
    toData-inj {F} {G} e =
      CwFMorphism≡ F G (λ i → e i .fst) (λ A i → e i .snd .fst _ A) (λ a i → e i .snd .snd .fst _ _ a)
                   (λ i → e i .snd .snd .snd .fst) (λ Γ A i → e i .snd .snd .snd .snd Γ A)

  -- They form a set
  isSetCwFMorphism : isSet (CwFMorphism C D X Y)
  isSetCwFMorphism = Embedding-into-isSet→isSet (toData , injEmbedding isSetData toData-inj) isSetData

  -- Composition is unital
  module _ (F : CwFMorphism C D X Y) where

    compCwF-idL : compCwF isSetD (idCwF Y) F ≡ F
    compCwF-idL = CwFMorphism≡ _ _ (Functor≡ (λ _ → refl) (λ _ → refl)) (λ _ → refl) (λ _ → refl)
                    (isProp→PathP (λ _ → isSetD _ _) _ _)
                    (λ _ _ → isProp→PathP (λ _ → isSetD _ _) _ _)

    compCwF-idR : compCwF isSetD F (idCwF X) ≡ F
    compCwF-idR = CwFMorphism≡ _ _ (Functor≡ (λ _ → refl) (λ _ → refl)) (λ _ → refl) (λ _ → refl)
                    (isProp→PathP (λ _ → isSetD _ _) _ _)
                    (λ _ _ → isProp→PathP (λ _ → isSetD _ _) _ _)

-- ... and associative
module _ {ℓC ℓC' ℓD ℓD' ℓE ℓE' ℓW ℓW' ℓTyX ℓTmX ℓTyY ℓTmY ℓTyZ ℓTmZ ℓTyV ℓTmV : Level}
         {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'} {W : Category ℓW ℓW'}
         {X : Algebraic.CwF C ℓTyX ℓTmX} {Y : Algebraic.CwF D ℓTyY ℓTmY}
         {Z : Algebraic.CwF E ℓTyZ ℓTmZ} {V : Algebraic.CwF W ℓTyV ℓTmV}
         (isSetE : isSet (E .ob)) (isSetW : isSet (W .ob))
         (H : CwFMorphism E W Z V) (G : CwFMorphism D E Y Z) (F : CwFMorphism C D X Y) where

  compCwF-assoc : compCwF isSetW H (compCwF isSetE G F) ≡ compCwF isSetW (compCwF isSetW H G) F
  compCwF-assoc = CwFMorphism≡ _ _ (Functor≡ (λ _ → refl) (λ _ → refl)) (λ _ → refl) (λ _ → refl)
                    (isProp→PathP (λ _ → isSetW _ _) _ _)
                    (λ _ _ → isProp→PathP (λ _ → isSetW _ _) _ _)

-- | Morphisms of models

-- They form a set if the objects of the target do
isSetModel-Morphism : {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
                      {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'} {t : Theory}
                      {M : Model C t ℓTy ℓTm} {N : Model D t ℓTy' ℓTm'}
                    → isSet (D .ob) → isSet (Model-Morphism t M N)
isSetModel-Morphism isSetD =
  Embedding-into-isSet→isSet
    (Model-Morphism.cwfMor , injEmbedding (isSetCwFMorphism isSetD) Model-Morphism≡)
    (isSetCwFMorphism isSetD)

open Model
open Model-Morphism

-- Identities
idModel : {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} {t : Theory}
        → isSet (C .ob) → (M : Model C t ℓTy ℓTm) → Model-Morphism t M M
idModel isSetC M .cwfMor  = idCwF (M .cwf)
idModel isSetC M .Unitmor = idUnit isSetC (M .Units)
idModel isSetC M .Πmor    = idΠ isSetC (M .Πs)
idModel isSetC M .⊥mor    = id⊥ isSetC (M .⊥s)
idModel isSetC M .Boolmor = idBool isSetC (M .Bools)
idModel isSetC M .Natmor  = idNat isSetC (M .Nats)
idModel isSetC M .Σmor    = idΣ isSetC (M .Σs)
idModel isSetC M .Eqmor w = idEq isSetC (M .Eqs w)
idModel isSetC M .Idmor w = idId isSetC (M .Ids w)

-- Composition.  (The morphism of CwFs is a named definition in a module with
-- the two morphisms as parameters: with `compCwF …` in its place, checking
-- the remaining fields takes forty times as long.)
module _ {ℓC ℓC' ℓD ℓD' ℓE ℓE' ℓTyX ℓTmX ℓTyY ℓTmY ℓTyZ ℓTmZ : Level}
         {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'} {t : Theory}
         {L : Model C t ℓTyX ℓTmX} {M : Model D t ℓTyY ℓTmY} {N : Model E t ℓTyZ ℓTmZ}
         (isSetE : isSet (E .ob)) (G : Model-Morphism t M N) (F : Model-Morphism t L M) where

  private
    GF = compCwF isSetE (G .cwfMor) (F .cwfMor)

  compModel : Model-Morphism t L N
  compModel .cwfMor  = GF
  compModel .Unitmor = compUnit isSetE (G .cwfMor) (F .cwfMor) (G .Unitmor) (F .Unitmor)
  compModel .Πmor    = compΠ isSetE (G .cwfMor) (F .cwfMor) (G .Πmor) (F .Πmor)
  compModel .⊥mor    = comp⊥ isSetE (G .cwfMor) (F .cwfMor) (G .⊥mor) (F .⊥mor)
  compModel .Boolmor = compBool isSetE (G .cwfMor) (F .cwfMor) (G .Boolmor) (F .Boolmor)
  compModel .Natmor  = compNat isSetE (G .cwfMor) (F .cwfMor) (G .Natmor) (F .Natmor)
  compModel .Σmor    = compΣ isSetE (G .cwfMor) (F .cwfMor) (G .Σmor) (F .Σmor)
  compModel .Eqmor w = compEq isSetE (G .cwfMor) (F .cwfMor) (G .Eqmor w) (F .Eqmor w)
  compModel .Idmor w = compId isSetE (G .cwfMor) (F .cwfMor) (G .Idmor w) (F .Idmor w)

-- | The category

-- A model of `t` over a category whose objects form a set
record StrictModel (t : Theory) (ℓOb ℓHom ℓTy ℓTm : Level)
       : Type (ℓ-suc (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))) where
  no-eta-equality
  field
    cat     : Category ℓOb ℓHom
    isSetOb : isSet (cat .ob)
    model   : Model cat t ℓTy ℓTm

open StrictModel

-- The models of `t` over categories with a set of objects, and their
-- morphisms.  (The objects are records without η, so they are not determined
-- by the morphisms and are given explicitly.)
MODELS : (t : Theory) (ℓOb ℓHom ℓTy ℓTm : Level)
       → Category (ℓ-suc (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm)))
                  (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))
MODELS t ℓOb ℓHom ℓTy ℓTm .ob                   = StrictModel t ℓOb ℓHom ℓTy ℓTm
MODELS t ℓOb ℓHom ℓTy ℓTm .Hom[_,_] M N         = Model-Morphism t (M .model) (N .model)
MODELS t ℓOb ℓHom ℓTy ℓTm .id {M}               = idModel (M .isSetOb) (M .model)
MODELS t ℓOb ℓHom ℓTy ℓTm ._⋆_ {z = N} f g      = compModel (N .isSetOb) g f
MODELS t ℓOb ℓHom ℓTy ℓTm .⋆IdL {y = N} f       =
  Model-Morphism≡ (compCwF-idR (N .isSetOb) (f .cwfMor))
MODELS t ℓOb ℓHom ℓTy ℓTm .⋆IdR {y = N} f       =
  Model-Morphism≡ (compCwF-idL (N .isSetOb) (f .cwfMor))
MODELS t ℓOb ℓHom ℓTy ℓTm .⋆Assoc {z = M} {w = N} f g h =
  Model-Morphism≡ (compCwF-assoc (M .isSetOb) (N .isSetOb) (h .cwfMor) (g .cwfMor) (f .cwfMor))
MODELS t ℓOb ℓHom ℓTy ℓTm .isSetHom {y = N}     = isSetModel-Morphism (N .isSetOb)
