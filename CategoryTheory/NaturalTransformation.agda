{-
  Natural transformations: the components, and a proof of isNatTrans.
-}
module CategoryTheory.NaturalTransformation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

open import CategoryTheory.Category
open import CategoryTheory.Functor

open CategoryStr
open isCategory
open Category
open FunctorStr
open isFunctor
open Functor

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

-- Naturality only mentions the data of the categories and of the functors
record isNatTrans {C : CategoryStr ℓC ℓC'} {D : CategoryStr ℓD ℓD'} (F G : FunctorStr C D)
                  (N-ob : (x : C .ob) → D .Hom[_,_] (F .F-ob x) (G .F-ob x)) :
                  Type (ℓ-max (ℓ-max ℓC ℓC') ℓD') where
  no-eta-equality
  field
    N-hom : {x y : C .ob} (f : C .Hom[_,_] x y)
          → D ._⋆_ (F .F-hom f) (N-ob y) ≡ D ._⋆_ (N-ob x) (G .F-hom f)

open isNatTrans

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} where

  record NatTrans (F G : Functor C D) : Type (ℓ-max (ℓ-max ℓC ℓC') ℓD') where
    no-eta-equality
    constructor natTrans
    field
      N-ob  : (x : C .str .ob) → D [ F .fun .F-ob x , G .fun .F-ob x ]
      isNat : isNatTrans (F .fun) (G .fun) N-ob

  open NatTrans

  opaque
    isPropIsNatTrans : (F G : Functor C D) (n : (x : C .str .ob) → D [ F .fun .F-ob x , G .fun .F-ob x ])
                     → isProp (isNatTrans (F .fun) (G .fun) n)
    isPropIsNatTrans F G n p q i .N-hom f = D .isCat .isSetHom _ _ (p .N-hom f) (q .N-hom f) i

  -- Identity and composition
  private opaque
    idTrans-hom : (F : Functor C D) {x y : C .str .ob} (f : C [ x , y ])
                → F .fun .F-hom f ⋆⟨ D ⟩ D .str .id ≡ D .str .id ⋆⟨ D ⟩ F .fun .F-hom f
    idTrans-hom F f = D .isCat .⋆IdR _ ∙ sym (D .isCat .⋆IdL _)

    seqTrans-hom : {F G H : Functor C D} (α : NatTrans F G) (β : NatTrans G H)
                   {x y : C .str .ob} (f : C [ x , y ])
                 → F .fun .F-hom f ⋆⟨ D ⟩ (α .N-ob y ⋆⟨ D ⟩ β .N-ob y)
                   ≡ (α .N-ob x ⋆⟨ D ⟩ β .N-ob x) ⋆⟨ D ⟩ H .fun .F-hom f
    seqTrans-hom α β f =
        sym (D .isCat .⋆Assoc _ _ _)
      ∙ cong (λ h → h ⋆⟨ D ⟩ β .N-ob _) (α .isNat .N-hom f)
      ∙ D .isCat .⋆Assoc _ _ _
      ∙ cong (λ h → α .N-ob _ ⋆⟨ D ⟩ h) (β .isNat .N-hom f)
      ∙ sym (D .isCat .⋆Assoc _ _ _)

  idTrans : (F : Functor C D) → NatTrans F F
  idTrans F .N-ob x         = D .str .id
  idTrans F .isNat .N-hom f = idTrans-hom F f

  seqTrans : {F G H : Functor C D} (α : NatTrans F G) (β : NatTrans G H) → NatTrans F H
  seqTrans α β .N-ob x         = α .N-ob x ⋆⟨ D ⟩ β .N-ob x
  seqTrans α β .isNat .N-hom f = seqTrans-hom α β f

  -- Equality of natural transformations
  makeNatTransPath : {F G : Functor C D} {α β : NatTrans F G} → α .N-ob ≡ β .N-ob → α ≡ β
  makeNatTransPath p i .N-ob = p i
  makeNatTransPath {F} {G} {α} {β} p i .isNat =
    isProp→PathP (λ j → isPropIsNatTrans F G (p j)) (α .isNat) (β .isNat) i

  makeNatTransPathP : {F F' G G' : Functor C D} {α : NatTrans F G} {β : NatTrans F' G'}
                      (p : F ≡ F') (q : G ≡ G')
                    → PathP (λ i → (x : C .str .ob) → D [ p i .fun .F-ob x , q i .fun .F-ob x ])
                            (α .N-ob) (β .N-ob)
                    → PathP (λ i → NatTrans (p i) (q i)) α β
  makeNatTransPathP p q P i .N-ob = P i
  makeNatTransPathP {α = α} {β = β} p q P i .isNat =
    isProp→PathP (λ j → isPropIsNatTrans (p j) (q j) (P j)) (α .isNat) (β .isNat) i

  opaque
    isSetNatTrans : {F G : Functor C D} → isSet (NatTrans F G)
    isSetNatTrans {F} {G} =
      isSetRetract to from ret
        (isSetΣSndProp (isSetΠ λ _ → D .isCat .isSetHom) (isPropIsNatTrans F G))
      where
        to : NatTrans F G → Σ[ n ∈ ((x : C .str .ob) → D [ F .fun .F-ob x , G .fun .F-ob x ]) ]
                              isNatTrans (F .fun) (G .fun) n
        to α = α .N-ob , α .isNat
        from : Σ[ n ∈ ((x : C .str .ob) → D [ F .fun .F-ob x , G .fun .F-ob x ]) ]
                 isNatTrans (F .fun) (G .fun) n → NatTrans F G
        from (n , p) .N-ob  = n
        from (n , p) .isNat = p
        ret : (α : NatTrans F G) → from (to α) ≡ α
        ret α i .N-ob  = α .N-ob
        ret α i .isNat = α .isNat
