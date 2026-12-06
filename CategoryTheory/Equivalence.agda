-- Equivalences of categories, and the one lemma about them that is used:
-- a fully faithful functor that is an equivalence on objects is an equivalence.
module CategoryTheory.Equivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv renaming (isEquiv to isEquivMap)
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.Isomorphism hiding (isIso)
open import Cubical.Functions.Embedding
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation

open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.NaturalTransformation

open CategoryStr
open isCategory
open Category
open FunctorStr
open isFunctor
open Functor
open NatTrans

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

-- Isomorphisms
record isIso (C : Category ℓC ℓC') {x y : C .str .ob} (f : C [ x , y ]) : Type ℓC' where
  no-eta-equality
  field
    inv : C [ y , x ]
    sec : inv ⋆⟨ C ⟩ f ≡ C .str .id
    ret : f ⋆⟨ C ⟩ inv ≡ C .str .id

-- Natural isomorphisms
record NatIso {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (F G : Functor C D) :
              Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
  no-eta-equality
  field
    trans : NatTrans F G
    nIso  : (x : C .str .ob) → isIso D (trans .N-ob x)

infix 9 _≅ᶜ_
_≅ᶜ_ : {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} → Functor C D → Functor C D → Type _
_≅ᶜ_ = NatIso

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} where
  open NatIso
  open isIso

  idNatIso : (F : Functor C D) → NatIso F F
  idNatIso F .trans         = idTrans F
  idNatIso F .nIso x .inv   = D .str .id
  idNatIso F .nIso x .sec   = D .isCat .⋆IdL _
  idNatIso F .nIso x .ret   = D .isCat .⋆IdL _

  pathToNatIso : {F G : Functor C D} → F ≡ G → NatIso F G
  pathToNatIso {F = F} = J (λ G _ → NatIso F G) (idNatIso F)

record WeakInverse {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (func : Functor C D) :
                   Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
  no-eta-equality
  field
    invFunc : Functor D C
    η : 𝟙⟨ C ⟩ ≅ᶜ invFunc ∘F func
    ε : func ∘F invFunc ≅ᶜ 𝟙⟨ D ⟩

isEquivalence : {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} → Functor C D → Type _
isEquivalence func = ∥ WeakInverse func ∥₁

record _≃ᶜ_ (C : Category ℓC ℓC') (D : Category ℓD ℓD') :
            Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
  no-eta-equality
  constructor equivᶜ
  field
    func    : Functor C D
    isEquiv : isEquivalence func

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {F : Functor C D} where

  isFullyFaithful→Faithful : isFullyFaithful F → isFaithful F
  isFullyFaithful→Faithful fullfaith x y = isEmbedding→Inj (isEquiv→isEmbedding (fullfaith x y))

  isFullyFaithful+isEquivF-ob→isEquiv : isFullyFaithful F → isEquivMap (F .fun .F-ob) → isEquivalence F
  isFullyFaithful+isEquivF-ob→isEquiv fullfaith isequiv = ∣ w ∣₁
    where
    open Iso
    open IsoOver
    open WeakInverse

    MorC : C .str .ob × C .str .ob → Type _
    MorC (x , y) = C [ x , y ]

    MorD : D .str .ob × D .str .ob → Type _
    MorD (x , y) = D [ x , y ]

    F-Mor : ((x , y) : C .str .ob × C .str .ob) → C [ x , y ] → D [ F .fun .F-ob x , F .fun .F-ob y ]
    F-Mor _ = F .fun .F-hom

    equiv-ob² : C .str .ob × C .str .ob ≃ D .str .ob × D .str .ob
    equiv-ob² = ≃-× (_ , isequiv) (_ , isequiv)

    iso-ob  = equivToIso (_ , isequiv)
    iso-hom = equivOver→IsoOver {P = MorC} {Q = MorD} equiv-ob² F-Mor (λ (x , y) → fullfaith x y)

    w-inv : Functor D C
    w-inv .fun .F-ob  = iso-ob .inv
    w-inv .fun .F-hom = iso-hom .inv _
    w-inv .isFun .F-id {x = x} =
      isFullyFaithful→Faithful fullfaith _ _ _ _ (p ∙ sym (F .isFun .F-id))
      where
      p : _
      p i =
        comp
        (λ j → D [ iso-ob .sec x (~ j) , iso-ob .sec x (~ j) ])
        (λ j → λ
          { (i = i0) → iso-hom .rightInv _ (D .str .id {x = x}) (~ j)
          ; (i = i1) → D .str .id {x = iso-ob .sec x (~ j)} })
        (D .str .id {x = x})
    w-inv .isFun .F-seq {x = x} {z = z} f g =
      isFullyFaithful→Faithful fullfaith _ _ _ _ (p ∙ sym (F .isFun .F-seq _ _))
      where
      p : _
      p i =
        comp
        (λ j → D [ iso-ob .sec x (~ j) , iso-ob .sec z (~ j) ])
        (λ j → λ
          { (i = i0) → iso-hom .rightInv _ (f ⋆⟨ D ⟩ g) (~ j)
          ; (i = i1) → iso-hom .rightInv _ f (~ j) ⋆⟨ D ⟩ iso-hom .rightInv _ g (~ j) })
        (f ⋆⟨ D ⟩ g)

    w-η-path : 𝟙⟨ C ⟩ ≡ w-inv ∘F F
    w-η-path = Functor≡ (λ x → sym (retIsEq isequiv x)) (λ {x} {y} f → (λ i → iso-hom .leftInv (x , y) f (~ i)))

    w-ε-path : F ∘F w-inv ≡ 𝟙⟨ D ⟩
    w-ε-path = Functor≡ (λ x → secIsEq isequiv x) (λ {x} {y} f i → iso-hom .rightInv (x , y) f i)

    w : WeakInverse F
    w .invFunc = w-inv
    w .η = pathToNatIso w-η-path
    w .ε = pathToNatIso w-ε-path
