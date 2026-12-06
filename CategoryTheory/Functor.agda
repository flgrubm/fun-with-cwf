{-
  Functors, split into

    FunctorStr   the data: the actions on objects and on morphisms
    isFunctor    the laws
    Functor      a FunctorStr with a proof of isFunctor

  FunctorStr and isFunctor are stated for two CategoryStr: they do not mention
  the laws of the categories.  Functor is indexed by two categories and not by
  their CategoryStr, because Agda cannot recover a category C from C .str
  (records have no η), and lemmas such as Functor≡ need the laws of the target.
-}
module CategoryTheory.Functor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma

open import CategoryTheory.Category

open CategoryStr
open isCategory
open Category

private
  variable
    ℓB ℓB' ℓC ℓC' ℓD ℓD' ℓE ℓE' : Level

record FunctorStr (C : CategoryStr ℓC ℓC') (D : CategoryStr ℓD ℓD') :
         Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
  no-eta-equality
  field
    F-ob  : C .ob → D .ob
    F-hom : {x y : C .ob} → C .Hom[_,_] x y → D .Hom[_,_] (F-ob x) (F-ob y)

open FunctorStr

record isFunctor {C : CategoryStr ℓC ℓC'} {D : CategoryStr ℓD ℓD'} (F : FunctorStr C D) :
         Type (ℓ-max (ℓ-max ℓC ℓC') ℓD') where
  no-eta-equality
  field
    F-id  : {x : C .ob} → F .F-hom (C .id {x}) ≡ D .id
    F-seq : {x y z : C .ob} (f : C .Hom[_,_] x y) (g : C .Hom[_,_] y z)
          → F .F-hom (C ._⋆_ f g) ≡ D ._⋆_ (F .F-hom f) (F .F-hom g)

open isFunctor

record Functor (C : Category ℓC ℓC') (D : Category ℓD ℓD') :
         Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
  no-eta-equality
  constructor functor
  field
    fun   : FunctorStr (C .str) (D .str)
    isFun : isFunctor fun

open Functor

private
  variable
    B : Category ℓB ℓB'
    C : Category ℓC ℓC'
    D : Category ℓD ℓD'
    E : Category ℓE ℓE'

-- Notation
infix 30 _⟅_⟆
_⟅_⟆ : (F : Functor C D) → C .str .ob → D .str .ob
F ⟅ x ⟆ = F .fun .F-ob x

infix 30 _⟪_⟫
_⟪_⟫ : (F : Functor C D) {x y : C .str .ob} → C [ x , y ] → D [ F ⟅ x ⟆ , F ⟅ y ⟆ ]
F ⟪ f ⟫ = F .fun .F-hom f

isFullyFaithful : Functor C D → Type _
isFullyFaithful {C = C} F = (x y : C .str .ob) → isEquiv (F .fun .F-hom {x = x} {y = y})

isFaithful : Functor C D → Type _
isFaithful {C = C} F = (x y : C .str .ob) (f g : C [ x , y ]) → F .fun .F-hom f ≡ F .fun .F-hom g → f ≡ g

-- Equality of functors

opaque
  isPropIsFunctor : {C : CategoryStr ℓC ℓC'} (D : Category ℓD ℓD') (F : FunctorStr C (D .str))
                  → isProp (isFunctor F)
  isPropIsFunctor D F p q i .F-id      = D .isCat .isSetHom _ _ (p .F-id) (q .F-id) i
  isPropIsFunctor D F p q i .F-seq f g = D .isCat .isSetHom _ _ (p .F-seq f g) (q .F-seq f g) i

Functor≡ : {F G : Functor C D}
         → (h : (c : C .str .ob) → F .fun .F-ob c ≡ G .fun .F-ob c)
         → ({c c' : C .str .ob} (f : C [ c , c' ])
             → PathP (λ i → D [ h c i , h c' i ]) (F .fun .F-hom f) (G .fun .F-hom f))
         → F ≡ G
Functor≡ hOb hHom i .fun .F-ob c  = hOb c i
Functor≡ hOb hHom i .fun .F-hom f = hHom f i
Functor≡ {D = D} {F = F} {G = G} hOb hHom i .isFun =
  isProp→PathP (λ j → isPropIsFunctor D (Functor≡ {F = F} {G = G} hOb hHom j .fun))
               (F .isFun) (G .isFun) i

opaque
  isSetFunctor : ∀ {ℓC ℓC' ℓD ℓD'} {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
               → isSet (D .str .ob) → isSet (Functor C D)
  isSetFunctor {ℓC} {ℓC'} {ℓD} {ℓD'} {C} {D} isSetOb =
    isSetRetract to from ret
      (isSetΣ (isSetΣ (isSetΠ λ _ → isSetOb)
                      (λ _ → isSetImplicitΠ2 λ _ _ → isSetΠ λ _ → D .isCat .isSetHom))
              (λ S → isProp→isSet (isPropIsFunctor D (strOf S))))
    where
      Data : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD'))
      Data = Σ[ o ∈ (C .str .ob → D .str .ob) ] ({x y : C .str .ob} → C [ x , y ] → D [ o x , o y ])
      strOf : Data → FunctorStr (C .str) (D .str)
      strOf S .F-ob  = S .fst
      strOf S .F-hom = S .snd
      to : Functor C D → Σ[ S ∈ Data ] isFunctor (strOf S)
      to F .fst .fst    = F .fun .F-ob
      to F .fst .snd    = F .fun .F-hom
      to F .snd .F-id   = F .isFun .F-id
      to F .snd .F-seq  = F .isFun .F-seq
      from : Σ[ S ∈ Data ] isFunctor (strOf S) → Functor C D
      from (S , p) .fun .F-ob    = S .fst
      from (S , p) .fun .F-hom   = S .snd
      from (S , p) .isFun .F-id  = p .F-id
      from (S , p) .isFun .F-seq = p .F-seq
      ret : (F : Functor C D) → from (to F) ≡ F
      ret F i .fun .F-ob    = F .fun .F-ob
      ret F i .fun .F-hom   = F .fun .F-hom
      ret F i .isFun .F-id  = F .isFun .F-id
      ret F i .isFun .F-seq = F .isFun .F-seq

-- Identity
𝟙⟨_⟩ : (C : Category ℓC ℓC') → Functor C C
𝟙⟨ C ⟩ .fun .F-ob x      = x
𝟙⟨ C ⟩ .fun .F-hom f     = f
𝟙⟨ C ⟩ .isFun .F-id      = refl
𝟙⟨ C ⟩ .isFun .F-seq _ _ = refl

Id : Functor C C
Id = 𝟙⟨ _ ⟩

-- Composition
private opaque
  comp-F-id : (G : Functor D E) (F : Functor C D) {x : C .str .ob}
            → G .fun .F-hom (F .fun .F-hom (C .str .id {x})) ≡ E .str .id
  comp-F-id G F = cong (G .fun .F-hom) (F .isFun .F-id) ∙ G .isFun .F-id

  comp-F-seq : (G : Functor D E) (F : Functor C D) {x y z : C .str .ob}
               (f : C [ x , y ]) (g : C [ y , z ])
             → G .fun .F-hom (F .fun .F-hom (f ⋆⟨ C ⟩ g))
               ≡ G .fun .F-hom (F .fun .F-hom f) ⋆⟨ E ⟩ G .fun .F-hom (F .fun .F-hom g)
  comp-F-seq G F f g = cong (G .fun .F-hom) (F .isFun .F-seq f g) ∙ G .isFun .F-seq _ _

funcComp : (G : Functor D E) (F : Functor C D) → Functor C E
funcComp G F .fun .F-ob c  = G .fun .F-ob (F .fun .F-ob c)
funcComp G F .fun .F-hom f = G .fun .F-hom (F .fun .F-hom f)
funcComp G F .isFun .F-id  = comp-F-id G F
funcComp G F .isFun .F-seq = comp-F-seq G F

infixr 30 _∘F_
_∘F_ : Functor D E → Functor C D → Functor C E
_∘F_ = funcComp

-- Opposite
_^opF : Functor C D → Functor (C ^op) (D ^op)
(F ^opF) .fun .F-ob        = F .fun .F-ob
(F ^opF) .fun .F-hom       = F .fun .F-hom
(F ^opF) .isFun .F-id      = F .isFun .F-id
(F ^opF) .isFun .F-seq f g = F .isFun .F-seq g f

-- Associativity and units of composition
F-assoc : {F : Functor B C} {G : Functor C D} {H : Functor D E}
        → H ∘F (G ∘F F) ≡ (H ∘F G) ∘F F
F-assoc = Functor≡ (λ _ → refl) (λ _ → refl)

F-lUnit : {F : Functor C D} → F ∘F 𝟙⟨ C ⟩ ≡ F
F-lUnit = Functor≡ (λ _ → refl) (λ _ → refl)

F-rUnit : {F : Functor C D} → 𝟙⟨ D ⟩ ∘F F ≡ F
F-rUnit = Functor≡ (λ _ → refl) (λ _ → refl)
