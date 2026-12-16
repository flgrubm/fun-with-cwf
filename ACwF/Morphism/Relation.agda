-- Morphisms of CwFs into a CwF whose contexts form a set: the relation
-- between the types, terms and substitutions of the source and those of the
-- target that a morphism induces, and its closure under the operations.
module ACwF.Morphism.Relation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Morphism.Base

open Category
open Functor

-- | Paths over paths in a set

-- A dependent path over a path in a set does not depend on that path
module _ {ℓ ℓ' : Level} {A : Type ℓ} (isSetA : isSet A) (B : A → Type ℓ') where

  reP : {x y : A} (w w' : x ≡ y) {u : B x} {v : B y}
      → PathP (λ i → B (w i)) u v → PathP (λ i → B (w' i)) u v
  reP w w' {u} {v} = subst (λ r → PathP (λ i → B (r i)) u v) (isSetA _ _ w w')

-- | CwFs whose contexts form a set

-- Dependent paths of types, terms and substitutions may be moved to any path
-- of contexts, composed and split.
module Strict {ℓOb ℓHom ℓTy ℓTm : Level} {D : Category ℓOb ℓHom}
              (Y : Algebraic.CwF D ℓTy ℓTm) (isSetOb : isSet (D .ob)) where

  private
    module Y = Algebraic.CwF Y

    isSetΣTy : isSet (Σ (D .ob) Y.Ty)
    isSetΣTy = isSetΣ isSetOb Y.isSetTy

    isSetOb² : isSet (D .ob × D .ob)
    isSetOb² = isSet× isSetOb isSetOb

    TmΣ : Σ (D .ob) Y.Ty → Type ℓTm
    TmΣ x = Y.Tm (x .fst) (x .snd)

    HomΣ : D .ob × D .ob → Type ℓHom
    HomΣ x = D [ x .fst , x .snd ]

    variable
      Γ₀ Γ₁ Γ₂ Δ₀ Δ₁ Δ₂ : D .ob
      A₀ : Y.Ty Γ₀
      A₁ : Y.Ty Γ₁
      A₂ : Y.Ty Γ₂

  -- moving
  reTy : {P Q : Γ₀ ≡ Γ₁} → PathP (λ i → Y.Ty (P i)) A₀ A₁ → PathP (λ i → Y.Ty (Q i)) A₀ A₁
  reTy {P = P} {Q} = reP isSetOb Y.Ty P Q

  reTm : {P Q : Γ₀ ≡ Γ₁} {S : PathP (λ i → Y.Ty (P i)) A₀ A₁} {T : PathP (λ i → Y.Ty (Q i)) A₀ A₁}
         {a₀ : Y.Tm Γ₀ A₀} {a₁ : Y.Tm Γ₁ A₁}
       → PathP (λ i → Y.Tm (P i) (S i)) a₀ a₁ → PathP (λ i → Y.Tm (Q i) (T i)) a₀ a₁
  reTm {P = P} {Q} {S = S} {T} = reP isSetΣTy TmΣ (λ i → P i , S i) (λ i → Q i , T i)

  reHom : {P P' : Δ₀ ≡ Δ₁} {Q Q' : Γ₀ ≡ Γ₁} {f : D [ Δ₀ , Γ₀ ]} {g : D [ Δ₁ , Γ₁ ]}
        → PathP (λ i → D [ P i , Q i ]) f g → PathP (λ i → D [ P' i , Q' i ]) f g
  reHom {P = P} {P'} {Q} {Q'} = reP isSetOb² HomΣ (λ i → P i , Q i) (λ i → P' i , Q' i)

  -- retyping a term along a path of types
  retype : {A B : Y.Ty Γ₀} → A ≡ B → Y.Tm Γ₀ A → Y.Tm Γ₀ B
  retype e = subst (Y.Tm _) e

  retype≡ : {A B : Y.Ty Γ₀} (e : A ≡ B) (a : Y.Tm Γ₀ A) → a Y.≡Tm retype e a
  retype≡ e a = e , subst-filler (Y.Tm _) e a

  -- composing
  joinTy : {P : Γ₀ ≡ Γ₁} {Q : Γ₁ ≡ Γ₂} {R : Γ₀ ≡ Γ₂}
         → PathP (λ i → Y.Ty (P i)) A₀ A₁ → PathP (λ i → Y.Ty (Q i)) A₁ A₂
         → PathP (λ i → Y.Ty (R i)) A₀ A₂
  joinTy h k = reTy (compPathP' {B = Y.Ty} h k)

  joinTm : {P : Γ₀ ≡ Γ₁} {Q : Γ₁ ≡ Γ₂} {R : Γ₀ ≡ Γ₂}
           {S : PathP (λ i → Y.Ty (P i)) A₀ A₁} {T : PathP (λ i → Y.Ty (Q i)) A₁ A₂}
           {U : PathP (λ i → Y.Ty (R i)) A₀ A₂}
           {a₀ : Y.Tm Γ₀ A₀} {a₁ : Y.Tm Γ₁ A₁} {a₂ : Y.Tm Γ₂ A₂}
         → PathP (λ i → Y.Tm (P i) (S i)) a₀ a₁ → PathP (λ i → Y.Tm (Q i) (T i)) a₁ a₂
         → PathP (λ i → Y.Tm (R i) (U i)) a₀ a₂
  joinTm {P = P} {Q} {R} {S = S} {T} {U} h k =
    reP isSetΣTy TmΣ ((λ i → P i , S i) ∙ (λ i → Q i , T i)) (λ i → R i , U i)
        (compPathP' {B = TmΣ} {p = λ i → P i , S i} {q = λ i → Q i , T i} h k)

  joinHom : {P : Δ₀ ≡ Δ₁} {P' : Δ₁ ≡ Δ₂} {P'' : Δ₀ ≡ Δ₂}
            {Q : Γ₀ ≡ Γ₁} {Q' : Γ₁ ≡ Γ₂} {Q'' : Γ₀ ≡ Γ₂}
            {f : D [ Δ₀ , Γ₀ ]} {g : D [ Δ₁ , Γ₁ ]} {h : D [ Δ₂ , Γ₂ ]}
          → PathP (λ i → D [ P i , Q i ]) f g → PathP (λ i → D [ P' i , Q' i ]) g h
          → PathP (λ i → D [ P'' i , Q'' i ]) f h
  joinHom {P = P} {P'} {P''} {Q} {Q'} {Q''} k l =
    reP isSetOb² HomΣ ((λ i → P i , Q i) ∙ (λ i → P' i , Q' i)) (λ i → P'' i , Q'' i)
        (compPathP' {B = HomΣ} {p = λ i → P i , Q i} {q = λ i → P' i , Q' i} k l)

  -- splitting off the first step
  splitTy : {P : Γ₀ ≡ Γ₁} {Q : Γ₁ ≡ Γ₂} {R : Γ₀ ≡ Γ₂}
          → PathP (λ i → Y.Ty (P i)) A₀ A₁ → PathP (λ i → Y.Ty (R i)) A₀ A₂
          → PathP (λ i → Y.Ty (Q i)) A₁ A₂
  splitTy h k = joinTy (symP h) k

  splitTm : {P : Γ₀ ≡ Γ₁} {Q : Γ₁ ≡ Γ₂} {R : Γ₀ ≡ Γ₂}
            {S : PathP (λ i → Y.Ty (P i)) A₀ A₁} {T : PathP (λ i → Y.Ty (Q i)) A₁ A₂}
            {U : PathP (λ i → Y.Ty (R i)) A₀ A₂}
            {a₀ : Y.Tm Γ₀ A₀} {a₁ : Y.Tm Γ₁ A₁} {a₂ : Y.Tm Γ₂ A₂}
          → PathP (λ i → Y.Tm (P i) (S i)) a₀ a₁ → PathP (λ i → Y.Tm (R i) (U i)) a₀ a₂
          → PathP (λ i → Y.Tm (Q i) (T i)) a₁ a₂
  splitTm h k = joinTm (symP h) k

-- | The relation induced by a morphism into a CwF whose contexts form a set

module Rel {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
           {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
           {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
           (F : CwFMorphism C D X Y) (isSetD : isSet (D .ob)) where

  open CwFMorphism F
  open Strict Y isSetD

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

    F₁ : {Δ Γ : C .ob} → C [ Δ , Γ ] → D [ F₀ Δ , F₀ Γ ]
    F₁ = ctxMorph .F-hom

    variable
      Γ Δ Θ : C .ob
      Γ' Δ' Θ' : D .ob

  -- A context of the source is related to one of the target by a path from its
  -- image; types, terms and substitutions by paths from their images over it.
  TyR : F₀ Γ ≡ Γ' → X.Ty Γ → Y.Ty Γ' → Type ℓTy'
  TyR Γᴾ A A' = PathP (λ i → Y.Ty (Γᴾ i)) (tyMorph A) A'

  TmR : (Γᴾ : F₀ Γ ≡ Γ') {A : X.Ty Γ} {A' : Y.Ty Γ'}
      → TyR Γᴾ A A' → X.Tm Γ A → Y.Tm Γ' A' → Type ℓTm'
  TmR Γᴾ Aᴾ a a' = PathP (λ i → Y.Tm (Γᴾ i) (Aᴾ i)) (tmMorph a) a'

  SubR : F₀ Δ ≡ Δ' → F₀ Γ ≡ Γ' → C [ Δ , Γ ] → D [ Δ' , Γ' ] → Type ℓHom'
  SubR Δᴾ Γᴾ σ σ' = PathP (λ i → D [ Δᴾ i , Γᴾ i ]) (F₁ σ) σ'

  -- the image of a type, moved along a path
  moveTy : F₀ Γ ≡ Γ' → X.Ty Γ → Y.Ty Γ'
  moveTy Γᴾ A = subst Y.Ty Γᴾ (tyMorph A)

  moveTyᴾ : (Γᴾ : F₀ Γ ≡ Γ') (A : X.Ty Γ) → TyR Γᴾ A (moveTy Γᴾ A)
  moveTyᴾ Γᴾ A = subst-filler Y.Ty Γᴾ (tyMorph A)

  moveTm : (Γᴾ : F₀ Γ ≡ Γ') {A : X.Ty Γ} {A' : Y.Ty Γ'} → TyR Γᴾ A A' → X.Tm Γ A → Y.Tm Γ' A'
  moveTm Γᴾ Aᴾ a = transport (λ i → Y.Tm (Γᴾ i) (Aᴾ i)) (tmMorph a)

  moveTmᴾ : (Γᴾ : F₀ Γ ≡ Γ') {A : X.Ty Γ} {A' : Y.Ty Γ'} (Aᴾ : TyR Γᴾ A A') (a : X.Tm Γ A)
          → TmR Γᴾ Aᴾ a (moveTm Γᴾ Aᴾ a)
  moveTmᴾ Γᴾ Aᴾ a = transport-filler (λ i → Y.Tm (Γᴾ i) (Aᴾ i)) (tmMorph a)

  -- | Closure under the operations

  ▹ᴾ : (Γᴾ : F₀ Γ ≡ Γ') {A : X.Ty Γ} {A' : Y.Ty Γ'} → TyR Γᴾ A A'
     → F₀ (Γ X.▹ A) ≡ Γ' Y.▹ A'
  ▹ᴾ {Γ = Γ} Γᴾ {A} Aᴾ = preserves▹ Γ A ∙ (λ i → Γᴾ i Y.▹ Aᴾ i)

  idᴾ : (Γᴾ : F₀ Γ ≡ Γ') → SubR Γᴾ Γᴾ (C .id) (D .id)
  idᴾ Γᴾ = ctxMorph .F-id ◁ (λ i → D .id {Γᴾ i})

  ⋆ᴾ : {Θᴾ : F₀ Θ ≡ Θ'} {Δᴾ : F₀ Δ ≡ Δ'} {Γᴾ : F₀ Γ ≡ Γ'}
       {τ : C [ Θ , Δ ]} {τ' : D [ Θ' , Δ' ]} {σ : C [ Δ , Γ ]} {σ' : D [ Δ' , Γ' ]}
     → SubR Θᴾ Δᴾ τ τ' → SubR Δᴾ Γᴾ σ σ' → SubR Θᴾ Γᴾ (τ ⋆⟨ C ⟩ σ) (τ' ⋆⟨ D ⟩ σ')
  ⋆ᴾ {τ = τ} {σ = σ} τᴾ σᴾ = ctxMorph .F-seq τ σ ◁ (λ i → τᴾ i ⋆⟨ D ⟩ σᴾ i)

  []Tyᴾ : {Δᴾ : F₀ Δ ≡ Δ'} {Γᴾ : F₀ Γ ≡ Γ'} {A : X.Ty Γ} {A' : Y.Ty Γ'}
          {σ : C [ Δ , Γ ]} {σ' : D [ Δ' , Γ' ]}
        → TyR Γᴾ A A' → SubR Δᴾ Γᴾ σ σ' → TyR Δᴾ (A X.[ σ ]Ty) (A' Y.[ σ' ]Ty)
  []Tyᴾ {σ = σ} Aᴾ σᴾ = preserves[]Ty σ ◁ (λ i → Aᴾ i Y.[ σᴾ i ]Ty)

  []Tmᴾ : {Δᴾ : F₀ Δ ≡ Δ'} {Γᴾ : F₀ Γ ≡ Γ'} {A : X.Ty Γ} {A' : Y.Ty Γ'} {Aᴾ : TyR Γᴾ A A'}
          {a : X.Tm Γ A} {a' : Y.Tm Γ' A'} {σ : C [ Δ , Γ ]} {σ' : D [ Δ' , Γ' ]}
        → TmR Γᴾ Aᴾ a a' → (σᴾ : SubR Δᴾ Γᴾ σ σ')
        → TmR Δᴾ ([]Tyᴾ Aᴾ σᴾ) (a X.[ σ ]Tm) (a' Y.[ σ' ]Tm)
  []Tmᴾ {σ = σ} aᴾ σᴾ = joinTm (preserves[]Tm σ) (λ i → aᴾ i Y.[ σᴾ i ]Tm)

  pᴾ : (Γᴾ : F₀ Γ ≡ Γ') {A : X.Ty Γ} {A' : Y.Ty Γ'} (Aᴾ : TyR Γᴾ A A')
     → SubR (▹ᴾ Γᴾ Aᴾ) Γᴾ X.p Y.p
  pᴾ Γᴾ Aᴾ = joinHom preservesp (λ i → Y.p {Γᴾ i} {Aᴾ i})

  qᴾ : (Γᴾ : F₀ Γ ≡ Γ') {A : X.Ty Γ} {A' : Y.Ty Γ'} (Aᴾ : TyR Γᴾ A A')
     → TmR (▹ᴾ Γᴾ Aᴾ) ([]Tyᴾ Aᴾ (pᴾ Γᴾ Aᴾ)) X.q Y.q
  qᴾ Γᴾ Aᴾ = joinTm preservesq (λ i → Y.q {Γᴾ i} {Aᴾ i})

  ⟨⟩ᴾ : {A : X.Ty Γ} {a : X.Tm Γ A}
        (Γᴾ : F₀ Γ ≡ Γ') {A' : Y.Ty Γ'} (Aᴾ : TyR Γᴾ A A') {a' : Y.Tm Γ' A'}
      → TmR Γᴾ Aᴾ a a' → SubR Γᴾ (▹ᴾ Γᴾ Aᴾ) X.⟨ a ⟩ Y.⟨ a' ⟩
  ⟨⟩ᴾ {Γ = Γ} {A = A} {a} Γᴾ =
    J (λ Γ' Γᴾ → {A' : Y.Ty Γ'} (Aᴾ : TyR Γᴾ A A') {a' : Y.Tm Γ' A'}
               → TmR Γᴾ Aᴾ a a' → SubR Γᴾ (▹ᴾ Γᴾ Aᴾ) X.⟨ a ⟩ Y.⟨ a' ⟩)
      (λ Aᴾ → J (λ A' Aᴾ → {a' : Y.Tm (F₀ Γ) A'}
                         → TmR refl Aᴾ a a' → SubR refl (▹ᴾ refl Aᴾ) X.⟨ a ⟩ Y.⟨ a' ⟩)
                (λ aᴾ → J (λ a' _ → SubR refl (▹ᴾ refl refl) X.⟨ a ⟩ Y.⟨ a' ⟩)
                          (reHom (preserves⟨ a ⟩)) aᴾ)
                Aᴾ)
      Γᴾ

  ⟪⟫ᴾ : {A : X.Ty Γ} {σ : C [ Δ , Γ ]} {a : X.Tm Δ (A X.[ σ ]Ty)}
        (Γᴾ : F₀ Γ ≡ Γ') {A' : Y.Ty Γ'} (Aᴾ : TyR Γᴾ A A')
        {Δ' : D .ob} (Δᴾ : F₀ Δ ≡ Δ') {σ' : D [ Δ' , Γ' ]} (σᴾ : SubR Δᴾ Γᴾ σ σ')
        {a' : Y.Tm Δ' (A' Y.[ σ' ]Ty)}
      → TmR Δᴾ ([]Tyᴾ Aᴾ σᴾ) a a' → SubR Δᴾ (▹ᴾ Γᴾ Aᴾ) (X.⟪_,_⟫ σ a) (Y.⟪_,_⟫ σ' a')
  ⟪⟫ᴾ {Γ = Γ} {Δ = Δ} {A = A} {σ} {a} Γᴾ =
    J (λ Γ' Γᴾ → {A' : Y.Ty Γ'} (Aᴾ : TyR Γᴾ A A')
               → {Δ' : D .ob} (Δᴾ : F₀ Δ ≡ Δ') {σ' : D [ Δ' , Γ' ]} (σᴾ : SubR Δᴾ Γᴾ σ σ')
               → {a' : Y.Tm Δ' (A' Y.[ σ' ]Ty)}
               → TmR Δᴾ ([]Tyᴾ Aᴾ σᴾ) a a' → SubR Δᴾ (▹ᴾ Γᴾ Aᴾ) (X.⟪_,_⟫ σ a) (Y.⟪_,_⟫ σ' a'))
      (λ Aᴾ → J (λ A' Aᴾ → {Δ' : D .ob} (Δᴾ : F₀ Δ ≡ Δ') {σ' : D [ Δ' , F₀ Γ ]}
                         → (σᴾ : SubR Δᴾ refl σ σ') {a' : Y.Tm Δ' (A' Y.[ σ' ]Ty)}
                         → TmR Δᴾ ([]Tyᴾ Aᴾ σᴾ) a a'
                         → SubR Δᴾ (▹ᴾ refl Aᴾ) (X.⟪_,_⟫ σ a) (Y.⟪_,_⟫ σ' a'))
          (λ Δᴾ → J (λ Δ' Δᴾ → {σ' : D [ Δ' , F₀ Γ ]}
                             → (σᴾ : SubR Δᴾ refl σ σ') {a' : Y.Tm Δ' (tyMorph A Y.[ σ' ]Ty)}
                             → TmR Δᴾ ([]Tyᴾ refl σᴾ) a a'
                             → SubR Δᴾ (▹ᴾ refl refl) (X.⟪_,_⟫ σ a) (Y.⟪_,_⟫ σ' a'))
              (λ σᴾ → J (λ σ' σᴾ → {a' : Y.Tm (F₀ Δ) (tyMorph A Y.[ σ' ]Ty)}
                                 → TmR refl ([]Tyᴾ refl σᴾ) a a'
                                 → SubR refl (▹ᴾ refl refl) (X.⟪_,_⟫ σ a) (Y.⟪_,_⟫ σ' a'))
                  (λ aᴾ → reHom (preserves⟪⟫ σ a (_ , aᴾ)))
                  σᴾ)
              Δᴾ)
          Aᴾ)
      Γᴾ

  -- | Types and terms over an extended context, moved to the extended image

  ▹moveTyᴾ : (Γ : C .ob) (A : X.Ty Γ) (B : X.Ty (Γ X.▹ A))
           → TyR (preserves▹ Γ A) B (moveTy (preserves▹ Γ A) B)
  ▹moveTyᴾ Γ A B = moveTyᴾ (preserves▹ Γ A) B

  ▹moveTmᴾ : (Γ : C .ob) (A : X.Ty Γ) {B : X.Ty (Γ X.▹ A)} (b : X.Tm (Γ X.▹ A) B)
           → TmR (preserves▹ Γ A) (▹moveTyᴾ Γ A B) b (moveTm (preserves▹ Γ A) (▹moveTyᴾ Γ A B) b)
  ▹moveTmᴾ Γ A {B} b = moveTmᴾ (preserves▹ Γ A) (▹moveTyᴾ Γ A B) b

  -- instantiating the moved type
  [⟨⟩]moveTy : (Γ : C .ob) (A : X.Ty Γ) (B : X.Ty (Γ X.▹ A)) (a : X.Tm Γ A)
             → tyMorph (B X.[ X.⟨ a ⟩ ]Ty) ≡ moveTy (preserves▹ Γ A) B Y.[ Y.⟨ tmMorph a ⟩ ]Ty
  [⟨⟩]moveTy Γ A B a = []Tyᴾ (reTy (▹moveTyᴾ Γ A B)) (⟨⟩ᴾ refl refl refl)
