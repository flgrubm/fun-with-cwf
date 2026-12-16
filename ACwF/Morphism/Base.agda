module ACwF.Morphism.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Presheaf.Morphism
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Elements
open import Cubical.Categories.Instances.Elements.Properties
open import ACwF.Base

open Category
open Functor
open NatTrans
open Algebraic
open Algebraic.CwF

-- (not private: the files on morphisms use the same names)
variable
  ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level

module _ (C : Category ℓOb ℓHom) (D : Category ℓOb' ℓHom') where

  private
    variable
      Γ Δ : C .ob

  record CwFMorphism (X : CwF C ℓTy ℓTm) (Y : CwF D ℓTy' ℓTm') : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓTy' ℓTm'))))))) where
    no-eta-equality

    field
      ctxMorph : Functor C D
      tyMorph : X .Ty Γ → Y .Ty (ctxMorph .F-ob Γ)
      tmMorph : {A : X .Ty Γ} → X .Tm Γ A → Y .Tm (ctxMorph .F-ob Γ) (tyMorph A)

      preserves⟨⟩ : ctxMorph .F-ob (X .⟨⟩ .fst) ≡ Y .⟨⟩ .fst

      preserves[]Ty : {A : X .Ty Γ} (σ : C [ Δ , Γ ])
                    → tyMorph (X ._[_]Ty A σ) ≡ Y ._[_]Ty (tyMorph A) (ctxMorph .F-hom σ)

      preserves[]Tm : {A : X .Ty Γ} {x : X .Tm Γ A} (σ : C [ Δ , Γ ])
                    → PathP (λ i → Y .Tm (ctxMorph .F-ob Δ) (preserves[]Ty {A = A} σ i))
                            (tmMorph (X ._[_]Tm x σ)) (Y ._[_]Tm (tmMorph x) (ctxMorph .F-hom σ))

      preserves▹ : ∀ Γ A → ctxMorph .F-ob (X ._▹_ Γ A) ≡ Y ._▹_ (ctxMorph .F-ob Γ) (tyMorph A)

      preservesp : {A : X .Ty Γ}
                → PathP (λ i → D [ preserves▹ Γ A i , ctxMorph .F-ob Γ ])
                        (ctxMorph .F-hom (X .p)) (Y .p)

      preservesq : {A : X .Ty Γ}
                 → PathP (λ i → Y .Tm (preserves▹ Γ A i) ((preserves[]Ty (X .p) ◁ (λ j → Y ._[_]Ty (tyMorph A) (preservesp j))) i))
                         (tmMorph (X .q)) (Y .q)

    -- | Derived: the remaining operations are preserved

    private
      module X = CwF X
      module Y = CwF Y

      F₀ : C .ob → D .ob
      F₀ = ctxMorph .F-ob

      F₁ : C [ Δ , Γ ] → D [ F₀ Δ , F₀ Γ ]
      F₁ = ctxMorph .F-hom

      -- the laws for substitution and for the variable, as equalities of terms
      preserves[]Tm' : {A : X.Ty Γ} (x : X.Tm Γ A) (σ : C [ Δ , Γ ])
        → tmMorph (x X.[ σ ]Tm) Y.≡Tm tmMorph x Y.[ F₁ σ ]Tm
      preserves[]Tm' x σ = preserves[]Ty σ , preserves[]Tm σ

      preservesq' : {A : X.Ty Γ} → tmMorph (X.q {A = A}) Y.≡Tm[ preserves▹ Γ A ] Y.q
      preservesq' = _ , preservesq

    -- the action on terms respects equality of terms
    tmMorph≡Tm : {A B : X.Ty Γ} {a : X.Tm Γ A} {b : X.Tm Γ B}
      → a X.≡Tm b
      → tmMorph a Y.≡Tm tmMorph b
    tmMorph≡Tm (e , h) = cong tyMorph e , congP (λ _ → tmMorph) h

    preserves⟪⟫ : {A : X.Ty Γ} (σ : C [ Δ , Γ ]) (a : X.Tm Δ (A X.[ σ ]Ty))
      {a' : Y.Tm (F₀ Δ) (tyMorph A Y.[ F₁ σ ]Ty)}
      → tmMorph a Y.≡Tm a'
      → PathP (λ i → D [ F₀ Δ , preserves▹ Γ A i ])
          (F₁ (X.⟪_,_⟫ σ a))
          (Y.⟪_,_⟫ (F₁ σ) a')
    preserves⟪⟫ {Γ} {Δ} {A} σ a {a'} pa' =
      Y.⟪⟫-extP refl (preserves▹ Γ A) preservesp preservesq'
        ( sym (ctxMorph .F-seq (X.⟪_,_⟫ σ a) X.p)
        ∙ cong F₁ (X.p⟪⟫ σ a)
        ∙ sym (Y.p⟪⟫ (F₁ σ) a'))
        ( Y.symTm (preserves[]Tm' X.q (X.⟪_,_⟫ σ a))
        Y.∙Tm tmMorph≡Tm (X.q⟪⟫ σ a)
        Y.∙Tm pa'
        Y.∙Tm Y.symTm (Y.q⟪⟫ (F₁ σ) a'))

    preserves⟨_⟩ : {A : X .Ty Γ} (a : X .Tm Γ A)
      → PathP (λ i → D [ ctxMorph .F-ob Γ , preserves▹ Γ A i ])
          (ctxMorph .F-hom (X .⟨_⟩ a))
          (Y .⟨_⟩ (tmMorph a))
    preserves⟨_⟩ {Γ} {A} a =
      Y.⟪⟫-extP refl (preserves▹ Γ A) preservesp preservesq'
        ( sym (ctxMorph .F-seq (X.⟨_⟩ a) X.p)
        ∙ cong F₁ (X.p∘⟨⟩≡id a)
        ∙ ctxMorph .F-id
        ∙ sym (Y.p∘⟨⟩≡id (tmMorph a)))
        ( Y.symTm (preserves[]Tm' X.q (X.⟨_⟩ a))
        Y.∙Tm tmMorph≡Tm (X.q[⟨⟩]Tm a)
        Y.∙Tm Y.symTm (Y.q[⟨⟩]Tm (tmMorph a)))

    preserves⁺ : {A : X .Ty Γ} (σ : C [ Δ , Γ ])
      → PathP (λ i → D
            [ (preserves▹ Δ (X ._[_]Ty A σ) ∙ cong (Y ._▹_ (ctxMorph .F-ob Δ)) (preserves[]Ty σ)) i
            , preserves▹ Γ A i
            ])
          (ctxMorph .F-hom (X ._⁺ σ))
          (Y ._⁺ (ctxMorph .F-hom σ))
    preserves⁺ {Γ} {Δ} {A} σ =
      Y.⟪⟫-extP _ (preserves▹ Γ A) preservesp preservesq'
        (projL ◁ (λ i → pp i ⋆⟨ D ⟩ F₁ σ) ▷ sym (Y.p∘⁺ (F₁ σ)))
        ( (Y.symTm (preserves[]Tm' X.q (X._⁺ σ)) Y.∙Tm tmMorph≡Tm (X.q[⁺]Tm σ))
        Y.◁Tm ((preservesq' Y.∙Tm[] qE)
        Y.▷Tm Y.symTm (Y.q[⁺]Tm (F₁ σ))))
      where
        E : tyMorph (A X.[ σ ]Ty) ≡ tyMorph A Y.[ F₁ σ ]Ty
        E = preserves[]Ty σ

        -- the variable, along the second step of the domain's path
        qE : Y.q {A = tyMorph (A X.[ σ ]Ty)} Y.≡Tm[ cong (F₀ Δ Y.▹_) E ] Y.q {A = tyMorph A Y.[ F₁ σ ]Ty}
        qE = (λ i → E i Y.[ Y.p ]Ty) , (λ i → Y.q {A = E i})

        projL : F₁ (X._⁺ σ) ⋆⟨ D ⟩ F₁ X.p ≡ F₁ X.p ⋆⟨ D ⟩ F₁ σ
        projL = sym (ctxMorph .F-seq (X._⁺ σ) X.p) ∙ cong F₁ (X.p∘⁺ σ) ∙ ctxMorph .F-seq X.p σ

        -- the projection out of the domain, along both steps of its path
        pp : PathP (λ i → D [ (preserves▹ Δ (A X.[ σ ]Ty) ∙ cong (F₀ Δ Y.▹_) E) i , F₀ Δ ])
                   (F₁ X.p) Y.p
        pp = compPathP' {B = λ x → D [ x , F₀ Δ ]} preservesp (λ i → Y.p {A = E i})

-- | Paths between morphisms

-- Two morphisms of CwFs are equal as soon as their actions on contexts,
-- types and terms are, together with the two paths for the empty context and
-- for context extension.  The remaining laws are equations in sets.
module _ {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F G : CwFMorphism C D X Y) where

  open CwFMorphism

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module F = CwFMorphism F
    module G = CwFMorphism G

    variable
      Γ Δ : C .ob

  module _
    (c   : F.ctxMorph ≡ G.ctxMorph)
    (ty  : ∀ {Γ} (A : X.Ty Γ) → PathP (λ i → Y.Ty (c i .F-ob Γ)) (F.tyMorph A) (G.tyMorph A))
    (tm  : ∀ {Γ} {A : X.Ty Γ} (a : X.Tm Γ A)
         → PathP (λ i → Y.Tm (c i .F-ob Γ) (ty A i)) (F.tmMorph a) (G.tmMorph a))
    (emp : PathP (λ i → c i .F-ob (X.⟨⟩ .fst) ≡ Y.⟨⟩ .fst) F.preserves⟨⟩ G.preserves⟨⟩)
    (ext : ∀ Γ A → PathP (λ i → c i .F-ob (Γ X.▹ A) ≡ c i .F-ob Γ Y.▹ ty A i)
                         (F.preserves▹ Γ A) (G.preserves▹ Γ A))
    where

    private
      s[]Ty : {A : X.Ty Γ} (σ : C [ Δ , Γ ])
            → PathP (λ i → ty (A X.[ σ ]Ty) i ≡ ty A i Y.[ c i .F-hom σ ]Ty)
                    (F.preserves[]Ty σ) (G.preserves[]Ty σ)
      s[]Ty σ = isProp→PathP (λ i → Y.isSetTy (c i .F-ob _) (ty (_ X.[ σ ]Ty) i) (ty _ i Y.[ c i .F-hom σ ]Ty)) (F.preserves[]Ty σ) (G.preserves[]Ty σ)

      s[]Tm : {A : X.Ty Γ} {x : X.Tm Γ A} (σ : C [ Δ , Γ ])
            → PathP (λ i → PathP (λ j → Y.Tm (c i .F-ob Δ) (s[]Ty {A = A} σ i j))
                                 (tm (x X.[ σ ]Tm) i) (tm x i Y.[ c i .F-hom σ ]Tm))
                    (F.preserves[]Tm σ) (G.preserves[]Tm σ)
      s[]Tm σ = isProp→PathP (λ i → isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _) _ _

      sp : {A : X.Ty Γ}
         → PathP (λ i → PathP (λ j → D [ ext Γ A i j , c i .F-ob Γ ]) (c i .F-hom (X.p {A = A})) Y.p)
                 F.preservesp G.preservesp
      sp = isProp→PathP (λ i → isOfHLevelPathP' 1 (D .isSetHom) _ _) _ _

      sq : {A : X.Ty Γ}
         → PathP (λ i → PathP (λ j → Y.Tm (ext Γ A i j)
                                          ((s[]Ty {A = A} X.p i ◁ (λ j → ty A i Y.[ sp {Γ} {A} i j ]Ty)) j))
                              (tm (X.q {A = A}) i) Y.q)
                 F.preservesq G.preservesq
      sq = isProp→PathP (λ i → isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _) _ _

    CwFMorphism≡ : F ≡ G
    CwFMorphism≡ i .ctxMorph         = c i
    CwFMorphism≡ i .tyMorph A        = ty A i
    CwFMorphism≡ i .tmMorph a        = tm a i
    CwFMorphism≡ i .preserves⟨⟩      = emp i
    CwFMorphism≡ i .preserves[]Ty σ  = s[]Ty σ i
    CwFMorphism≡ i .preserves[]Tm σ  = s[]Tm σ i
    CwFMorphism≡ i .preserves▹ Γ A   = ext Γ A i
    CwFMorphism≡ i .preservesp       = sp i
    CwFMorphism≡ i .preservesq       = sq i

-- | What a morphism preserves, over paths of contexts

-- A context of the source is related to one of the target by a path from its
-- image, and types, terms and substitutions by paths over such paths.  The
-- operations of a CwF respect this.  Everything is stated for arbitrary
-- paths and targets (given explicitly, each followed by its path) and proved
-- by path induction: over constant paths it is a law of the morphism.
module Over {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
            {X : CwF C ℓTy ℓTm} {Y : CwF D ℓTy' ℓTm'} (F : CwFMorphism C D X Y) where

  open CwFMorphism F

  private
    module X = CwF X
    module Y = CwF Y

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

    F₁ : ∀ {Δ Γ} → C [ Δ , Γ ] → D [ F₀ Δ , F₀ Γ ]
    F₁ = ctxMorph .F-hom

    variable
      Γ Δ Θ : C .ob
      G GΔ GΘ : D .ob

  TyR : (Γᴾ : F₀ Γ ≡ G) (A : X.Ty Γ) (AM : Y.Ty G) → Type ℓTy'
  TyR Γᴾ A AM = PathP (λ i → Y.Ty (Γᴾ i)) (tyMorph A) AM

  SubR : (Δᴾ : F₀ Δ ≡ GΔ) (Γᴾ : F₀ Γ ≡ G) (σ : C [ Δ , Γ ]) (σM : D [ GΔ , G ]) → Type ℓHom'
  SubR Δᴾ Γᴾ σ σM = PathP (λ i → D [ Δᴾ i , Γᴾ i ]) (F₁ σ) σM

  -- (for terms the path between the types is part of the statement, and
  -- immaterial)
  TmR : (Γᴾ : F₀ Γ ≡ G) {A : X.Ty Γ} (a : X.Tm Γ A) {AM : Y.Ty G} (aM : Y.Tm G AM)
      → Type (ℓ-max ℓTy' ℓTm')
  TmR Γᴾ a aM = tmMorph a Y.≡Tm[ Γᴾ ] aM

  -- context extension
  ▹R : (Γᴾ : F₀ Γ ≡ G) {A : X.Ty Γ} {AM : Y.Ty G} → TyR Γᴾ A AM → F₀ (Γ X.▹ A) ≡ G Y.▹ AM
  ▹R {Γ = Γ} Γᴾ {A} Aᴾ = preserves▹ Γ A ∙ (λ i → Γᴾ i Y.▹ Aᴾ i)

  -- Over constant paths `▹R` is a path followed by `refl`
  ∙refl : {ℓ : Level} {x y : D .ob} {d : x ≡ y} (P : x ≡ y → Type ℓ) → P d → P (d ∙ refl)
  ∙refl {d = d} P = subst P (rUnit d)

  unTy : {x y : D .ob} {d : x ≡ y} {S : Y.Ty x} {T : Y.Ty y}
       → PathP (λ i → Y.Ty ((d ∙ refl) i)) S T → PathP (λ i → Y.Ty (d i)) S T
  unTy {d = d} {S} {T} = subst (λ e → PathP (λ i → Y.Ty (e i)) S T) (sym (rUnit d))

  unTm : {x y : D .ob} {d : x ≡ y} {S : Y.Ty x} {T : Y.Ty y} {a : Y.Tm x S} {b : Y.Tm y T}
       → a Y.≡Tm[ d ∙ refl ] b → a Y.≡Tm[ d ] b
  unTm {d = d} {a = a} {b} = subst (λ e → a Y.≡Tm[ e ] b) (sym (rUnit d))

  -- Types form a set, so a statement about a path between two types holds
  -- for all of them if it holds for one
  canon : {ℓ : Level} {x : D .ob} {S T : Y.Ty x} (c : S ≡ T) (P : S ≡ T → Type ℓ)
        → P c → (e : S ≡ T) → P e
  canon c P u e = subst P (Y.isSetTy _ _ _ c e) u

  opaque
    idR : (Γᴾ : F₀ Γ ≡ G) → SubR Γᴾ Γᴾ (C .id) (D .id)
    idR Γᴾ = ctxMorph .F-id ◁ (λ i → D .id {Γᴾ i})

    ⋆R : {Θᴾ : F₀ Θ ≡ GΘ} {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G}
         {τ : C [ Θ , Δ ]} {τM : D [ GΘ , GΔ ]} {σ : C [ Δ , Γ ]} {σM : D [ GΔ , G ]}
       → SubR Θᴾ Δᴾ τ τM → SubR Δᴾ Γᴾ σ σM → SubR Θᴾ Γᴾ (τ ⋆⟨ C ⟩ σ) (τM ⋆⟨ D ⟩ σM)
    ⋆R {τ = τ} {σ = σ} τᴾ σᴾ = ctxMorph .F-seq τ σ ◁ (λ i → τᴾ i ⋆⟨ D ⟩ σᴾ i)

    []TyR : {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G} {σ : C [ Δ , Γ ]} {σM : D [ GΔ , G ]}
            {A : X.Ty Γ} {AM : Y.Ty G}
          → TyR Γᴾ A AM → SubR Δᴾ Γᴾ σ σM → TyR Δᴾ (A X.[ σ ]Ty) (AM Y.[ σM ]Ty)
    []TyR {σ = σ} Aᴾ σᴾ = preserves[]Ty σ ◁ (λ i → Aᴾ i Y.[ σᴾ i ]Ty)

    []TmR : {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G} {σ : C [ Δ , Γ ]} {σM : D [ GΔ , G ]}
            {A : X.Ty Γ} {a : X.Tm Γ A} {AM : Y.Ty G} {aM : Y.Tm G AM}
          → TmR Γᴾ a aM → SubR Δᴾ Γᴾ σ σM → TmR Δᴾ (a X.[ σ ]Tm) (aM Y.[ σM ]Tm)
    []TmR {σ = σ} {a = a} (S , h) σᴾ =
      (preserves[]Ty σ , preserves[]Tm σ) Y.◁Tm ((λ i → S i Y.[ σᴾ i ]Ty) , (λ i → h i Y.[ σᴾ i ]Tm))

    pR : (A : X.Ty Γ) (G : D .ob) (Γᴾ : F₀ Γ ≡ G) (AM : Y.Ty G) (Aᴾ : TyR Γᴾ A AM)
       → SubR (▹R Γᴾ Aᴾ) Γᴾ X.p Y.p
    pR {Γ = Γ} A = J> J> ∙refl (λ e → PathP (λ i → D [ e i , F₀ Γ ]) (F₁ X.p) Y.p) preservesp

    qR : (Γᴾ : F₀ Γ ≡ G) {A : X.Ty Γ} {AM : Y.Ty G} (Aᴾ : TyR Γᴾ A AM) → TmR (▹R Γᴾ Aᴾ) X.q Y.q
    qR {Γ = Γ} Γᴾ {A} Aᴾ =
      Y._∙Tm[]_ {e = preserves▹ Γ A} {e' = λ i → Γᴾ i Y.▹ Aᴾ i}
        ((preserves[]Ty X.p ◁ (λ j → tyMorph A Y.[ preservesp j ]Ty)) , preservesq)
        ((λ i → Aᴾ i Y.[ Y.p ]Ty) , (λ i → Y.q {A = Aᴾ i}))

    ⟨⟩R : {A : X.Ty Γ} (a : X.Tm Γ A) (G : D .ob) (Γᴾ : F₀ Γ ≡ G) (AM : Y.Ty G)
          (Aᴾ : TyR Γᴾ A AM) (aM : Y.Tm G AM)
        → TmR Γᴾ a aM → SubR Γᴾ (▹R Γᴾ Aᴾ) X.⟨ a ⟩ Y.⟨ aM ⟩
    ⟨⟩R {Γ = Γ} {A} a = J> J> λ aM aᴾ → at aM (Y.≡Tm→≡ aᴾ)
      where
        at : (aM : Y.Tm (F₀ Γ) (tyMorph A)) → tmMorph a ≡ aM
           → SubR refl (▹R refl refl) X.⟨ a ⟩ Y.⟨ aM ⟩
        at = J> ∙refl (λ e → PathP (λ i → D [ F₀ Γ , e i ]) (F₁ X.⟨ a ⟩) Y.⟨ tmMorph a ⟩)
                      preserves⟨ a ⟩

    ⁺R : (A : X.Ty Γ) (σ : C [ Δ , Γ ]) (G : D .ob) (Γᴾ : F₀ Γ ≡ G) (AM : Y.Ty G)
         (Aᴾ : TyR Γᴾ A AM) (GΔ : D .ob) (Δᴾ : F₀ Δ ≡ GΔ) (σM : D [ GΔ , G ])
         (σᴾ : SubR Δᴾ Γᴾ σ σM) (Tᴾ : TyR Δᴾ (A X.[ σ ]Ty) (AM Y.[ σM ]Ty))
       → SubR (▹R Δᴾ Tᴾ) (▹R Γᴾ Aᴾ) (X._⁺ σ) (Y._⁺ σM)
    ⁺R {Γ = Γ} {Δ = Δ} A σ =
      J> J> J> J>
        canon (preserves[]Ty σ)
              (λ Tᴾ → SubR (▹R refl Tᴾ) (▹R refl refl) (X._⁺ σ) (Y._⁺ (F₁ σ)))
              (∙refl (λ e → PathP (λ i → D [ ▹R refl {A X.[ σ ]Ty} (preserves[]Ty σ) i , e i ])
                                  (F₁ (X._⁺ σ)) (Y._⁺ (F₁ σ)))
                     (preserves⁺ σ))

    ⟪⟫R : {A : X.Ty Γ} (σ : C [ Δ , Γ ]) (a : X.Tm Δ (A X.[ σ ]Ty)) (G : D .ob)
          (Γᴾ : F₀ Γ ≡ G) (AM : Y.Ty G) (Aᴾ : TyR Γᴾ A AM) (GΔ : D .ob) (Δᴾ : F₀ Δ ≡ GΔ)
          (σM : D [ GΔ , G ]) (σᴾ : SubR Δᴾ Γᴾ σ σM) (aM : Y.Tm GΔ (AM Y.[ σM ]Ty))
        → TmR Δᴾ a aM → SubR Δᴾ (▹R Γᴾ Aᴾ) (X.⟪_,_⟫ σ a) (Y.⟪_,_⟫ σM aM)
    ⟪⟫R {Γ = Γ} {Δ = Δ} σ a =
      J> J> J> J> λ aM aᴾ →
        ∙refl (λ e → PathP (λ i → D [ F₀ Δ , e i ]) (F₁ (X.⟪_,_⟫ σ a)) (Y.⟪_,_⟫ (F₁ σ) aM))
              (preserves⟪⟫ σ a aᴾ)

    -- a term that is equal to the variable
    qVar : (Γᴾ : F₀ Γ ≡ G) {A : X.Ty Γ} {AM : Y.Ty G} (Aᴾ : TyR Γᴾ A AM)
           {S : X.Ty (Γ X.▹ A)} {x : X.Tm (Γ X.▹ A) S} {SM : Y.Ty (G Y.▹ AM)}
           {xM : Y.Tm (G Y.▹ AM) SM}
         → x X.≡Tm X.q → xM Y.≡Tm Y.q → TmR (▹R Γᴾ Aᴾ) x xM
    qVar Γᴾ Aᴾ e eM = tmMorph≡Tm e Y.◁Tm (qR Γᴾ Aᴾ Y.▷Tm Y.symTm eM)
