module ACwF.StrictMorphism.Base where

open import Agda.Primitive using (_⊔_)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base

open Category
open Functor
open Algebraic
open Algebraic.CwF

-- (not private: the files on morphisms use the same names)
variable
  ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level

module _ (C : Category ℓOb ℓHom) (D : Category ℓOb' ℓHom') where

  private
    variable
      Γ Δ : C .ob

  -- A strict morphism of CwFs: the empty context and context extension are
  -- preserved up to equality (a path), not merely up to isomorphism. Over a
  -- category with a set of objects this is preservation on the nose; over a
  -- univalent category a path between objects is an isomorphism, so there it
  -- is what is usually called a weak morphism.
  record CwFMorphism (X : CwF C ℓTy ℓTm) (Y : CwF D ℓTy' ℓTm') :
                     Type (ℓOb ⊔ ℓHom ⊔ ℓOb' ⊔ ℓHom' ⊔ ℓTy ⊔ ℓTm ⊔ ℓTy' ⊔ ℓTm') where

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
                            (tmMorph (X ._[_]Tm x σ))
                            (Y ._[_]Tm (tmMorph x) (ctxMorph .F-hom σ))

      preserves▹ : ∀ Γ A → ctxMorph .F-ob (X ._▹_ Γ A) ≡ Y ._▹_ (ctxMorph .F-ob Γ) (tyMorph A)

      preservesp : {A : X .Ty Γ}
                 → PathP (λ i → D [ preserves▹ Γ A i , ctxMorph .F-ob Γ ])
                         (ctxMorph .F-hom (X .p)) (Y .p)

      preservesq : {A : X .Ty Γ}
                 → PathP (λ i → Y .Tm (preserves▹ Γ A i) ((preserves[]Ty (X .p)
                              ◁ (λ j → Y ._[_]Ty (tyMorph A) (preservesp j))) i))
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
               → PathP (λ i → D [ ( preserves▹ Δ (X ._[_]Ty A σ)
                                  ∙ cong (Y ._▹_ (ctxMorph .F-ob Δ)) (preserves[]Ty σ)) i
                                  , preserves▹ Γ A i ])
                       (ctxMorph .F-hom (X ._⁺ σ))
                       (Y ._⁺ (ctxMorph .F-hom σ))
    preserves⁺ {A = A} σ =
      Y.⟪⟫-extP _ (preserves▹ _ A) preservesp preservesq'
        (projL ◁ (λ i → pp i ⋆⟨ D ⟩ F₁ σ) ▷ sym (Y.p∘⁺ (F₁ σ)))
        ( (Y.symTm (preserves[]Tm' X.q (X._⁺ σ)) Y.∙Tm tmMorph≡Tm (X.q[⁺]Tm σ))
        Y.◁Tm ((preservesq' Y.∙Tm[] qE)
        Y.▷Tm Y.symTm (Y.q[⁺]Tm (F₁ σ))))
      where
        E : tyMorph (A X.[ σ ]Ty) ≡ tyMorph A Y.[ F₁ σ ]Ty
        E = preserves[]Ty σ

        -- the variable, along the second step of the domain's path
        qE : Y.q {A = tyMorph (A X.[ σ ]Ty)} Y.≡Tm[ cong (F₀ _ Y.▹_) E ] Y.q {A = tyMorph A Y.[ F₁ σ ]Ty}
        qE = (λ i → E i Y.[ Y.p ]Ty) , (λ i → Y.q {A = E i})

        projL : F₁ (X._⁺ σ) ⋆⟨ D ⟩ F₁ X.p ≡ F₁ X.p ⋆⟨ D ⟩ F₁ σ
        projL = sym (ctxMorph .F-seq (X._⁺ σ) X.p) ∙ cong F₁ (X.p∘⁺ σ) ∙ ctxMorph .F-seq X.p σ

        -- the projection out of the domain, along both steps of its path
        pp : PathP (λ i → D [ (preserves▹ _ (A X.[ σ ]Ty) ∙ cong (F₀ _ Y.▹_) E) i , F₀ _ ])
                   (F₁ X.p) Y.p
        pp = compPathP' {B = λ x → D [ x , F₀ _ ]} preservesp (λ i → Y.p {A = E i})


-- Two morphisms of CwFs are equal as soon as their actions on contexts,
-- types and terms are, together with the two paths for the empty context and
-- for context extension. The remaining laws are equations in sets.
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
    (ty  : ∀ {Γ} (A : X.Ty Γ)
         → PathP (λ i → Y.Ty (c i .F-ob Γ)) (F.tyMorph A) (G.tyMorph A))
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
      s[]Ty σ = isProp→PathP (λ i → Y.isSetTy (c i .F-ob _) (ty (_ X.[ σ ]Ty) i) (ty _ i Y.[ c i .F-hom σ ]Ty))
                             (F.preserves[]Ty σ) (G.preserves[]Ty σ)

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
