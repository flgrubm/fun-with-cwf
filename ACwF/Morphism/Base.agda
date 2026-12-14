module ACwF.Morphism.Base where

open import Cubical.Foundations.Prelude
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

module _ {ℓOb ℓHom ℓOb' ℓHom'} (C : Category ℓOb ℓHom) (D : Category ℓOb' ℓHom') where
  record CwFMorphism {ℓTy ℓTm ℓTy' ℓTm'} (X : CwF C ℓTy ℓTm) (Y : CwF D ℓTy' ℓTm') : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓTy' ℓTm'))))))) where
    no-eta-equality

    field
      ctxMorph : Functor C D
      tyMorph : {Γ : C .ob} → X .Ty Γ → Y .Ty (ctxMorph .F-ob Γ)
      tmMorph : {Γ : C .ob} {A : X .Ty Γ} → X .Tm Γ A → Y .Tm (ctxMorph .F-ob Γ) (tyMorph A)

      preserves⟨⟩ : ctxMorph .F-ob (X .⟨⟩ .fst) ≡ Y .⟨⟩ .fst

      preserves[]Ty : ∀ {Γ} {Δ} {A : X .Ty Γ} (σ : C [ Δ , Γ ])
        → tyMorph (X ._[_]Ty A σ) ≡ Y ._[_]Ty (tyMorph A) (ctxMorph .F-hom σ)

      preserves[]Tm : ∀ {Γ} {Δ} {A : X .Ty Γ} {x : X .Tm Γ A} (σ : C [ Δ , Γ ])
        → PathP (λ i → Y .Tm (ctxMorph .F-ob Δ) (preserves[]Ty {A = A} σ i))
          (tmMorph (X ._[_]Tm x σ))
          (Y ._[_]Tm (tmMorph x) (ctxMorph .F-hom σ))

    field
      preserves▹ : ∀ Γ A → ctxMorph .F-ob (X ._▹_ Γ A) ≡ Y ._▹_ (ctxMorph .F-ob Γ) (tyMorph A)

      preservesp : ∀ {Γ} {A : X .Ty Γ}
        → PathP (λ i → D [ preserves▹ Γ A i , ctxMorph .F-ob Γ ])
            (ctxMorph .F-hom (X .p))
            (Y .p)

      preservesq : ∀ {Γ} {A : X .Ty Γ}
        → PathP (λ i → Y .Tm (preserves▹ Γ A i) ((preserves[]Ty (X .p) ◁ (λ j → Y ._[_]Ty (tyMorph A) (preservesp j))) i))
            (tmMorph (X .q))
            (Y .q)

    -- | Derived: the remaining operations are preserved

    private
      module X = CwF X
      module Y = CwF Y

      F₀ : C .ob → D .ob
      F₀ = ctxMorph .F-ob

      F₁ : ∀ {Δ Γ} → C [ Δ , Γ ] → D [ F₀ Δ , F₀ Γ ]
      F₁ = ctxMorph .F-hom

      -- the laws for substitution and for the variable, as equalities of terms
      preserves[]Tm' : ∀ {Γ Δ} {A : X.Ty Γ} (x : X.Tm Γ A) (σ : C [ Δ , Γ ])
        → tmMorph (x X.[ σ ]Tm) Y.≡Tm tmMorph x Y.[ F₁ σ ]Tm
      preserves[]Tm' x σ = preserves[]Ty σ , preserves[]Tm σ

      preservesq' : ∀ {Γ} {A : X.Ty Γ} → tmMorph (X.q {A = A}) Y.≡Tm[ preserves▹ Γ A ] Y.q
      preservesq' = _ , preservesq

    -- the action on terms respects equality of terms
    tmMorph≡Tm : ∀ {Γ} {A B : X.Ty Γ} {a : X.Tm Γ A} {b : X.Tm Γ B}
      → a X.≡Tm b
      → tmMorph a Y.≡Tm tmMorph b
    tmMorph≡Tm (e , h) = cong tyMorph e , congP (λ _ → tmMorph) h

    preserves⟪⟫ : ∀ {Γ Δ} {A : X.Ty Γ} (σ : C [ Δ , Γ ]) (a : X.Tm Δ (A X.[ σ ]Ty))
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

    preserves⟨_⟩ : ∀ {Γ} {A : X .Ty Γ} (a : X .Tm Γ A)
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

    preserves⁺ : ∀ {Γ Δ} {A : X .Ty Γ} (σ : C [ Δ , Γ ])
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
