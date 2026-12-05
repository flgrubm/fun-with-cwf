-- Paths between morphisms of CwFs
module ACwF.Morphism.Path where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Morphism.Base

open Category
open Functor
open CwFMorphism

-- Two morphisms of CwFs are equal as soon as their actions on contexts,
-- types and terms are, together with the two paths for the empty context and
-- for context extension.  The remaining laws are equations in sets.
module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F G : CwFMorphism C D X Y) where

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module F = CwFMorphism F
    module G = CwFMorphism G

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
      s[]Ty : ∀ {Γ Δ} {A : X.Ty Γ} (σ : C [ Δ , Γ ])
            → PathP (λ i → ty (A X.[ σ ]Ty) i ≡ ty A i Y.[ c i .F-hom σ ]Ty)
                    (F.preserves[]Ty σ) (G.preserves[]Ty σ)
      s[]Ty σ = isProp→PathP (λ i → Y.isSetTy _ _ _) _ _

      s[]Tm : ∀ {Γ Δ} {A : X.Ty Γ} {x : X.Tm Γ A} (σ : C [ Δ , Γ ])
            → PathP (λ i → PathP (λ j → Y.Tm (c i .F-ob Δ) (s[]Ty {A = A} σ i j))
                                 (tm (x X.[ σ ]Tm) i) (tm x i Y.[ c i .F-hom σ ]Tm))
                    (F.preserves[]Tm σ) (G.preserves[]Tm σ)
      s[]Tm σ = isProp→PathP (λ i → isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _) _ _

      sp : ∀ {Γ} {A : X.Ty Γ}
         → PathP (λ i → PathP (λ j → D [ ext Γ A i j , c i .F-ob Γ ]) (c i .F-hom (X.p {A = A})) Y.p)
                 F.preservesp G.preservesp
      sp = isProp→PathP (λ i → isOfHLevelPathP' 1 (D .isSetHom) _ _) _ _

      sq : ∀ {Γ} {A : X.Ty Γ}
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
