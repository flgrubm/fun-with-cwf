-- The structure for identity types in a model, without pairing
module Syntax.IdSingle where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Id

-- The structure for identity types in a model uses pairing in two places:
-- the substitution `reflSub a` and the weakening `σ ⁺Id`.  The syntax has
-- `⟨ a ⟩ ⁺ ∘ ⟨ reflId' a ⟩` and `(σ ⁺ ∘ p) ⁺ ∘ ⟨ qId a σ ⟩` there.  This is
-- the eliminator of a model in that form.
module IdSingle {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (M : Algebraic.CwF C ℓTy ℓTm)
                (MI : Id-Structure M) where

  private
    module C = Category C
    module M = Algebraic.CwF M

    variable
      G G' : C.ob

  open Id-Structure MI

  reflS : {A : M.Ty G} (a : M.Tm G A) → C [ G , IdCtx A a ]
  reflS a = M.⟨ a ⟩ M.⁺ C.∘ M.⟨ reflId' a ⟩

  refl≡ : {A : M.Ty G} (a : M.Tm G A) → reflSub a ≡ reflS a
  refl≡ a = M.⟪⟫≡⁺∘⟨⟩ M.⟨ a ⟩ (reflId' a)

  wkS : {A : M.Ty G} (a : M.Tm G A) (σ : C [ G' , G ])
      → C [ IdCtx (A M.[ σ ]Ty) (a M.[ σ ]Tm) , IdCtx A a ]
  wkS a σ = (σ M.⁺ C.∘ M.p) M.⁺ C.∘ M.⟨ qId a σ ⟩

  wk≡ : {A : M.Ty G} (a : M.Tm G A) (σ : C [ G' , G ]) → _⁺Id {a = a} σ ≡ wkS a σ
  wk≡ a σ = M.⟪⟫≡⁺∘⟨⟩ (σ M.⁺ C.∘ M.p) (qId a σ)

  -- the substitution into the context of the motive commutes with weakening
  reflSub-nat : {A : M.Ty G} (a : M.Tm G A) (σ : C [ G' , G ])
              → reflSub a C.∘ σ ≡ _⁺Id {a = a} σ C.∘ reflSub (a M.[ σ ]Tm)
  reflSub-nat a σ = M.⟪⟫-ext e1 e2
    where
      a' = a M.[ σ ]Tm

      e1 : M.p C.∘ (reflSub a C.∘ σ) ≡ M.p C.∘ (_⁺Id {a = a} σ C.∘ reflSub a')
      e1 = C.⋆Assoc σ (reflSub a) M.p
         ∙ cong (C._∘ σ) (M.p⟪⟫ M.⟨ a ⟩ (reflId' a))
         ∙ M.⟨⟩∘ a σ
         ∙ sym ( C.⋆Assoc (reflSub a') (_⁺Id {a = a} σ) M.p
               ∙ cong (C._∘ reflSub a') (M.p⟪⟫ (σ M.⁺ C.∘ M.p) (qId a σ))
               ∙ sym (C.⋆Assoc (reflSub a') M.p (σ M.⁺))
               ∙ cong (σ M.⁺ C.∘_) (M.p⟪⟫ M.⟨ a' ⟩ (reflId' a')))

      e2 : M.q M.[ reflSub a C.∘ σ ]Tm M.≡Tm M.q M.[ _⁺Id {a = a} σ C.∘ reflSub a' ]Tm
      e2 =       M.[][]Tm M.q σ (reflSub a)
           M.∙Tm M.cong[]Tm (M.q⟪⟫ M.⟨ a ⟩ (reflId' a) M.∙Tm M.symTm (reflId≡reflId' a)) refl
           M.∙Tm reflId[]Tm a σ
           M.∙Tm M.symTm (       M.[][]Tm M.q (reflSub a') (_⁺Id {a = a} σ)
                           M.∙Tm M.cong[]Tm (M.q⟪⟫ (σ M.⁺ C.∘ M.p) (qId a σ) M.∙Tm qId≡q a σ) refl
                           M.∙Tm M.q⟪⟫ M.⟨ a' ⟩ (reflId' a')
                           M.∙Tm M.symTm (reflId≡reflId' a'))

  -- the method, retyped (opaque, so that comparing two eliminators does not
  -- unfold the proof of `refl≡`)
  opaque
    d← : {A : M.Ty G} {a : M.Tm G A} {P : M.Ty (IdCtx A a)}
       → M.Tm G (P M.[ reflS a ]Ty) → M.Tm G (P M.[ reflSub a ]Ty)
    d← {a = a} {P} = subst (M.Tm _) (λ i → P M.[ refl≡ a (~ i) ]Ty)

    d←≡ : {A : M.Ty G} {a : M.Tm G A} {P : M.Ty (IdCtx A a)} (d : M.Tm G (P M.[ reflS a ]Ty))
        → d← d M.≡Tm d
    d←≡ d = M.subst≡Tm _ d

  Id-elimS : {A : M.Ty G} (a : M.Tm G A) (P : M.Ty (IdCtx A a))
             (d : M.Tm G (P M.[ reflS a ]Ty))
           → M.Tm (IdCtx A a) P
  Id-elimS a P d = Id-elim a P (d← d)

  Id-elimβS : {A : M.Ty G} (a : M.Tm G A) (P : M.Ty (IdCtx A a))
              (d : M.Tm G (P M.[ reflS a ]Ty))
            → Id-elimS a P d M.[ reflS a ]Tm ≡ d
  Id-elimβS a P d =
    M.≡Tm→≡ (      M.cong[]Tm M.reflTm (sym (refl≡ a))
             M.∙Tm M.≡→≡Tm (Id-elimβ a P (d← d))
             M.∙Tm d←≡ d)

  Id-elim[]S : {A : M.Ty G} (a : M.Tm G A) (P : M.Ty (IdCtx A a))
               (d : M.Tm G (P M.[ reflS a ]Ty))
               (σ : C [ G' , G ])
               {d' : M.Tm G' (P M.[ wkS a σ ]Ty M.[ reflS (a M.[ σ ]Tm) ]Ty)}
             → d M.[ σ ]Tm M.≡Tm d'
             → Id-elimS a P d M.[ wkS a σ ]Tm ≡ Id-elimS (a M.[ σ ]Tm) (P M.[ wkS a σ ]Ty) d'
  Id-elim[]S {G} {G'} a P d σ {d'} pd =
    J (λ w _ → {d' : M.Tm G' (P M.[ w ]Ty M.[ reflS (a M.[ σ ]Tm) ]Ty)}
             → d M.[ σ ]Tm M.≡Tm d'
             → Id-elimS a P d M.[ w ]Tm ≡ Id-elimS (a M.[ σ ]Tm) (P M.[ w ]Ty) d')
      (λ {d'} pd →
         Id-elim[]Tm a P (d← d) σ {d' = d← d'}
                     (M.cong[]Tm (d←≡ d) refl M.∙Tm pd M.∙Tm M.symTm (d←≡ d')))
      (wk≡ a σ) {d'} pd
