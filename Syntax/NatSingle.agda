-- The structure for the natural numbers in a model, without pairing
module Syntax.NatSingle where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Nat

-- The structure for the natural numbers in a model uses pairing in three
-- places: the weakening `σ ⁺Nat`, the substitution `suc⁺`, and the successor
-- rule.  The syntax has no pairing, so it has `(σ ∘ p) ⁺ ∘ ⟨ qNat σ ⟩`,
-- `p ⁺ ∘ ⟨ Nsuc ⟩` and `⟨ n ⟩ ⁺ ∘ ⟨ _ ⟩` there.  This is the structure of a
-- model in that form.
module NatSingle {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (M : Algebraic.CwF C ℓTy ℓTm)
                 (MN : Nat-Structure M) where

  private
    module C = Category C
    module M = Algebraic.CwF M

    variable
      G G' : C.ob

  open Nat-Structure MN

  wkS : (σ : C [ G' , G ]) → C [ G' M.▹ NatTy , G M.▹ NatTy ]
  wkS σ = (σ C.∘ M.p) M.⁺ C.∘ M.⟨ qNat σ ⟩

  wk≡ : (σ : C [ G' , G ]) → σ ⁺Nat ≡ wkS σ
  wk≡ σ = M.⟪⟫≡⁺∘⟨⟩ (σ C.∘ M.p) (qNat σ)

  sucS : C [ G M.▹ NatTy , G M.▹ NatTy ]
  sucS = M.p M.⁺ C.∘ M.⟨ Nsuc ⟩

  suc≡ : suc⁺ {G} ≡ sucS
  suc≡ = M.⟪⟫≡⁺∘⟨⟩ M.p Nsuc

  -- the successor commutes with weakening
  suc⁺-nat : (σ : C [ G' , G ]) → suc⁺ C.∘ σ ⁺Nat ≡ σ ⁺Nat C.∘ suc⁺
  suc⁺-nat σ =
    M.⟪⟫-ext ( C.⋆Assoc (σ ⁺Nat) suc⁺ M.p
             ∙ cong (C._∘ σ ⁺Nat) (M.p⟪⟫ M.p Nsuc)
             ∙ M.p⟪⟫ (σ C.∘ M.p) (qNat σ)
             ∙ sym ( C.⋆Assoc suc⁺ (σ ⁺Nat) M.p
                   ∙ cong (C._∘ suc⁺) (M.p⟪⟫ (σ C.∘ M.p) (qNat σ))
                   ∙ sym (C.⋆Assoc suc⁺ M.p σ)
                   ∙ cong (σ C.∘_) (M.p⟪⟫ M.p Nsuc)))
             (       M.[][]Tm M.q (σ ⁺Nat) suc⁺
               M.∙Tm M.cong[]Tm (M.q⟪⟫ M.p Nsuc) refl
               M.∙Tm Nsuc[]Tm σ
               M.∙Tm M.symTm (       M.[][]Tm M.q suc⁺ (σ ⁺Nat)
                               M.∙Tm M.cong[]Tm (M.q⟪⟫ (σ C.∘ M.p) (qNat σ)) refl
                               M.∙Tm M.cong[]Tm (qNat≡q σ) refl
                               M.∙Tm M.q⟪⟫ M.p Nsuc))

  sucσ-nat : (σ : C [ G' , G ]) (A : M.Ty (G M.▹ NatTy))
           → sucσ {A = A} C.∘ (σ ⁺Nat) M.⁺ ≡ σ ⁺Nat C.∘ sucσ {A = A M.[ σ ⁺Nat ]Ty}
  sucσ-nat σ A =
      sym (C.⋆Assoc ((σ ⁺Nat) M.⁺) M.p suc⁺)
    ∙ cong (suc⁺ C.∘_) (M.p∘⁺ (σ ⁺Nat))
    ∙ C.⋆Assoc (M.p {A = A M.[ σ ⁺Nat ]Ty}) (σ ⁺Nat) suc⁺
    ∙ cong (C._∘ M.p {A = A M.[ σ ⁺Nat ]Ty}) (suc⁺-nat σ)
    ∙ sym (C.⋆Assoc (M.p {A = A M.[ σ ⁺Nat ]Ty}) suc⁺ (σ ⁺Nat))

  -- the successor case, retyped
  -- (opaque, so that comparing two eliminators does not unfold the proof of
  -- `suc≡`)
  opaque
    As← : {A : M.Ty (G M.▹ NatTy)}
        → M.Tm (G M.▹ NatTy M.▹ A) (A M.[ sucS C.∘ M.p ]Ty)
        → M.Tm (G M.▹ NatTy M.▹ A) (A M.[ sucσ ]Ty)
    As← {A = A} = subst (M.Tm _) (λ i → A M.[ suc≡ (~ i) C.∘ M.p ]Ty)

    As←≡ : {A : M.Ty (G M.▹ NatTy)} (As : M.Tm (G M.▹ NatTy M.▹ A) (A M.[ sucS C.∘ M.p ]Ty))
         → As← As M.≡Tm As
    As←≡ As = M.subst≡Tm _ As

  Nsuc[]S : (σ : C [ G' , G ]) → Nsuc M.[ wkS σ ]Tm M.≡Tm Nsuc
  Nsuc[]S σ = M.cong[]Tm M.reflTm (sym (wk≡ σ)) M.∙Tm Nsuc[]Tm σ

  Nat-elimS : (A : M.Ty (G M.▹ NatTy))
              (Az : M.Tm G (A M.[ M.⟨ Nzero ⟩ ]Ty))
              (As : M.Tm (G M.▹ NatTy M.▹ A) (A M.[ sucS C.∘ M.p ]Ty))
            → M.Tm (G M.▹ NatTy) A
  Nat-elimS A Az As = Nat-elim A Az (As← As)

  Nat-elimβ-zS : (A : M.Ty (G M.▹ NatTy))
                 (Az : M.Tm G (A M.[ M.⟨ Nzero ⟩ ]Ty))
                 (As : M.Tm (G M.▹ NatTy M.▹ A) (A M.[ sucS C.∘ M.p ]Ty))
               → Nat-elimS A Az As M.[ M.⟨ Nzero ⟩ ]Tm ≡ Az
  Nat-elimβ-zS A Az As = Nat-elimβ-z A Az (As← As)

  Nat-elimβ-sS : (A : M.Ty (G M.▹ NatTy))
                 (Az : M.Tm G (A M.[ M.⟨ Nzero ⟩ ]Ty))
                 (As : M.Tm (G M.▹ NatTy M.▹ A) (A M.[ sucS C.∘ M.p ]Ty))
                 (n : M.Tm G NatTy)
               → As M.[ M.⟨ n ⟩ M.⁺ C.∘ M.⟨ Nat-elimS A Az As M.[ M.⟨ n ⟩ ]Tm ⟩ ]Tm
                 M.≡Tm Nat-elimS A Az As M.[ sucS C.∘ M.⟨ n ⟩ ]Tm
  Nat-elimβ-sS A Az As n =
          M.cong[]Tm (M.symTm (As←≡ As)) (sym (M.⟪⟫≡⁺∘⟨⟩ M.⟨ n ⟩ _))
    M.∙Tm Nat-elimβ-s A Az (As← As) n
    M.∙Tm M.cong[]Tm M.reflTm (cong (C._∘ M.⟨ n ⟩) suc≡)

  Nat-elim[]S : (A : M.Ty (G M.▹ NatTy))
                (Az : M.Tm G (A M.[ M.⟨ Nzero ⟩ ]Ty))
                (As : M.Tm (G M.▹ NatTy M.▹ A) (A M.[ sucS C.∘ M.p ]Ty))
                (σ : C [ G' , G ])
                {Az' : M.Tm G' (A M.[ wkS σ ]Ty M.[ M.⟨ Nzero ⟩ ]Ty)}
              → Az M.[ σ ]Tm M.≡Tm Az'
              → {As' : M.Tm (G' M.▹ NatTy M.▹ A M.[ wkS σ ]Ty) (A M.[ wkS σ ]Ty M.[ sucS C.∘ M.p ]Ty)}
              → As M.[ wkS σ M.⁺ ]Tm M.≡Tm As'
              → Nat-elimS A Az As M.[ wkS σ ]Tm ≡ Nat-elimS (A M.[ wkS σ ]Ty) Az' As'
  Nat-elim[]S {G} {G'} A Az As σ {Az'} pz {As'} ps =
    J (λ w _ → {Az' : M.Tm G' (A M.[ w ]Ty M.[ M.⟨ Nzero ⟩ ]Ty)}
             → Az M.[ σ ]Tm M.≡Tm Az'
             → {As' : M.Tm (G' M.▹ NatTy M.▹ A M.[ w ]Ty) (A M.[ w ]Ty M.[ sucS C.∘ M.p ]Ty)}
             → As M.[ w M.⁺ ]Tm M.≡Tm As'
             → Nat-elimS A Az As M.[ w ]Tm ≡ Nat-elimS (A M.[ w ]Ty) Az' As')
      (λ {Az'} pz {As'} ps →
         Nat-elim[]Tm A Az (As← As) σ {Az' = Az'} pz {As' = As← As'}
                      (      M.cong[]Tm (As←≡ As) refl
                       M.∙Tm ps
                       M.∙Tm M.symTm (As←≡ As')))
      (wk≡ σ) {Az'} pz {As'} ps
