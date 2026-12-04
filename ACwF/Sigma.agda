module ACwF.Sigma where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf

  private variable
    Δ Γ : Ctx

  record Σ-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      ΣTy : (A : Ty Γ) (B : Ty (Γ ▹ A))
          → -----------------------------
            Ty Γ

      Σ[]Ty : (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Δ ⟶ Γ)
            → -------------------------------------------------
              ΣTy A B [ σ ]Ty ≡ ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)

      ΣTmIso : (A : Ty Γ) (B : Ty (Γ ▹ A))
             → --------------------------------------------------------------
               Iso (Tm Γ (ΣTy A B)) (Σ[ a ∈ Tm Γ A ] Tm Γ (B [ ⟨ a ⟩ ]Ty))

    pair : {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
         → ------------------------------------------------------------------
           Tm Γ (ΣTy A B)
    pair a b = ΣTmIso _ _ .Iso.inv (a , b)

    π₁ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B))
       → -------------------------------------------------
         Tm Γ A
    π₁ t = ΣTmIso _ _ .Iso.fun t .fst

    π₂ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B))
       → -------------------------------------------------
         Tm Γ (B [ ⟨ π₁ t ⟩ ]Ty)
    π₂ t = ΣTmIso _ _ .Iso.fun t .snd

    Σβ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
       → ------------------------------------------------------------------
         (π₁ (pair a b) , π₂ (pair a b)) ≡ (a , b)
    Σβ a b = ΣTmIso _ _ .Iso.sec (a , b)

    Ση : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B))
       → -------------------------------------------------
         pair (π₁ t) (π₂ t) ≡ t
    Ση = ΣTmIso _ _ .Iso.ret

    field
      pair[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty)) (σ : Δ ⟶ Γ)
                 {b' : Tm Δ (B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)}
               → b [ σ ]Tm ≡Tm b'
               → ------------------------------------------
                 pair a b [ σ ]Tm ≡Tm pair (a [ σ ]Tm) b'

    -- Naturality of the projections follows from that of pair
    private
      π[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B)) (σ : Δ ⟶ Γ)
              {t' : Tm Δ (ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))}
            → t [ σ ]Tm ≡Tm t'
            → Path (Σ[ a ∈ Tm Δ (A [ σ ]Ty) ] Tm Δ (B [ σ ⁺ ]Ty [ ⟨ a ⟩ ]Ty))
                   (π₁ t [ σ ]Tm , subst (Tm Δ) ([⟨⟩][]Ty B (π₁ t) σ) (π₂ t [ σ ]Tm))
                   (π₁ t' , π₂ t')
      π[]Tm {Δ = Δ} {B = B} t σ {t'} pt' = sym (Σβ _ b') ∙ cong (ΣTmIso _ _ .Iso.fun) r
        where
          -- `π₂ t [ σ ]Tm`, retyped
          b' : Tm Δ (B [ σ ⁺ ]Ty [ ⟨ π₁ t [ σ ]Tm ⟩ ]Ty)
          b' = subst (Tm Δ) ([⟨⟩][]Ty B (π₁ t) σ) (π₂ t [ σ ]Tm)

          r : pair (π₁ t [ σ ]Tm) b' ≡ t'
          r = ≡Tm→≡ ( symTm (pair[]Tm (π₁ t) (π₂ t) σ (symTm (subst≡Tm _ _)))
                    ∙Tm cong[]Tm (≡→≡Tm (Ση t)) refl
                    ∙Tm pt')

    π₁[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B)) (σ : Δ ⟶ Γ)
             {t' : Tm Δ (ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))}
           → t [ σ ]Tm ≡Tm t'
           → ---------------------
             π₁ t [ σ ]Tm ≡ π₁ t'
    π₁[]Tm t σ pt' = cong fst (π[]Tm t σ pt')

    π₂[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B)) (σ : Δ ⟶ Γ)
             {t' : Tm Δ (ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))}
           → t [ σ ]Tm ≡Tm t'
           → -----------------------
             π₂ t [ σ ]Tm ≡Tm π₂ t'
    π₂[]Tm {B = B} t σ pt' =
      symTm (subst≡Tm ([⟨⟩][]Ty B (π₁ t) σ) (π₂ t [ σ ]Tm))
      ∙Tm ((λ i → B [ σ ⁺ ]Ty [ ⟨ π[]Tm t σ pt' i .fst ⟩ ]Ty) , cong snd (π[]Tm t σ pt'))
