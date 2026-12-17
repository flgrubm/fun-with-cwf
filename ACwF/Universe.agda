module ACwF.Universe where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Pi
open import ACwF.Sigma

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_ ; ⋆Assoc ; ⋆IdL ; ⋆IdR)

  private variable
    Δ Γ : Ctx

  -- A universe (Angiuli–Gratzer, Structure 6.4.17, first two points): a type
  -- `UTy` of codes and a family `ElTy` over it.  A code `c : Tm Γ UTy` decodes
  -- to `El c = ElTy [ ⟨ c ⟩ ]Ty`.  Closure under type formers is extra
  -- structure: `Univ-Π-Structure`, `Univ-Σ-Structure`.
  record Univ-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      UTy : Ty Γ

      U[]Ty : (σ : Δ ⟶ Γ)
            → -------------------
              UTy [ σ ]Ty ≡ UTy

    -- The variable, retyped for weakening into Δ ▹ UTy (Forded)
    field
      qU : (σ : Δ ⟶ Γ)
         → ----------------------------------
           Tm (Δ ▹ UTy) (UTy [ σ ∘ p ]Ty)

      qU≡q : (σ : Δ ⟶ Γ)
           → --------------
             qU σ ≡Tm q

    -- Weakening into Δ ▹ UTy
    _⁺U : (σ : Δ ⟶ Γ)
        → -------------------
          Δ ▹ UTy ⟶ Γ ▹ UTy
    σ ⁺U = ⟪ σ ∘ p , qU σ ⟫

    field
      ElTy : Ty (Γ ▹ UTy)

      ElTy[]Ty : (σ : Δ ⟶ Γ)
               → ---------------------
                 ElTy [ σ ⁺U ]Ty ≡ ElTy

    -- Decoding a code
    El : Tm Γ UTy → Ty Γ
    El c = ElTy [ ⟨ c ⟩ ]Ty

    -- The variable of a decoding, retyped for weakening (Forded)
    field
      qEl : (c : Tm Γ UTy) (σ : Δ ⟶ Γ) {c' : Tm Δ UTy}
          → c [ σ ]Tm ≡Tm c'
          → -------------------------------------------
            Tm (Δ ▹ El c') (El c [ σ ∘ p ]Ty)

      qEl≡q : (c : Tm Γ UTy) (σ : Δ ⟶ Γ) {c' : Tm Δ UTy} (pc : c [ σ ]Tm ≡Tm c')
            → -------------------------------------------------------------------
              qEl c σ pc ≡Tm q

    -- Weakening into Δ ▹ El c'
    _⁺El_ : {c : Tm Γ UTy} {c' : Tm Δ UTy} (σ : Δ ⟶ Γ)
          → c [ σ ]Tm ≡Tm c'
          → --------------------------
            Δ ▹ El c' ⟶ Γ ▹ El c
    _⁺El_ {c = c} σ pc = ⟪ σ ∘ p , qEl c σ pc ⟫

    -- Instantiating the variable of `Γ ▹ UTy` commutes with weakening
    ⟨⟩∘⁺U : (c : Tm Γ UTy) (σ : Δ ⟶ Γ) {c' : Tm Δ UTy}
          → c [ σ ]Tm ≡Tm c'
          → -------------------------------
            ⟨ c ⟩ ∘ σ ≡ σ ⁺U ∘ ⟨ c' ⟩
    ⟨⟩∘⁺U c σ {c'} pc = ⟪⟫-ext lp lq
      where
        lp : p ∘ (⟨ c ⟩ ∘ σ) ≡ p ∘ (σ ⁺U ∘ ⟨ c' ⟩)
        lp = ⋆Assoc σ ⟨ c ⟩ p ∙ cong (_∘ σ) (p∘⟨⟩≡id c) ∙ ⋆IdR σ
           ∙ sym ( ⋆Assoc ⟨ c' ⟩ (σ ⁺U) p ∙ cong (_∘ ⟨ c' ⟩) (p⟪⟫ (σ ∘ p) (qU σ))
                 ∙ sym (⋆Assoc ⟨ c' ⟩ p σ) ∙ cong (σ ∘_) (p∘⟨⟩≡id c') ∙ ⋆IdL σ)

        lq : q [ ⟨ c ⟩ ∘ σ ]Tm ≡Tm q [ σ ⁺U ∘ ⟨ c' ⟩ ]Tm
        lq = [][]Tm q σ ⟨ c ⟩ ∙Tm cong[]Tm (q[⟨⟩]Tm c) refl ∙Tm pc
           ∙Tm symTm (q[⟨⟩]Tm c')
           ∙Tm cong[]Tm (symTm (qU≡q σ)) refl
           ∙Tm cong[]Tm (symTm (q⟪⟫ (σ ∘ p) (qU σ))) refl
           ∙Tm symTm ([][]Tm q ⟨ c' ⟩ (σ ⁺U))

    -- Decoding commutes with substitution
    El[]Ty : (c : Tm Γ UTy) (σ : Δ ⟶ Γ) {c' : Tm Δ UTy}
           → c [ σ ]Tm ≡Tm c'
           → -------------------------
             El c [ σ ]Ty ≡ El c'
    El[]Ty c σ {c'} pc =
        sym ([][]Ty ElTy σ ⟨ c ⟩)
      ∙ cong (ElTy [_]Ty) (⟨⟩∘⁺U c σ pc)
      ∙ [][]Ty ElTy ⟨ c' ⟩ (σ ⁺U)
      ∙ cong (_[ ⟨ c' ⟩ ]Ty) (ElTy[]Ty σ)

  -- Closure of a universe under Π and Σ (Angiuli–Gratzer, Structure 6.4.17,
  -- last three points, for these two connectives): a code for the Π (Σ) of
  -- a code and a family of codes over its decoding, decoding to the Π (Σ) of
  -- the decodings, and stable under substitution.
  module _ (U : Univ-Structure) where
    open Univ-Structure U

    module _ (Πs : Π-Structure cwf) where
      open Π-Structure Πs

      record Univ-Π-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

        no-eta-equality

        field
          piU : (c : Tm Γ UTy) (d : Tm (Γ ▹ El c) UTy)
              → ----------------------------------------
                Tm Γ UTy

          El-piU : (c : Tm Γ UTy) (d : Tm (Γ ▹ El c) UTy)
                 → ----------------------------------------
                   El (piU c d) ≡ ΠTy (El c) (El d)

          piU[]Tm : (c : Tm Γ UTy) (d : Tm (Γ ▹ El c) UTy) (σ : Δ ⟶ Γ)
                    {c' : Tm Δ UTy} (pc : c [ σ ]Tm ≡Tm c')
                    {d' : Tm (Δ ▹ El c') UTy}
                  → d [ σ ⁺El pc ]Tm ≡Tm d'
                  → -----------------------------------
                    piU c d [ σ ]Tm ≡Tm piU c' d'

    module _ (Σs : Σ-Structure cwf) where
      open Σ-Structure Σs

      record Univ-Σ-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

        no-eta-equality

        field
          sigU : (c : Tm Γ UTy) (d : Tm (Γ ▹ El c) UTy)
               → ----------------------------------------
                 Tm Γ UTy

          El-sigU : (c : Tm Γ UTy) (d : Tm (Γ ▹ El c) UTy)
                  → ----------------------------------------
                    El (sigU c d) ≡ ΣTy (El c) (El d)

          sigU[]Tm : (c : Tm Γ UTy) (d : Tm (Γ ▹ El c) UTy) (σ : Δ ⟶ Γ)
                     {c' : Tm Δ UTy} (pc : c [ σ ]Tm ≡Tm c')
                     {d' : Tm (Δ ▹ El c') UTy}
                   → d [ σ ⁺El pc ]Tm ≡Tm d'
                   → -----------------------------------
                     sigU c d [ σ ]Tm ≡Tm sigU c' d'
