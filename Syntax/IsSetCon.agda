-- The contexts of the syntax form a set (encode-decode: a path between two
-- extended contexts is a path between the contexts and one between the types
-- over it, and types form a set)
open import ACwF.Models using (Theory)

module Syntax.IsSetCon (t : Theory) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Sigma

open import Syntax.Base t

private
  Code : Con → Con → Type
  Code ε       ε       = Unit
  Code ε       (_ ▹ _) = Empty.⊥
  Code (_ ▹ _) ε       = Empty.⊥
  Code (Γ ▹ A) (Δ ▹ B) = Σ[ e ∈ Γ ≡ Δ ] PathP (λ i → Ty (e i)) A B

  reflCode : (Γ : Con) → Code Γ Γ
  reflCode ε       = tt
  reflCode (Γ ▹ A) = refl , refl

  encode : (Γ Δ : Con) → Γ ≡ Δ → Code Γ Δ
  encode Γ Δ e = subst (Code Γ) e (reflCode Γ)

  decode : (Γ Δ : Con) → Code Γ Δ → Γ ≡ Δ
  decode ε       ε       _       = refl
  decode (Γ ▹ A) (Δ ▹ B) (e , h) = λ i → e i ▹ h i

  decodeRefl : (Γ : Con) → decode Γ Γ (reflCode Γ) ≡ refl
  decodeRefl ε       = refl
  decodeRefl (Γ ▹ A) = refl

  decodeEncode : (Γ Δ : Con) (e : Γ ≡ Δ) → decode Γ Δ (encode Γ Δ e) ≡ e
  decodeEncode Γ _ =
    J (λ Δ e → decode Γ Δ (encode Γ Δ e) ≡ e)
      (cong (decode Γ Γ) (transportRefl (reflCode Γ)) ∙ decodeRefl Γ)

  isPropCode : (Γ Δ : Con) → isProp (Code Γ Δ)
  isPropPath : (Γ Δ : Con) → isProp (Γ ≡ Δ)

  isPropCode ε       ε       = isPropUnit
  isPropCode ε       (_ ▹ _) = Empty.isProp⊥
  isPropCode (_ ▹ _) ε       = Empty.isProp⊥
  isPropCode (Γ ▹ A) (Δ ▹ B) = isPropΣ (isPropPath Γ Δ) λ _ → isOfHLevelPathP' 1 isSetTy _ _

  isPropPath Γ Δ = isPropRetract (encode Γ Δ) (decode Γ Δ) (decodeEncode Γ Δ) (isPropCode Γ Δ)

isSetCon : isSet Con
isSetCon = isPropPath
