{-# OPTIONS --lossy-unification #-}
-- Without the η-rule, a function is not provably the abstraction of its
-- application
--
-- For any type formers `fs`, closed type A and family B over it that has a
-- section: in the context of a function f of the Π-type without η of A and
-- B, there is no proof that f is equal to `lam⁻ (app⁻ f)`.  So the η-rule
-- does not follow from the β-rule, not even up to the identity type.
--
-- Function extensionality implies this equality (f and `lam⁻ (app⁻ f)` are
-- pointwise equal by β), so it is not provable either for Π-types without η.
--
-- The proof interprets the syntax in the model where functions are tagged
-- with a boolean (CwF.Instances.TaggedFunctions), in which it also holds
-- with equality types in place of identity types.
--
-- The variable f has type `Π⁻Ty w A B [ p ]Ty`, which is not a Π-type on the
-- nose.  So the result is stated for any term f of the Π-type of the
-- weakened A and B that is equal to the variable over a path of types.
open import CwF.Models using (TypeFormer ; TypeFormers)

module Independence.Eta (fs : TypeFormers) where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Bool using (false ; true≢false)
open import Cubical.Data.IterativeSets.Base using (El⁰ ; isSetV⁰)

open import CwF.Instances.TaggedFunctions

open import Syntax.Base fs
open import Syntax.Recursor fs

open TypeFormer

module _ (w : has Π-types-without-η) {A : Ty ε} {B : Ty (ε ▹ A)} (b : Tm (ε ▹ A) B) where

  private
    M = V-Tagged-Model {ℓ-zero} fs

    -- the context of a function, and the Π-type weakened to it
    Γf : Con
    Γf = ε ▹ Π⁻Ty w A B

    ΠAB : Ty Γf
    ΠAB = Π⁻Ty w (A [ p ]Ty) (B [ p ⁺ ]Ty)

  module _ (f : Tm Γf ΠAB) (e : Π⁻Ty w A B [ p ]Ty ≡ ΠAB)
           (h : PathP (λ i → Tm Γf (e i)) q f) where

    private
      -- the function given by b, tagged with false ...
      γ : El⁰ (⟦_⟧Con M Γf)
      γ = tt* , (λ y → ⟦_⟧Tm M b (tt* , y)) , lift false

      -- ... is what f is interpreted by
      ⟦f⟧ : γ .snd ≡ ⟦_⟧Tm M f γ
      ⟦f⟧ = subst (λ c → PathP (λ i → El⁰ (c i)) (γ .snd) (⟦_⟧Tm M f γ))
                  (isSetV⁰ _ _ (λ i → ⟦_⟧Ty M (e i) γ) refl)
                  (λ i → ⟦_⟧Tm M (h i) γ)

    ¬η : (wI : has Id-types) → Tm Γf (IdTy wI ΠAB f (lam⁻ (app⁻ f))) → ⊥
    ¬η wI c = true≢false (sym (cong (λ x → x .snd .lower) (⟦f⟧ ∙ ⟦_⟧Tm M c γ)))

    -- the same with equality types
    ¬η-Eq : (wE : has Eq-types) → Tm Γf (EqTy wE ΠAB f (lam⁻ (app⁻ f))) → ⊥
    ¬η-Eq wE c = true≢false (sym (cong (λ x → x .snd .lower) (⟦f⟧ ∙ ⟦_⟧Tm M c γ)))

  -- There is such a term f
  f-exists : Σ[ f ∈ Tm Γf ΠAB ] Σ[ e ∈ Π⁻Ty w A B [ p ]Ty ≡ ΠAB ]
             PathP (λ i → Tm Γf (e i)) q f
  f-exists = subst (Tm Γf) e q , e , subst-filler (Tm Γf) e q
    where e = Π⁻[]Ty w A B p
