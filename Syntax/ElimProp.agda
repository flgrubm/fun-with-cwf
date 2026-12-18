-- Induction on the syntax, for families of propositions
--
-- A Motive is four families, over contexts, substitutions, types and terms.
-- The last three must be propositions. The one for contexts need not be,
-- since Con has no path constructors.
--
-- Methods has one field per constructor that is not an equation. The
-- equations are respected automatically, because the families are propositions.
--
-- Elim defines the four eliminators by pattern matching: the method
-- for a point constructor, and isProp→PathP/isProp→SquareP for the
-- path and set-truncation constructors.
--
-- Motive and methods are records so that a proof by induction (see Initial)
-- can give each case as a separate named clause.
--
open import CwF.Models using (TypeFormer; TypeFormers)

module Syntax.ElimProp (fs : TypeFormers) where

open import Agda.Primitive using (_⊔_)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (isProp→SquareP)

open import Syntax.Base fs

open TypeFormer

private
  variable
    Γ Δ Θ : Con

-- | Motives

-- A family over contexts and families of propositions over substitutions,
-- types and terms, which depend on the elements chosen for the contexts.
-- Contexts have no equations, so their family need not be propositional.
record Motive (ℓC ℓS ℓT ℓt : Level) : Type (ℓ-suc (ℓC ⊔ ℓS ⊔ ℓT ⊔ ℓt)) where

  no-eta-equality

  field
    PC : Con → Type ℓC
    PS : PC Δ → PC Γ → Subst Δ Γ → Type ℓS
    PT : PC Γ → Ty Γ → Type ℓT
    Pt : {A : Ty Γ} → PC Γ → Tm Γ A → Type ℓt

    isPropPS : {Δᴾ : PC Δ} {Γᴾ : PC Γ} {σ : Subst Δ Γ} → isProp (PS Δᴾ Γᴾ σ)
    isPropPT : {Γᴾ : PC Γ} {A : Ty Γ} → isProp (PT Γᴾ A)
    isPropPt : {A : Ty Γ} {Γᴾ : PC Γ} {a : Tm Γ A} → isProp (Pt Γᴾ a)

-- | Methods

-- One for each constructor that is not an equation. The equations are
-- respected automatically, since the families are propositional.
--
-- The elements for the contexts are explicit arguments everywhere.
-- They could be inferred, but an inferred argument that mentions the
-- functions being defined makes Agda traverse everything defined so
-- far and that made Elim slow.
module _ {ℓC ℓS ℓT ℓt : Level} (P : Motive ℓC ℓS ℓT ℓt) where

  open Motive P

  record Methods : Type (ℓC ⊔ ℓS ⊔ ℓT ⊔ ℓt) where

    no-eta-equality

    field
      -- contexts
      εᴹ : PC ε
      ▹ᴹ : {A : Ty Γ} (Γᴾ : PC Γ) → PT Γᴾ A → PC (Γ ▹ A)

      -- substitutions
      idᴹ : (Γᴾ : PC Γ) → PS Γᴾ Γᴾ id
      ∘ᴹ  : (Θᴾ : PC Θ) (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ : Subst Δ Γ} {σ' : Subst Θ Δ}
          → PS Δᴾ Γᴾ σ → PS Θᴾ Δᴾ σ' → PS Θᴾ Γᴾ (σ ∘ σ')
      !ᴹ  : (Γᴾ : PC Γ) → PS Γᴾ εᴹ !
      pᴹ  : {A : Ty Γ} (Γᴾ : PC Γ) (Aᴾ : PT Γᴾ A) → PS (▹ᴹ Γᴾ Aᴾ) Γᴾ p

      -- types
      []Tyᴹ : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ : Subst Δ Γ} {A : Ty Γ}
            → PT Γᴾ A → PS Δᴾ Γᴾ σ → PT Δᴾ (A [ σ ]Ty)

      ⁺ᴹ  : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A)
            {σ : Subst Δ Γ} (σᴾ : PS Δᴾ Γᴾ σ)
          → PS (▹ᴹ Δᴾ ([]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ)) (▹ᴹ Γᴾ Aᴾ) (σ ⁺)

      -- terms
      []Tmᴹ : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ : Subst Δ Γ} {A : Ty Γ} {a : Tm Γ A}
            → Pt Γᴾ a → PS Δᴾ Γᴾ σ → Pt Δᴾ (a [ σ ]Tm)
      qᴹ    : {A : Ty Γ} (Γᴾ : PC Γ) (Aᴾ : PT Γᴾ A) → Pt (▹ᴹ Γᴾ Aᴾ) (q {A = A})

      ⟨⟩ᴹ : {A : Ty Γ} (Γᴾ : PC Γ) (Aᴾ : PT Γᴾ A) {a : Tm Γ A}
          → Pt Γᴾ a → PS Γᴾ (▹ᴹ Γᴾ Aᴾ) ⟨ a ⟩
      ⟪⟫ᴹ : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A)
            {σ : Subst Δ Γ} (σᴾ : PS Δᴾ Γᴾ σ) {a : Tm Δ (A [ σ ]Ty)}
          → Pt Δᴾ a → PS Δᴾ (▹ᴹ Γᴾ Aᴾ) ⟪ σ , a ⟫

      -- the unit type
      Unitᴹ : (Γᴾ : PC Γ) (w : has Unit-type) → PT Γᴾ (UnitTy w)
      unitᴹ : (Γᴾ : PC Γ) {w : has Unit-type} → Pt Γᴾ (unit {w = w})

      -- the empty type
      ⊥ᴹ      : (Γᴾ : PC Γ) (w : has ⊥-type) → PT Γᴾ (⊥Ty w)
      q⊥ᴹ     : (Δᴾ : PC Δ) {w : has ⊥-type} (σ : Subst Δ Γ) → Pt (▹ᴹ Δᴾ (⊥ᴹ Δᴾ w)) (q⊥ {w = w} σ)
      ⊥-elimᴹ : (Γᴾ : PC Γ) {w : has ⊥-type} {A : Ty (Γ ▹ ⊥Ty w)}
              → PT (▹ᴹ Γᴾ (⊥ᴹ Γᴾ w)) A → Pt (▹ᴹ Γᴾ (⊥ᴹ Γᴾ w)) (⊥-elim {w = w} A)

      -- the booleans
      Boolᴹ  : (Γᴾ : PC Γ) (w : has Bool-type) → PT Γᴾ (BoolTy w)
      trueᴹ  : (Γᴾ : PC Γ) {w : has Bool-type} → Pt Γᴾ (Btrue {w = w})
      falseᴹ : (Γᴾ : PC Γ) {w : has Bool-type} → Pt Γᴾ (Bfalse {w = w})
      qBoolᴹ : (Δᴾ : PC Δ) {w : has Bool-type} (σ : Subst Δ Γ)
             → Pt (▹ᴹ Δᴾ (Boolᴹ Δᴾ w)) (qBool {w = w} σ)
      Bool-elimᴹ : (Γᴾ : PC Γ) {w : has Bool-type} {A : Ty (Γ ▹ BoolTy w)}
                 → PT (▹ᴹ Γᴾ (Boolᴹ Γᴾ w)) A
                 → {t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)} → Pt Γᴾ t
                 → {f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty)} → Pt Γᴾ f
                 → Pt (▹ᴹ Γᴾ (Boolᴹ Γᴾ w)) (Bool-elim {w = w} A t f)

      -- the natural numbers
      Natᴹ  : (Γᴾ : PC Γ) (w : has Nat-type) → PT Γᴾ (NatTy w)
      zeroᴹ : (Γᴾ : PC Γ) {w : has Nat-type} → Pt Γᴾ (Nzero {w = w})
      qNatᴹ : (Δᴾ : PC Δ) {w : has Nat-type} (σ : Subst Δ Γ)
            → Pt (▹ᴹ Δᴾ (Natᴹ Δᴾ w)) (qNat {w = w} σ)
      sucᴹ  : (Γᴾ : PC Γ) {w : has Nat-type} → Pt (▹ᴹ Γᴾ (Natᴹ Γᴾ w)) Nsuc
      Nat-elimᴹ : (Γᴾ : PC Γ) {w : has Nat-type} {A : Ty (Γ ▹ NatTy w)}
                  (Aᴾ : PT (▹ᴹ Γᴾ (Natᴹ Γᴾ w)) A)
                → {Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty)} → Pt Γᴾ Az
                → {As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty)} → Pt (▹ᴹ (▹ᴹ Γᴾ (Natᴹ Γᴾ w)) Aᴾ) As
                → Pt (▹ᴹ Γᴾ (Natᴹ Γᴾ w)) (Nat-elim {w = w} A Az As)

      -- Π-types
      Πᴹ   : (Γᴾ : PC Γ) (w : has Π-types) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
           → PT (▹ᴹ Γᴾ Aᴾ) B → PT Γᴾ (ΠTy w A B)
      lamᴹ : (Γᴾ : PC Γ) {w : has Π-types} {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
             {f : Tm (Γ ▹ A) B}
           → Pt (▹ᴹ Γᴾ Aᴾ) f → Pt Γᴾ (lam {w = w} f)
      appᴹ : (Γᴾ : PC Γ) {w : has Π-types} {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
           → PT (▹ᴹ Γᴾ Aᴾ) B → {t : Tm Γ (ΠTy w A B)}
           → Pt Γᴾ t → Pt (▹ᴹ Γᴾ Aᴾ) (app {w = w} t)

      -- Π-types without η
      Π⁻ᴹ   : (Γᴾ : PC Γ) (w : has Π-types-without-η) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
            → PT (▹ᴹ Γᴾ Aᴾ) B → PT Γᴾ (Π⁻Ty w A B)
      lam⁻ᴹ : (Γᴾ : PC Γ) {w : has Π-types-without-η} {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
             {f : Tm (Γ ▹ A) B}
           → Pt (▹ᴹ Γᴾ Aᴾ) f → Pt Γᴾ (lam⁻ {w = w} f)
      app⁻ᴹ : (Γᴾ : PC Γ) {w : has Π-types-without-η} {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
           → PT (▹ᴹ Γᴾ Aᴾ) B → {t : Tm Γ (Π⁻Ty w A B)}
           → Pt Γᴾ t → Pt (▹ᴹ Γᴾ Aᴾ) (app⁻ {w = w} t)

      -- Σ-types
      Σᴹ    : (Γᴾ : PC Γ) (w : has Σ-types) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
            → PT (▹ᴹ Γᴾ Aᴾ) B → PT Γᴾ (ΣTy w A B)
      pairᴹ : (Γᴾ : PC Γ) {w : has Σ-types} {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
            → PT (▹ᴹ Γᴾ Aᴾ) B
            → {a : Tm Γ A} → Pt Γᴾ a → {b : Tm Γ (B [ ⟨ a ⟩ ]Ty)} → Pt Γᴾ b
            → Pt Γᴾ (pair {w = w} a b)
      π₁ᴹ   : (Γᴾ : PC Γ) {w : has Σ-types} {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
            → PT (▹ᴹ Γᴾ Aᴾ) B → {t : Tm Γ (ΣTy w A B)}
            → Pt Γᴾ t → Pt Γᴾ (π₁ {w = w} t)
      π₂ᴹ   : (Γᴾ : PC Γ) {w : has Σ-types} {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
            → PT (▹ᴹ Γᴾ Aᴾ) B → {t : Tm Γ (ΣTy w A B)}
            → Pt Γᴾ t → Pt Γᴾ (π₂ {w = w} t)

      -- equality types
      Eqᴹ     : (Γᴾ : PC Γ) (w : has Eq-types) {A : Ty Γ} → PT Γᴾ A
              → {a b : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ b → PT Γᴾ (EqTy w A a b)
      reflEqᴹ : (Γᴾ : PC Γ) {w : has Eq-types} {A : Ty Γ} → PT Γᴾ A
              → {a : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ (reflEq {w = w} a)

      -- identity types
      Idᴹ      : (Γᴾ : PC Γ) (w : has Id-types) {A : Ty Γ} → PT Γᴾ A
               → {a b : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ b → PT Γᴾ (IdTy w A a b)
      reflIdᴹ  : (Γᴾ : PC Γ) {w : has Id-types} {A : Ty Γ} → PT Γᴾ A
               → {a : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ (reflId {w = w} a)
      reflId'ᴹ : (Γᴾ : PC Γ) {w : has Id-types} {A : Ty Γ} → PT Γᴾ A
               → {a : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ (reflId' {w = w} a)

    -- the type of paths from a and the context of the motive
    IdFromᴹ : (Γᴾ : PC Γ) (w : has Id-types) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {a : Tm Γ A}
            → Pt Γᴾ a → PT (▹ᴹ Γᴾ Aᴾ) (IdFrom w a)
    IdFromᴹ Γᴾ w Aᴾ aᴾ =
      Idᴹ (▹ᴹ Γᴾ Aᴾ) w ([]Tyᴹ (▹ᴹ Γᴾ Aᴾ) Γᴾ Aᴾ (pᴹ Γᴾ Aᴾ))
          ([]Tmᴹ (▹ᴹ Γᴾ Aᴾ) Γᴾ aᴾ (pᴹ Γᴾ Aᴾ)) (qᴹ Γᴾ Aᴾ)

    IdCtxᴹ : (Γᴾ : PC Γ) (w : has Id-types) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {a : Tm Γ A}
           → Pt Γᴾ a → PC (IdCtx w A a)
    IdCtxᴹ Γᴾ w Aᴾ aᴾ = ▹ᴹ (▹ᴹ Γᴾ Aᴾ) (IdFromᴹ Γᴾ w Aᴾ aᴾ)

    field
      qIdᴹ     : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {w : has Id-types} {A : Ty Γ} (Aᴾ : PT Γᴾ A)
                 {a : Tm Γ A} (aᴾ : Pt Γᴾ a) {σ : Subst Δ Γ} (σᴾ : PS Δᴾ Γᴾ σ)
               → Pt (IdCtxᴹ Δᴾ w ([]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ) ([]Tmᴹ Δᴾ Γᴾ aᴾ σᴾ)) (qId {w = w} a σ)
      Id-elimᴹ : (Γᴾ : PC Γ) {w : has Id-types} {A : Ty Γ} (Aᴾ : PT Γᴾ A)
                 {a : Tm Γ A} (aᴾ : Pt Γᴾ a) {P : Ty (IdCtx w A a)}
               → PT (IdCtxᴹ Γᴾ w Aᴾ aᴾ) P
               → {d : Tm Γ (P [ reflSub a ]Ty)} → Pt Γᴾ d
               → Pt (IdCtxᴹ Γᴾ w Aᴾ aᴾ) (Id-elim a P d)

    -- | The derived substitutions

    -- weakening followed by instantiation
    ⁺⟨⟩ᴹ : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A)
           {σ : Subst Δ Γ} (σᴾ : PS Δᴾ Γᴾ σ) {a : Tm Δ (A [ σ ]Ty)}
         → Pt Δᴾ a → PS Δᴾ (▹ᴹ Γᴾ Aᴾ) (σ ⁺ ∘ ⟨ a ⟩)
    ⁺⟨⟩ᴹ Δᴾ Γᴾ Aᴾ σᴾ aᴾ =
      ∘ᴹ Δᴾ (▹ᴹ Δᴾ ([]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ)) (▹ᴹ Γᴾ Aᴾ)
         (⁺ᴹ Δᴾ Γᴾ Aᴾ σᴾ) (⟨⟩ᴹ Δᴾ ([]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ) aᴾ)

    -- the weakenings
    ⁺⊥ᴹ : {w : has ⊥-type} (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ : Subst Δ Γ}
        → PS Δᴾ Γᴾ σ → PS (▹ᴹ Δᴾ (⊥ᴹ Δᴾ w)) (▹ᴹ Γᴾ (⊥ᴹ Γᴾ w)) (σ ⁺⊥)
    ⁺⊥ᴹ {w = w} Δᴾ Γᴾ {σ} σᴾ =
      ⟪⟫ᴹ (▹ᴹ Δᴾ (⊥ᴹ Δᴾ w)) Γᴾ (⊥ᴹ Γᴾ w)
          (∘ᴹ (▹ᴹ Δᴾ (⊥ᴹ Δᴾ w)) Δᴾ Γᴾ σᴾ (pᴹ Δᴾ (⊥ᴹ Δᴾ w))) (q⊥ᴹ Δᴾ σ)

    ⁺Boolᴹ : {w : has Bool-type} (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ : Subst Δ Γ}
           → PS Δᴾ Γᴾ σ → PS (▹ᴹ Δᴾ (Boolᴹ Δᴾ w)) (▹ᴹ Γᴾ (Boolᴹ Γᴾ w)) (σ ⁺Bool)
    ⁺Boolᴹ {w = w} Δᴾ Γᴾ {σ} σᴾ =
      ⟪⟫ᴹ (▹ᴹ Δᴾ (Boolᴹ Δᴾ w)) Γᴾ (Boolᴹ Γᴾ w)
          (∘ᴹ (▹ᴹ Δᴾ (Boolᴹ Δᴾ w)) Δᴾ Γᴾ σᴾ (pᴹ Δᴾ (Boolᴹ Δᴾ w))) (qBoolᴹ Δᴾ σ)

    ⁺Natᴹ : {w : has Nat-type} (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ : Subst Δ Γ}
          → PS Δᴾ Γᴾ σ → PS (▹ᴹ Δᴾ (Natᴹ Δᴾ w)) (▹ᴹ Γᴾ (Natᴹ Γᴾ w)) (σ ⁺Nat)
    ⁺Natᴹ {w = w} Δᴾ Γᴾ {σ} σᴾ =
      ⟪⟫ᴹ (▹ᴹ Δᴾ (Natᴹ Δᴾ w)) Γᴾ (Natᴹ Γᴾ w)
          (∘ᴹ (▹ᴹ Δᴾ (Natᴹ Δᴾ w)) Δᴾ Γᴾ σᴾ (pᴹ Δᴾ (Natᴹ Δᴾ w))) (qNatᴹ Δᴾ σ)

    -- the successor
    suc⁺ᴹ : {w : has Nat-type} (Γᴾ : PC Γ) → PS (▹ᴹ Γᴾ (Natᴹ Γᴾ w)) (▹ᴹ Γᴾ (Natᴹ Γᴾ w)) suc⁺
    suc⁺ᴹ {w = w} Γᴾ = ⟪⟫ᴹ (▹ᴹ Γᴾ (Natᴹ Γᴾ w)) Γᴾ (Natᴹ Γᴾ w) (pᴹ Γᴾ (Natᴹ Γᴾ w)) (sucᴹ Γᴾ)

    -- for identity types
    reflSubᴹ : (Γᴾ : PC Γ) {w : has Id-types} {A : Ty Γ} (Aᴾ : PT Γᴾ A) {a : Tm Γ A}
               (aᴾ : Pt Γᴾ a) → PS Γᴾ (IdCtxᴹ Γᴾ w Aᴾ aᴾ) (reflSub a)
    reflSubᴹ Γᴾ {w} Aᴾ aᴾ =
      ⟪⟫ᴹ Γᴾ (▹ᴹ Γᴾ Aᴾ) (IdFromᴹ Γᴾ w Aᴾ aᴾ) (⟨⟩ᴹ Γᴾ Aᴾ aᴾ) (reflId'ᴹ Γᴾ Aᴾ aᴾ)

    ⁺Idᴹ : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {w : has Id-types} {A : Ty Γ} (Aᴾ : PT Γᴾ A)
           {a : Tm Γ A} (aᴾ : Pt Γᴾ a) {σ : Subst Δ Γ} (σᴾ : PS Δᴾ Γᴾ σ)
         → PS (IdCtxᴹ Δᴾ w ([]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ) ([]Tmᴹ Δᴾ Γᴾ aᴾ σᴾ)) (IdCtxᴹ Γᴾ w Aᴾ aᴾ)
              (_⁺Id {a = a} σ)
    ⁺Idᴹ Δᴾ Γᴾ {w} Aᴾ aᴾ σᴾ =
      ⟪⟫ᴹ (IdCtxᴹ Δᴾ w Aσ aσ) (▹ᴹ Γᴾ Aᴾ) (IdFromᴹ Γᴾ w Aᴾ aᴾ)
          (∘ᴹ (IdCtxᴹ Δᴾ w Aσ aσ) (▹ᴹ Δᴾ Aσ) (▹ᴹ Γᴾ Aᴾ)
              (⁺ᴹ Δᴾ Γᴾ Aᴾ σᴾ) (pᴹ (▹ᴹ Δᴾ Aσ) (IdFromᴹ Δᴾ w Aσ aσ)))
          (qIdᴹ Δᴾ Γᴾ Aᴾ aᴾ σᴾ)
      where
        Aσ = []Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ
        aσ = []Tmᴹ Δᴾ Γᴾ aᴾ σᴾ

-- | The induction

module Elim {ℓC ℓS ℓT ℓt : Level} (P : Motive ℓC ℓS ℓT ℓt) (m : Methods P) where

  open Motive P
  open Methods m

  -- Paths in the families, over paths in the syntax
  private
    pathS : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ τ : Subst Δ Γ} (e : σ ≡ τ)
            (x : PS Δᴾ Γᴾ σ) (y : PS Δᴾ Γᴾ τ) → PathP (λ i → PS Δᴾ Γᴾ (e i)) x y
    pathS Δᴾ Γᴾ e x y = isProp→PathP (λ i → isPropPS) x y

    -- ... and over a path of contexts for the domain
    pathSᴰ : {Δ : I → Con} (Δᴾ : (i : I) → PC (Δ i)) (Γᴾ : PC Γ)
             {σ : Subst (Δ i0) Γ} {τ : Subst (Δ i1) Γ} (e : PathP (λ i → Subst (Δ i) Γ) σ τ)
             (x : PS (Δᴾ i0) Γᴾ σ) (y : PS (Δᴾ i1) Γᴾ τ) → PathP (λ i → PS (Δᴾ i) Γᴾ (e i)) x y
    pathSᴰ Δᴾ Γᴾ e x y = isProp→PathP (λ i → isPropPS) x y

    pathT : (Γᴾ : PC Γ) {A B : Ty Γ} (e : A ≡ B)
            (x : PT Γᴾ A) (y : PT Γᴾ B) → PathP (λ i → PT Γᴾ (e i)) x y
    pathT Γᴾ e x y = isProp→PathP (λ i → isPropPT) x y

    patht : (Γᴾ : PC Γ) {T : I → Ty Γ} {a : Tm Γ (T i0)} {b : Tm Γ (T i1)}
            (e : PathP (λ i → Tm Γ (T i)) a b)
            (x : Pt Γᴾ a) (y : Pt Γᴾ b) → PathP (λ i → Pt Γᴾ (e i)) x y
    patht Γᴾ e x y = isProp→PathP (λ i → isPropPt) x y

  -- the two equations of types that contexts depend on
  private
    [id]TyP : (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A)
            → PathP (λ i → PT Γᴾ ([id]Ty A i)) ([]Tyᴹ Γᴾ Γᴾ Aᴾ (idᴹ Γᴾ)) Aᴾ
    [id]TyP Γᴾ {A} Aᴾ = pathT Γᴾ ([id]Ty A) _ _

    [][]TyP : (Θᴾ : PC Θ) (Δᴾ : PC Δ) (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A)
              {σ' : Subst Θ Δ} (σ'ᴾ : PS Θᴾ Δᴾ σ') {σ : Subst Δ Γ} (σᴾ : PS Δᴾ Γᴾ σ)
            → PathP (λ i → PT Θᴾ ([][]Ty A σ' σ i))
                    ([]Tyᴹ Θᴾ Γᴾ Aᴾ (∘ᴹ Θᴾ Δᴾ Γᴾ σᴾ σ'ᴾ)) ([]Tyᴹ Θᴾ Δᴾ ([]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ) σ'ᴾ)
    [][]TyP Θᴾ Δᴾ Γᴾ {A} Aᴾ {σ'} σ'ᴾ {σ} σᴾ = pathT Θᴾ ([][]Ty A σ' σ) _ _

  elimCon : (Γ : Con) → PC Γ
  elimSubst : (σ : Subst Δ Γ) → PS (elimCon Δ) (elimCon Γ) σ
  elimTy : (A : Ty Γ) → PT (elimCon Γ) A
  elimTm : {A : Ty Γ} (a : Tm Γ A) → Pt (elimCon Γ) a

  -- Agda checks these four one at a time, so the cases whose statements only
  -- make sense once a later one computes are given by helpers that are
  -- defined at the end. The four are only ever called on arguments of the
  -- case at hand, which is what the termination checker needs to see.
  private
    ⁺H : (A : Ty Γ) (σ : Subst Δ Γ) → PS (elimCon (Δ ▹ A [ σ ]Ty)) (elimCon (Γ ▹ A)) (_⁺ {A = A} σ)
    ⟪⟫H : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty))
        → PS (elimCon Δ) (elimCon (Γ ▹ A)) ⟪ σ , a ⟫
    ⟪⟫≡⁺∘⟨⟩H : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty))
             → PathP (λ i → PS (elimCon Δ) (elimCon (Γ ▹ A)) (⟪⟫≡⁺∘⟨⟩ σ a i))
                     (elimSubst ⟪ σ , a ⟫) (elimSubst (σ ⁺ ∘ ⟨ a ⟩))
    ⟨⟩∘H : {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
         → PathP (λ i → PS (elimCon Δ) (elimCon (Γ ▹ A)) (⟨⟩∘ a σ i))
                 (elimSubst (⟨ a ⟩ ∘ σ)) (elimSubst (σ ⁺ ∘ ⟨ a [ σ ]Tm ⟩))
    p⁺∘⟨q⟩≡idH : {A : Ty Γ}
               → PathP (λ i → PS (elimCon (Γ ▹ A)) (elimCon (Γ ▹ A)) (p⁺∘⟨q⟩≡id {A = A} i))
                       (elimSubst (p ⁺ ∘ ⟨ q ⟩)) (elimSubst id)
    ∘⁺H : {A : Ty Γ} (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
        → PathP (λ i → PS (elimCon (Θ ▹ [][]Ty A σ' σ i)) (elimCon (Γ ▹ A)) (∘⁺ {A = A} σ' σ i))
                (elimSubst ((σ ∘ σ') ⁺)) (elimSubst (σ ⁺ ∘ σ' ⁺))
    id⁺H : {A : Ty Γ}
         → PathP (λ i → PS (elimCon (Γ ▹ [id]Ty A i)) (elimCon (Γ ▹ A)) (id⁺ {A = A} i))
                 (elimSubst (id ⁺)) (elimSubst id)
    p∘⁺H : {A : Ty Γ} (σ : Subst Δ Γ)
         → PathP (λ i → PS (elimCon (Δ ▹ A [ σ ]Ty)) (elimCon Γ) (p∘⁺ {A = A} σ i))
                 (elimSubst (p ∘ σ ⁺)) (elimSubst (σ ∘ p))
    q[⁺]TmH : {A : Ty Γ} (σ : Subst Δ Γ) (e : A [ p ]Ty [ σ ⁺ ]Ty ≡ A [ σ ]Ty [ p ]Ty)
            → PathP (λ i → Pt (elimCon (Δ ▹ A [ σ ]Ty)) (q[⁺]Tm σ e i))
                    (elimTm (q [ σ ⁺ ]Tm)) (elimTm q)
    Id[]TyH : (w : has Id-types) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
            → PathP (λ i → PT (elimCon Δ) (Id[]Ty w A a b σ i))
                    (elimTy (IdTy w A a b [ σ ]Ty))
                    (elimTy (IdTy w (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)))
    qId≡qH : (w : has Id-types) {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
             (e : IdFrom w a [ σ ⁺ ∘ p ]Ty ≡ IdFrom w (a [ σ ]Tm) [ p ]Ty)
           → PathP (λ i → Pt (elimCon (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm))) (qId≡q a σ e i))
                   (elimTm (qId a σ)) (elimTm q)
    Id-elimβH : (w : has Id-types) {A : Ty Γ} (a : Tm Γ A)
                   (P : Ty (IdCtx w A a))
                   (d : Tm Γ (P [ reflSub a ]Ty))
              → PathP (λ i → Pt (elimCon Γ) (Id-elimβ a P d i))
                      (elimTm (Id-elim a P d [ reflSub a ]Tm)) (elimTm d)
    Id-elim[]TmH : (w : has Id-types) {A : Ty Γ} (a : Tm Γ A)
                   (P : Ty (IdCtx w A a))
                   (d : Tm Γ (P [ reflSub a ]Ty))
                   (σ : Subst Δ Γ)
                   {d' : Tm Δ (P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm) ]Ty)}
                   (ed : P [ reflSub a ]Ty [ σ ]Ty ≡ P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm) ]Ty)
                   (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
                 → PathP (λ i → Pt (elimCon (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm)))
                                   (Id-elim[]Tm a P d σ ed pd i))
                         (elimTm (Id-elim a P d [ σ ⁺Id ]Tm))
                         (elimTm (Id-elim (a [ σ ]Tm) (P [ σ ⁺Id ]Ty) d'))
    Eq[]TyH : (w : has Eq-types) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
            → PathP (λ i → PT (elimCon Δ) (Eq[]Ty w A a b σ i))
                    (elimTy (EqTy w A a b [ σ ]Ty))
                    (elimTy (EqTy w (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)))
    Π[]TyH : (w : has Π-types) (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
           → PathP (λ i → PT (elimCon Δ) (Π[]Ty w A B σ i))
                   (elimTy (ΠTy w A B [ σ ]Ty)) (elimTy (ΠTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty)))
    Π⁻[]TyH : (w : has Π-types-without-η) (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
           → PathP (λ i → PT (elimCon Δ) (Π⁻[]Ty w A B σ i))
                   (elimTy (Π⁻Ty w A B [ σ ]Ty)) (elimTy (Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty)))
    ⊥-elim[]TmH : (w : has ⊥-type) (A : Ty (Γ ▹ ⊥Ty w)) (σ : Subst Δ Γ)
                → PathP (λ i → Pt (elimCon (Δ ▹ ⊥Ty w)) (⊥-elim[]Tm {w = w} A σ i))
                        (elimTm (⊥-elim {w = w} A [ σ ⁺⊥ ]Tm))
                        (elimTm (⊥-elim {w = w} (A [ σ ⁺⊥ ]Ty)))
    Bool-elim[]TmH : (w : has Bool-type) (A : Ty (Γ ▹ BoolTy w))
                     (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty)) (σ : Subst Δ Γ)
                     {t' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)}
                     {f' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)}
                     (et : A [ ⟨ Btrue ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)
                     (pt : PathP (λ i → Tm Δ (et i)) (t [ σ ]Tm) t')
                     (ef : A [ ⟨ Bfalse ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)
                     (pf : PathP (λ i → Tm Δ (ef i)) (f [ σ ]Tm) f')
                   → PathP (λ i → Pt (elimCon (Δ ▹ BoolTy w))
                                     (Bool-elim[]Tm {w = w} A t f σ et pt ef pf i))
                           (elimTm (Bool-elim {w = w} A t f [ σ ⁺Bool ]Tm))
                           (elimTm (Bool-elim {w = w} (A [ σ ⁺Bool ]Ty) t' f'))
    Nsuc[]TmH : (w : has Nat-type) (σ : Subst Δ Γ)
                (e : NatTy w [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy w [ p ]Ty)
              → PathP (λ i → Pt (elimCon (Δ ▹ NatTy w)) (Nsuc[]Tm {w = w} σ e i))
                      (elimTm (Nsuc {w = w} [ σ ⁺Nat ]Tm)) (elimTm Nsuc)
    Nat-elimβ-sH : (w : has Nat-type) (A : Ty (Γ ▹ NatTy w))
                   (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                   (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
                   (n : Tm Γ (NatTy w))
                   (e : A [ sucσ ]Ty [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Ty
                      ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty)
                 → PathP (λ i → Pt (elimCon Γ) (Nat-elimβ-s {w = w} A Az As n e i))
                         (elimTm (As [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Tm))
                         (elimTm (Nat-elim {w = w} A Az As [ suc⁺ ∘ ⟨ n ⟩ ]Tm))
    Nat-elim[]TmH : (w : has Nat-type) (A : Ty (Γ ▹ NatTy w))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
                    (σ : Subst Δ Γ)
                    {Az' : Tm Δ (A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)}
                    (ez : A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)
                    (pz : PathP (λ i → Tm Δ (ez i)) (Az [ σ ]Tm) Az')
                    {As' : Tm (Δ ▹ NatTy w ▹ A [ σ ⁺Nat ]Ty) (A [ σ ⁺Nat ]Ty [ sucσ ]Ty)}
                    (es : A [ sucσ ]Ty [ (σ ⁺Nat) ⁺ ]Ty ≡ A [ σ ⁺Nat ]Ty [ sucσ ]Ty)
                    (ps : PathP (λ i → Tm (Δ ▹ NatTy w ▹ A [ σ ⁺Nat ]Ty) (es i))
                                (As [ (σ ⁺Nat) ⁺ ]Tm) As')
                  → PathP (λ i → Pt (elimCon (Δ ▹ NatTy w))
                                    (Nat-elim[]Tm {w = w} A Az As σ ez pz es ps i))
                          (elimTm (Nat-elim {w = w} A Az As [ σ ⁺Nat ]Tm))
                          (elimTm (Nat-elim {w = w} (A [ σ ⁺Nat ]Ty) Az' As'))
    Σ[]TyH : (w : has Σ-types) (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
           → PathP (λ i → PT (elimCon Δ) (Σ[]Ty w A B σ i))
                   (elimTy (ΣTy w A B [ σ ]Ty)) (elimTy (ΣTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty)))
    pair[]TmH : (w : has Σ-types) {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A)
                (b : Tm Γ (B [ ⟨ a ⟩ ]Ty)) (σ : Subst Δ Γ)
                {b' : Tm Δ (B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)}
                (eb : B [ ⟨ a ⟩ ]Ty [ σ ]Ty ≡ B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)
                (pb : PathP (λ i → Tm Δ (eb i)) (b [ σ ]Tm) b')
                (e : ΣTy w A B [ σ ]Ty ≡ ΣTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
              → PathP (λ i → Pt (elimCon Δ) (pair[]Tm {w = w} a b σ eb pb e i))
                      (elimTm (pair {w = w} a b [ σ ]Tm)) (elimTm (pair {w = w} (a [ σ ]Tm) b'))
    lam[]TmH : (w : has Π-types) {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (σ : Subst Δ Γ)
               (e : ΠTy w A B [ σ ]Ty ≡ ΠTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
             → PathP (λ i → Pt (elimCon Δ) (lam[]Tm {w = w} f σ e i))
                     (elimTm (lam {w = w} f [ σ ]Tm)) (elimTm (lam {w = w} (f [ σ ⁺ ]Tm)))
    lam⁻[]TmH : (w : has Π-types-without-η) {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B)
               (σ : Subst Δ Γ)
               (e : Π⁻Ty w A B [ σ ]Ty ≡ Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
             → PathP (λ i → Pt (elimCon Δ) (lam⁻[]Tm {w = w} f σ e i))
                     (elimTm (lam⁻ {w = w} f [ σ ]Tm)) (elimTm (lam⁻ {w = w} (f [ σ ⁺ ]Tm)))
    app⁻[]TmH : (w : has Π-types-without-η) {A : Ty Γ} {B : Ty (Γ ▹ A)}
                (F : Tm Γ (Π⁻Ty w A B)) (σ : Subst Δ Γ)
                {F' : Tm Δ (Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))}
                (e : Π⁻Ty w A B [ σ ]Ty ≡ Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
                (pF : PathP (λ i → Tm Δ (e i)) (F [ σ ]Tm) F')
              → PathP (λ i → Pt (elimCon (Δ ▹ A [ σ ]Ty)) (app⁻[]Tm {w = w} F σ e pF i))
                      (elimTm (app⁻ F [ σ ⁺ ]Tm)) (elimTm (app⁻ F'))

  elimCon ε       = εᴹ
  elimCon (Γ ▹ A) = ▹ᴹ (elimCon Γ) (elimTy A)

  elimSubst (id {Γ = Γ}) = idᴹ (elimCon Γ)
  elimSubst (_∘_ {Δ = Δ} {Γ = Γ} {Θ = Θ} σ σ') = ∘ᴹ (elimCon Θ) (elimCon Δ) (elimCon Γ) (elimSubst σ) (elimSubst σ')
  elimSubst (! {Γ = Γ}) = !ᴹ (elimCon Γ)
  elimSubst (p {Γ = Γ} {A = A}) = pᴹ (elimCon Γ) (elimTy A)
  elimSubst (_⁺ {A = A} σ) = ⁺H A σ
  elimSubst (⟨_⟩ {Γ = Γ} {A = A} a) = ⟨⟩ᴹ (elimCon Γ) (elimTy A) (elimTm a)
  elimSubst (idl {Δ = Δ} {Γ = Γ} σ i) =
    pathS (elimCon Δ) (elimCon Γ) (idl σ)
          (∘ᴹ (elimCon Δ) (elimCon Γ) (elimCon Γ) (idᴹ (elimCon Γ)) (elimSubst σ)) (elimSubst σ) i
  elimSubst (idr {Δ = Δ} {Γ = Γ} σ i) =
    pathS (elimCon Δ) (elimCon Γ) (idr σ)
          (∘ᴹ (elimCon Δ) (elimCon Δ) (elimCon Γ) (elimSubst σ) (idᴹ (elimCon Δ))) (elimSubst σ) i
  elimSubst (assoc {Δ = Δ} {Γ = Γ} {Θ = Θ} {Ξ = Ξ} σ σ' σ'' i) =
    pathS (elimCon Ξ) (elimCon Γ) (assoc σ σ' σ'')
          (∘ᴹ (elimCon Ξ) (elimCon Θ) (elimCon Γ)
              (∘ᴹ (elimCon Θ) (elimCon Δ) (elimCon Γ) (elimSubst σ) (elimSubst σ')) (elimSubst σ''))
          (∘ᴹ (elimCon Ξ) (elimCon Δ) (elimCon Γ)
              (elimSubst σ) (∘ᴹ (elimCon Ξ) (elimCon Θ) (elimCon Δ) (elimSubst σ') (elimSubst σ''))) i
  elimSubst (isSetSubst {Δ = Δ} {Γ = Γ} σ τ e e' i j) =
    isProp→SquareP {B = λ i j → PS (elimCon Δ) (elimCon Γ) (isSetSubst σ τ e e' i j)}
                   (λ i j → isPropPS)
                   (λ i → elimSubst σ) (λ i → elimSubst τ) (λ j → elimSubst (e j)) (λ j → elimSubst (e' j)) i j
  elimSubst (!η {Γ = Γ} σ i) = pathS (elimCon Γ) εᴹ (!η σ) (elimSubst σ) (!ᴹ (elimCon Γ)) i
  elimSubst ⟪ σ , a ⟫         = ⟪⟫H σ a
  elimSubst (⟪⟫≡⁺∘⟨⟩ σ a i)   = ⟪⟫≡⁺∘⟨⟩H σ a i
  elimSubst (⟨⟩∘ a σ i)       = ⟨⟩∘H a σ i
  elimSubst (p⁺∘⟨q⟩≡id i)     = p⁺∘⟨q⟩≡idH i
  elimSubst (∘⁺ σ' σ i)       = ∘⁺H σ' σ i
  elimSubst (id⁺ i)           = id⁺H i
  elimSubst (p∘⁺ σ i)         = p∘⁺H σ i
  elimSubst (p∘⟨⟩≡id {Γ = Γ} {A = A} a i) =
    pathS (elimCon Γ) (elimCon Γ) (p∘⟨⟩≡id a)
          (∘ᴹ (elimCon Γ) (▹ᴹ (elimCon Γ) (elimTy A)) (elimCon Γ)
              (pᴹ (elimCon Γ) (elimTy A)) (⟨⟩ᴹ (elimCon Γ) (elimTy A) (elimTm a)))
          (idᴹ (elimCon Γ)) i

  elimTy (_[_]Ty {Γ = Γ} {Δ = Δ} A σ) = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)
  elimTy ([id]Ty {Γ = Γ} A i) = [id]TyP (elimCon Γ) (elimTy A) i
  elimTy ([][]Ty {Γ = Γ} {Θ = Θ} {Δ = Δ} A σ' σ i) =
    [][]TyP (elimCon Θ) (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ') (elimSubst σ) i
  elimTy (isSetTy {Γ = Γ} A B e e' i j) =
    isProp→SquareP {B = λ i j → PT (elimCon Γ) (isSetTy A B e e' i j)}
                   (λ i j → isPropPT)
                   (λ i → elimTy A) (λ i → elimTy B) (λ j → elimTy (e j)) (λ j → elimTy (e' j)) i j
  elimTy (UnitTy {Γ = Γ} w) = Unitᴹ (elimCon Γ) w
  elimTy (Unit[]Ty {Δ = Δ} {Γ = Γ} w σ i) =
    pathT (elimCon Δ) (Unit[]Ty w σ)
          ([]Tyᴹ (elimCon Δ) (elimCon Γ) (Unitᴹ (elimCon Γ) w) (elimSubst σ))
          (Unitᴹ (elimCon Δ) w) i
  elimTy (⊥Ty {Γ = Γ} w) = ⊥ᴹ (elimCon Γ) w
  elimTy (⊥[]Ty {Δ = Δ} {Γ = Γ} w σ i) =
    pathT (elimCon Δ) (⊥[]Ty w σ)
          ([]Tyᴹ (elimCon Δ) (elimCon Γ) (⊥ᴹ (elimCon Γ) w) (elimSubst σ)) (⊥ᴹ (elimCon Δ) w) i
  elimTy (BoolTy {Γ = Γ} w) = Boolᴹ (elimCon Γ) w
  elimTy (Bool[]Ty {Δ = Δ} {Γ = Γ} w σ i) =
    pathT (elimCon Δ) (Bool[]Ty w σ)
          ([]Tyᴹ (elimCon Δ) (elimCon Γ) (Boolᴹ (elimCon Γ) w) (elimSubst σ))
          (Boolᴹ (elimCon Δ) w) i
  elimTy (NatTy {Γ = Γ} w) = Natᴹ (elimCon Γ) w
  elimTy (Nat[]Ty {Δ = Δ} {Γ = Γ} w σ i) =
    pathT (elimCon Δ) (Nat[]Ty w σ)
          ([]Tyᴹ (elimCon Δ) (elimCon Γ) (Natᴹ (elimCon Γ) w) (elimSubst σ)) (Natᴹ (elimCon Δ) w) i
  elimTy (ΠTy {Γ = Γ} w A B) = Πᴹ (elimCon Γ) w (elimTy A) (elimTy B)
  elimTy (Π[]Ty w A B σ i) = Π[]TyH w A B σ i
  elimTy (Π⁻Ty {Γ = Γ} w A B) = Π⁻ᴹ (elimCon Γ) w (elimTy A) (elimTy B)
  elimTy (Π⁻[]Ty w A B σ i) = Π⁻[]TyH w A B σ i
  elimTy (ΣTy {Γ = Γ} w A B) = Σᴹ (elimCon Γ) w (elimTy A) (elimTy B)
  elimTy (Σ[]Ty w A B σ i) = Σ[]TyH w A B σ i
  elimTy (IdTy {Γ = Γ} w A a b) = Idᴹ (elimCon Γ) w (elimTy A) (elimTm a) (elimTm b)
  elimTy (Id[]Ty w A a b σ i) = Id[]TyH w A a b σ i
  elimTy (EqTy {Γ = Γ} w A a b) = Eqᴹ (elimCon Γ) w (elimTy A) (elimTm a) (elimTm b)
  elimTy (Eq[]Ty w A a b σ i) = Eq[]TyH w A a b σ i

  elimTm (_[_]Tm {Γ = Γ} {Δ = Δ} a σ) = []Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ)
  elimTm (q {Γ = Γ} {A = A}) = qᴹ (elimCon Γ) (elimTy A)
  elimTm ([id]Tm {Γ = Γ} a i) =
    patht (elimCon Γ) ([id]Tm a)
          ([]Tmᴹ (elimCon Γ) (elimCon Γ) (elimTm a) (idᴹ (elimCon Γ))) (elimTm a) i
  elimTm ([][]Tm {Γ = Γ} {Θ = Θ} {Δ = Δ} a σ' σ i) =
    patht (elimCon Θ) ([][]Tm a σ' σ)
          ([]Tmᴹ (elimCon Θ) (elimCon Γ) (elimTm a)
                 (∘ᴹ (elimCon Θ) (elimCon Δ) (elimCon Γ) (elimSubst σ) (elimSubst σ')))
          ([]Tmᴹ (elimCon Θ) (elimCon Δ) ([]Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ)) (elimSubst σ')) i
  elimTm (isSetTm {Γ = Γ} a b e e' i j) =
    isProp→SquareP {B = λ i j → Pt (elimCon Γ) (isSetTm a b e e' i j)}
                   (λ i j → isPropPt)
                   (λ i → elimTm a) (λ i → elimTm b) (λ j → elimTm (e j)) (λ j → elimTm (e' j)) i j
  elimTm (q[⁺]Tm σ e i) = q[⁺]TmH σ e i
  elimTm (q[⟨⟩]Tm {Γ = Γ} {A = A} a e i) =
    patht (elimCon Γ) (q[⟨⟩]Tm a e)
          ([]Tmᴹ (elimCon Γ) (▹ᴹ (elimCon Γ) (elimTy A))
                 (qᴹ (elimCon Γ) (elimTy A)) (⟨⟩ᴹ (elimCon Γ) (elimTy A) (elimTm a)))
          (elimTm a) i
  -- the unit type
  elimTm (unit {Γ = Γ}) = unitᴹ (elimCon Γ)
  elimTm (Unitη {Γ = Γ} {w = w} u i) =
    patht (elimCon Γ) (Unitη {w = w} u) (elimTm u) (unitᴹ (elimCon Γ)) i
  elimTm (unit[]Tm {Δ = Δ} {Γ = Γ} {w = w} σ e i) =
    patht (elimCon Δ) (unit[]Tm {w = w} σ e)
          ([]Tmᴹ (elimCon Δ) (elimCon Γ) (unitᴹ (elimCon Γ)) (elimSubst σ)) (unitᴹ (elimCon Δ)) i
  -- the empty type
  elimTm (q⊥ {Δ = Δ} {Γ = Γ} σ) = q⊥ᴹ (elimCon Δ) σ
  elimTm (q⊥≡q {Δ = Δ} {Γ = Γ} {w = w} σ e i) =
    patht (▹ᴹ (elimCon Δ) (⊥ᴹ (elimCon Δ) w)) (q⊥≡q {w = w} σ e)
          (q⊥ᴹ (elimCon Δ) σ) (qᴹ (elimCon Δ) (⊥ᴹ (elimCon Δ) w)) i
  elimTm (⊥-elim {Γ = Γ} A) = ⊥-elimᴹ (elimCon Γ) (elimTy A)
  elimTm (⊥-elim[]Tm {w = w} A σ i) = ⊥-elim[]TmH w A σ i
  -- the booleans
  elimTm (Btrue {Γ = Γ})  = trueᴹ (elimCon Γ)
  elimTm (Bfalse {Γ = Γ}) = falseᴹ (elimCon Γ)
  elimTm (Btrue[]Tm {Δ = Δ} {Γ = Γ} {w = w} σ e i) =
    patht (elimCon Δ) (Btrue[]Tm {w = w} σ e)
          ([]Tmᴹ (elimCon Δ) (elimCon Γ) (trueᴹ (elimCon Γ)) (elimSubst σ)) (trueᴹ (elimCon Δ)) i
  elimTm (Bfalse[]Tm {Δ = Δ} {Γ = Γ} {w = w} σ e i) =
    patht (elimCon Δ) (Bfalse[]Tm {w = w} σ e)
          ([]Tmᴹ (elimCon Δ) (elimCon Γ) (falseᴹ (elimCon Γ)) (elimSubst σ)) (falseᴹ (elimCon Δ)) i
  elimTm (qBool {Δ = Δ} {Γ = Γ} σ) = qBoolᴹ (elimCon Δ) σ
  elimTm (qBool≡q {Δ = Δ} {Γ = Γ} {w = w} σ e i) =
    patht (▹ᴹ (elimCon Δ) (Boolᴹ (elimCon Δ) w)) (qBool≡q {w = w} σ e)
          (qBoolᴹ (elimCon Δ) σ) (qᴹ (elimCon Δ) (Boolᴹ (elimCon Δ) w)) i
  elimTm (Bool-elim {Γ = Γ} A u v) = Bool-elimᴹ (elimCon Γ) (elimTy A) (elimTm u) (elimTm v)
  elimTm (Bool-elimβ-t {Γ = Γ} {w = w} A u v i) =
    patht (elimCon Γ) (Bool-elimβ-t {w = w} A u v)
          ([]Tmᴹ (elimCon Γ) (▹ᴹ (elimCon Γ) (Boolᴹ (elimCon Γ) w))
                 (Bool-elimᴹ (elimCon Γ) (elimTy A) (elimTm u) (elimTm v))
                 (⟨⟩ᴹ (elimCon Γ) (Boolᴹ (elimCon Γ) w) (trueᴹ (elimCon Γ))))
          (elimTm u) i
  elimTm (Bool-elimβ-f {Γ = Γ} {w = w} A u v i) =
    patht (elimCon Γ) (Bool-elimβ-f {w = w} A u v)
          ([]Tmᴹ (elimCon Γ) (▹ᴹ (elimCon Γ) (Boolᴹ (elimCon Γ) w))
                 (Bool-elimᴹ (elimCon Γ) (elimTy A) (elimTm u) (elimTm v))
                 (⟨⟩ᴹ (elimCon Γ) (Boolᴹ (elimCon Γ) w) (falseᴹ (elimCon Γ))))
          (elimTm v) i
  elimTm (Bool-elim[]Tm {w = w} A u v σ et pt ef pf i) = Bool-elim[]TmH w A u v σ et pt ef pf i
  -- the natural numbers
  elimTm (Nzero {Γ = Γ}) = zeroᴹ (elimCon Γ)
  elimTm (Nzero[]Tm {Δ = Δ} {Γ = Γ} {w = w} σ e i) =
    patht (elimCon Δ) (Nzero[]Tm {w = w} σ e)
          ([]Tmᴹ (elimCon Δ) (elimCon Γ) (zeroᴹ (elimCon Γ)) (elimSubst σ)) (zeroᴹ (elimCon Δ)) i
  elimTm (qNat {Δ = Δ} {Γ = Γ} σ) = qNatᴹ (elimCon Δ) σ
  elimTm (qNat≡q {Δ = Δ} {Γ = Γ} {w = w} σ e i) =
    patht (▹ᴹ (elimCon Δ) (Natᴹ (elimCon Δ) w)) (qNat≡q {w = w} σ e)
          (qNatᴹ (elimCon Δ) σ) (qᴹ (elimCon Δ) (Natᴹ (elimCon Δ) w)) i
  elimTm (Nsuc {Γ = Γ}) = sucᴹ (elimCon Γ)
  elimTm (Nsuc[]Tm {w = w} σ e i) = Nsuc[]TmH w σ e i
  elimTm (Nat-elim {Γ = Γ} A Az As) = Nat-elimᴹ (elimCon Γ) (elimTy A) (elimTm Az) (elimTm As)
  elimTm (Nat-elimβ-z {Γ = Γ} {w = w} A Az As i) =
    patht (elimCon Γ) (Nat-elimβ-z {w = w} A Az As)
          ([]Tmᴹ (elimCon Γ) (▹ᴹ (elimCon Γ) (Natᴹ (elimCon Γ) w))
                 (Nat-elimᴹ (elimCon Γ) (elimTy A) (elimTm Az) (elimTm As))
                 (⟨⟩ᴹ (elimCon Γ) (Natᴹ (elimCon Γ) w) (zeroᴹ (elimCon Γ))))
          (elimTm Az) i
  elimTm (Nat-elimβ-s {w = w} A Az As n e i) = Nat-elimβ-sH w A Az As n e i
  elimTm (Nat-elim[]Tm {w = w} A Az As σ ez pz es ps i) = Nat-elim[]TmH w A Az As σ ez pz es ps i
  -- Π-types
  elimTm (lam {Γ = Γ} {A = A} {B = B} f) = lamᴹ (elimCon Γ) (elimTy A) (elimTm f)
  elimTm (app {Γ = Γ} {A = A} {B = B} u) = appᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm u)
  elimTm (Πβ {Γ = Γ} {w = w} {A = A} {B = B} f i) =
    patht (▹ᴹ (elimCon Γ) (elimTy A)) (Πβ {w = w} f)
          (appᴹ (elimCon Γ) (elimTy A) (elimTy B) (lamᴹ (elimCon Γ) (elimTy A) (elimTm f))) (elimTm f) i
  elimTm (Πη {Γ = Γ} {w = w} {A = A} {B = B} u i) =
    patht (elimCon Γ) (Πη {w = w} u)
          (lamᴹ (elimCon Γ) (elimTy A) (appᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm u))) (elimTm u) i
  elimTm (lam[]Tm {w = w} f σ e i) = lam[]TmH w f σ e i
  -- Π-types without η
  elimTm (lam⁻ {Γ = Γ} {A = A} {B = B} f) = lam⁻ᴹ (elimCon Γ) (elimTy A) (elimTm f)
  elimTm (app⁻ {Γ = Γ} {A = A} {B = B} u) = app⁻ᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm u)
  elimTm (Π⁻β {Γ = Γ} {w = w} {A = A} {B = B} f i) =
    patht (▹ᴹ (elimCon Γ) (elimTy A)) (Π⁻β {w = w} f)
          (app⁻ᴹ (elimCon Γ) (elimTy A) (elimTy B) (lam⁻ᴹ (elimCon Γ) (elimTy A) (elimTm f)))
          (elimTm f) i
  elimTm (lam⁻[]Tm {w = w} f σ e i) = lam⁻[]TmH w f σ e i
  elimTm (app⁻[]Tm {w = w} F σ e pF i) = app⁻[]TmH w F σ e pF i
  -- Σ-types
  elimTm (pair {Γ = Γ} {A = A} {B = B} a b) = pairᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm a) (elimTm b)
  elimTm (π₁ {Γ = Γ} {A = A} {B = B} u) = π₁ᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm u)
  elimTm (π₂ {Γ = Γ} {A = A} {B = B} u) = π₂ᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm u)
  elimTm (Σβ₁ {Γ = Γ} {w = w} {A = A} {B = B} a b i) =
    patht (elimCon Γ) (Σβ₁ {w = w} a b)
          (π₁ᴹ (elimCon Γ) (elimTy A) (elimTy B)
               (pairᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm a) (elimTm b)))
          (elimTm a) i
  elimTm (Σβ₂ {Γ = Γ} {w = w} {A = A} {B = B} a b i) =
    patht (elimCon Γ) (Σβ₂ {w = w} a b)
          (π₂ᴹ (elimCon Γ) (elimTy A) (elimTy B)
               (pairᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm a) (elimTm b)))
          (elimTm b) i
  elimTm (Ση {Γ = Γ} {w = w} {A = A} {B = B} u i) =
    patht (elimCon Γ) (Ση {w = w} u)
          (pairᴹ (elimCon Γ) (elimTy A) (elimTy B)
                 (π₁ᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm u))
                 (π₂ᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm u)))
          (elimTm u) i
  elimTm (pair[]Tm {w = w} a b σ eb pb e i) = pair[]TmH w a b σ eb pb e i
  -- identity types
  elimTm (reflId {Γ = Γ} {A = A} a) = reflIdᴹ (elimCon Γ) (elimTy A) (elimTm a)
  elimTm (reflId[]Tm {Γ = Γ} {Δ = Δ} {A = A} a σ e i) =
    patht (elimCon Δ) (reflId[]Tm a σ e)
          ([]Tmᴹ (elimCon Δ) (elimCon Γ) (reflIdᴹ (elimCon Γ) (elimTy A) (elimTm a)) (elimSubst σ))
          (reflIdᴹ (elimCon Δ) ([]Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))
                   ([]Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ))) i
  elimTm (reflId' {Γ = Γ} {A = A} a) = reflId'ᴹ (elimCon Γ) (elimTy A) (elimTm a)
  elimTm (reflId≡reflId' {Γ = Γ} {A = A} a e i) =
    patht (elimCon Γ) (reflId≡reflId' a e)
          (reflIdᴹ (elimCon Γ) (elimTy A) (elimTm a)) (reflId'ᴹ (elimCon Γ) (elimTy A) (elimTm a)) i
  elimTm (qId {Γ = Γ} {Δ = Δ} {A = A} a σ) =
    qIdᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimTm a) (elimSubst σ)
  elimTm (qId≡q {w = w} a σ e i) = qId≡qH w a σ e i
  elimTm (Id-elim {Γ = Γ} {A = A} a P d) =
    Id-elimᴹ (elimCon Γ) (elimTy A) (elimTm a) (elimTy P) (elimTm d)
  elimTm (Id-elimβ {w = w} a P d i) = Id-elimβH w a P d i
  elimTm (Id-elim[]Tm {w = w} a P d σ ed pd i) = Id-elim[]TmH w a P d σ ed pd i
  -- equality types
  elimTm (reflEq {Γ = Γ} {A = A} a) = reflEqᴹ (elimCon Γ) (elimTy A) (elimTm a)
  elimTm (reflect {Γ = Γ} {a = a} {b = b} e i) =
    patht (elimCon Γ) (reflect e) (elimTm a) (elimTm b) i
  elimTm (Eqη {Γ = Γ} {A = A} {a = a} e i) =
    patht (elimCon Γ) (Eqη e) (reflEqᴹ (elimCon Γ) (elimTy A) (elimTm a)) (elimTm e) i
  elimTm (reflEq[]Tm {Γ = Γ} {Δ = Δ} {A = A} a σ e i) =
    patht (elimCon Δ) (reflEq[]Tm a σ e)
          ([]Tmᴹ (elimCon Δ) (elimCon Γ) (reflEqᴹ (elimCon Γ) (elimTy A) (elimTm a)) (elimSubst σ))
          (reflEqᴹ (elimCon Δ) ([]Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))
                   ([]Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ))) i

  -- | The helpers

  ⁺H {Γ = Γ} {Δ = Δ} A σ = ⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)

  ⟪⟫H {Γ = Γ} {Δ = Δ} {A = A} σ a = ⟪⟫ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) (elimTm a)

  ⟪⟫≡⁺∘⟨⟩H {Γ = Γ} {Δ = Δ} {A = A} σ a =
    pathS (elimCon Δ) (▹ᴹ (elimCon Γ) (elimTy A)) (⟪⟫≡⁺∘⟨⟩ σ a)
          (⟪⟫ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) (elimTm a))
          (⁺⟨⟩ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) (elimTm a))

  ⟨⟩∘H {Γ = Γ} {Δ = Δ} {A = A} a σ =
    pathS (elimCon Δ) (▹ᴹ (elimCon Γ) (elimTy A)) (⟨⟩∘ a σ)
          (∘ᴹ (elimCon Δ) (elimCon Γ) (▹ᴹ (elimCon Γ) (elimTy A))
              (⟨⟩ᴹ (elimCon Γ) (elimTy A) (elimTm a)) (elimSubst σ))
          (⁺⟨⟩ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)
                ([]Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ)))

  p⁺∘⟨q⟩≡idH {Γ = Γ} {A = A} =
    let ΓA = ▹ᴹ (elimCon Γ) (elimTy A) in
    pathS ΓA ΓA (p⁺∘⟨q⟩≡id {A = A})
          (⁺⟨⟩ᴹ ΓA (elimCon Γ) (elimTy A) (pᴹ (elimCon Γ) (elimTy A)) (qᴹ (elimCon Γ) (elimTy A)))
          (idᴹ ΓA)

  ∘⁺H {Γ = Γ} {Θ = Θ} {Δ = Δ} {A = A} σ' σ =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) in
    pathSᴰ (λ i → ▹ᴹ (elimCon Θ)
                     ([][]TyP (elimCon Θ) (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ') (elimSubst σ) i))
           (▹ᴹ (elimCon Γ) (elimTy A)) (∘⁺ σ' σ)
           (⁺ᴹ (elimCon Θ) (elimCon Γ) (elimTy A)
               (∘ᴹ (elimCon Θ) (elimCon Δ) (elimCon Γ) (elimSubst σ) (elimSubst σ')))
           (∘ᴹ (▹ᴹ (elimCon Θ) ([]Tyᴹ (elimCon Θ) (elimCon Δ) Aσ (elimSubst σ'))) (▹ᴹ (elimCon Δ) Aσ)
               (▹ᴹ (elimCon Γ) (elimTy A))
               (⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))
               (⁺ᴹ (elimCon Θ) (elimCon Δ) Aσ (elimSubst σ')))

  id⁺H {Γ = Γ} {A = A} =
    pathSᴰ (λ i → ▹ᴹ (elimCon Γ) ([id]TyP (elimCon Γ) (elimTy A) i))
           (▹ᴹ (elimCon Γ) (elimTy A)) (id⁺ {A = A})
           (⁺ᴹ (elimCon Γ) (elimCon Γ) (elimTy A) (idᴹ (elimCon Γ)))
           (idᴹ (▹ᴹ (elimCon Γ) (elimTy A)))

  p∘⁺H {Γ = Γ} {Δ = Δ} {A = A} σ =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) in
    pathS (▹ᴹ (elimCon Δ) Aσ) (elimCon Γ) (p∘⁺ σ)
          (∘ᴹ (▹ᴹ (elimCon Δ) Aσ) (▹ᴹ (elimCon Γ) (elimTy A)) (elimCon Γ)
              (pᴹ (elimCon Γ) (elimTy A)) (⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)))
          (∘ᴹ (▹ᴹ (elimCon Δ) Aσ) (elimCon Δ) (elimCon Γ) (elimSubst σ) (pᴹ (elimCon Δ) Aσ))

  q[⁺]TmH {Γ = Γ} {Δ = Δ} {A = A} σ e =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) in
    patht (▹ᴹ (elimCon Δ) Aσ) (q[⁺]Tm σ e)
          ([]Tmᴹ (▹ᴹ (elimCon Δ) Aσ) (▹ᴹ (elimCon Γ) (elimTy A))
                 (qᴹ (elimCon Γ) (elimTy A)) (⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)))
          (qᴹ (elimCon Δ) Aσ)

  Π[]TyH {Γ = Γ} {Δ = Δ} w A B σ =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) in
    pathT (elimCon Δ) (Π[]Ty w A B σ)
          ([]Tyᴹ (elimCon Δ) (elimCon Γ) (Πᴹ (elimCon Γ) w (elimTy A) (elimTy B)) (elimSubst σ))
          (Πᴹ (elimCon Δ) w Aσ
              ([]Tyᴹ (▹ᴹ (elimCon Δ) Aσ) (▹ᴹ (elimCon Γ) (elimTy A)) (elimTy B)
                     (⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))))

  lam[]TmH {Γ = Γ} {Δ = Δ} w {A = A} {B = B} f σ e =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) in
    patht (elimCon Δ) (lam[]Tm {w = w} f σ e)
          ([]Tmᴹ (elimCon Δ) (elimCon Γ) (lamᴹ (elimCon Γ) (elimTy A) (elimTm f)) (elimSubst σ))
          (lamᴹ (elimCon Δ) Aσ
                ([]Tmᴹ (▹ᴹ (elimCon Δ) Aσ) (▹ᴹ (elimCon Γ) (elimTy A)) (elimTm f)
                       (⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))))

  Π⁻[]TyH {Γ = Γ} {Δ = Δ} w A B σ =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) in
    pathT (elimCon Δ) (Π⁻[]Ty w A B σ)
          ([]Tyᴹ (elimCon Δ) (elimCon Γ) (Π⁻ᴹ (elimCon Γ) w (elimTy A) (elimTy B)) (elimSubst σ))
          (Π⁻ᴹ (elimCon Δ) w Aσ
              ([]Tyᴹ (▹ᴹ (elimCon Δ) Aσ) (▹ᴹ (elimCon Γ) (elimTy A)) (elimTy B)
                     (⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))))

  lam⁻[]TmH {Γ = Γ} {Δ = Δ} w {A = A} {B = B} f σ e =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) in
    patht (elimCon Δ) (lam⁻[]Tm {w = w} f σ e)
          ([]Tmᴹ (elimCon Δ) (elimCon Γ) (lam⁻ᴹ (elimCon Γ) (elimTy A) (elimTm f)) (elimSubst σ))
          (lam⁻ᴹ (elimCon Δ) Aσ
                ([]Tmᴹ (▹ᴹ (elimCon Δ) Aσ) (▹ᴹ (elimCon Γ) (elimTy A)) (elimTm f)
                       (⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))))

  app⁻[]TmH {Γ = Γ} {Δ = Δ} w {A = A} {B = B} F σ {F'} e pF =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)
        ΔA = ▹ᴹ (elimCon Δ) Aσ
        ΓA = ▹ᴹ (elimCon Γ) (elimTy A)
        wk = ⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)
    in
    patht ΔA (app⁻[]Tm {w = w} F σ e pF)
          ([]Tmᴹ ΔA ΓA (app⁻ᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm F)) wk)
          (app⁻ᴹ (elimCon Δ) Aσ ([]Tyᴹ ΔA ΓA (elimTy B) wk) (elimTm F'))

  Σ[]TyH {Γ = Γ} {Δ = Δ} w A B σ =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) in
    pathT (elimCon Δ) (Σ[]Ty w A B σ)
          ([]Tyᴹ (elimCon Δ) (elimCon Γ) (Σᴹ (elimCon Γ) w (elimTy A) (elimTy B)) (elimSubst σ))
          (Σᴹ (elimCon Δ) w Aσ
              ([]Tyᴹ (▹ᴹ (elimCon Δ) Aσ) (▹ᴹ (elimCon Γ) (elimTy A)) (elimTy B)
                     (⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))))

  pair[]TmH {Γ = Γ} {Δ = Δ} w {A = A} {B = B} a b σ {b'} eb pb e =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ) in
    patht (elimCon Δ) (pair[]Tm {w = w} a b σ eb pb e)
          ([]Tmᴹ (elimCon Δ) (elimCon Γ)
                 (pairᴹ (elimCon Γ) (elimTy A) (elimTy B) (elimTm a) (elimTm b)) (elimSubst σ))
          (pairᴹ (elimCon Δ) Aσ
                 ([]Tyᴹ (▹ᴹ (elimCon Δ) Aσ) (▹ᴹ (elimCon Γ) (elimTy A)) (elimTy B)
                        (⁺ᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)))
                 ([]Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ)) (elimTm b'))

  Eq[]TyH {Γ = Γ} {Δ = Δ} w A a b σ =
    pathT (elimCon Δ) (Eq[]Ty w A a b σ)
          ([]Tyᴹ (elimCon Δ) (elimCon Γ) (Eqᴹ (elimCon Γ) w (elimTy A) (elimTm a) (elimTm b)) (elimSubst σ))
          (Eqᴹ (elimCon Δ) w ([]Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))
               ([]Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ))
               ([]Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm b) (elimSubst σ)))

  Id[]TyH {Γ = Γ} {Δ = Δ} w A a b σ =
    pathT (elimCon Δ) (Id[]Ty w A a b σ)
          ([]Tyᴹ (elimCon Δ) (elimCon Γ) (Idᴹ (elimCon Γ) w (elimTy A) (elimTm a) (elimTm b)) (elimSubst σ))
          (Idᴹ (elimCon Δ) w ([]Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ))
               ([]Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ))
               ([]Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm b) (elimSubst σ)))

  ⊥-elim[]TmH {Γ = Γ} {Δ = Δ} w A σ =
    let Γ⊥ = ▹ᴹ (elimCon Γ) (⊥ᴹ (elimCon Γ) w)
        Δ⊥ = ▹ᴹ (elimCon Δ) (⊥ᴹ (elimCon Δ) w)
        wk = ⁺⊥ᴹ (elimCon Δ) (elimCon Γ) (elimSubst σ)
    in
    patht Δ⊥ (⊥-elim[]Tm {w = w} A σ)
          ([]Tmᴹ Δ⊥ Γ⊥ (⊥-elimᴹ (elimCon Γ) (elimTy A)) wk)
          (⊥-elimᴹ (elimCon Δ) ([]Tyᴹ Δ⊥ Γ⊥ (elimTy A) wk))

  Bool-elim[]TmH {Γ = Γ} {Δ = Δ} w A u v σ {u'} {v'} et pt ef pf =
    let ΓB = ▹ᴹ (elimCon Γ) (Boolᴹ (elimCon Γ) w)
        ΔB = ▹ᴹ (elimCon Δ) (Boolᴹ (elimCon Δ) w)
        wk = ⁺Boolᴹ (elimCon Δ) (elimCon Γ) (elimSubst σ)
    in
    patht ΔB (Bool-elim[]Tm {w = w} A u v σ et pt ef pf)
          ([]Tmᴹ ΔB ΓB (Bool-elimᴹ (elimCon Γ) (elimTy A) (elimTm u) (elimTm v)) wk)
          (Bool-elimᴹ (elimCon Δ) ([]Tyᴹ ΔB ΓB (elimTy A) wk) (elimTm u') (elimTm v'))

  Nsuc[]TmH {Δ = Δ} {Γ = Γ} w σ e =
    let ΓN = ▹ᴹ (elimCon Γ) (Natᴹ (elimCon Γ) w)
        ΔN = ▹ᴹ (elimCon Δ) (Natᴹ (elimCon Δ) w)
    in
    patht ΔN (Nsuc[]Tm {w = w} σ e)
          ([]Tmᴹ ΔN ΓN (sucᴹ (elimCon Γ)) (⁺Natᴹ (elimCon Δ) (elimCon Γ) (elimSubst σ)))
          (sucᴹ (elimCon Δ))

  Nat-elimβ-sH {Γ = Γ} w A Az As n e =
    let ΓN = ▹ᴹ (elimCon Γ) (Natᴹ (elimCon Γ) w)
        nᴾ = ⟨⟩ᴹ (elimCon Γ) (Natᴹ (elimCon Γ) w) (elimTm n)
        el = Nat-elimᴹ (elimCon Γ) (elimTy A) (elimTm Az) (elimTm As)
    in
    patht (elimCon Γ) (Nat-elimβ-s {w = w} A Az As n e)
          ([]Tmᴹ (elimCon Γ) (▹ᴹ ΓN (elimTy A)) (elimTm As)
                 (⟪⟫ᴹ (elimCon Γ) ΓN (elimTy A) nᴾ ([]Tmᴹ (elimCon Γ) ΓN el nᴾ)))
          ([]Tmᴹ (elimCon Γ) ΓN el (∘ᴹ (elimCon Γ) ΓN ΓN (suc⁺ᴹ (elimCon Γ)) nᴾ))

  Nat-elim[]TmH {Γ = Γ} {Δ = Δ} w A Az As σ {Az'} ez pz {As'} es ps =
    let ΓN = ▹ᴹ (elimCon Γ) (Natᴹ (elimCon Γ) w)
        ΔN = ▹ᴹ (elimCon Δ) (Natᴹ (elimCon Δ) w)
        wk = ⁺Natᴹ (elimCon Δ) (elimCon Γ) (elimSubst σ)
    in
    patht ΔN (Nat-elim[]Tm {w = w} A Az As σ ez pz es ps)
          ([]Tmᴹ ΔN ΓN (Nat-elimᴹ (elimCon Γ) (elimTy A) (elimTm Az) (elimTm As)) wk)
          (Nat-elimᴹ (elimCon Δ) ([]Tyᴹ ΔN ΓN (elimTy A) wk) (elimTm Az') (elimTm As'))

  qId≡qH {Γ = Γ} {Δ = Δ} w {A = A} a σ e =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)
        aσ = []Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ)
    in
    patht (IdCtxᴹ (elimCon Δ) w Aσ aσ) (qId≡q a σ e)
          (qIdᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimTm a) (elimSubst σ))
          (qᴹ (▹ᴹ (elimCon Δ) Aσ) (IdFromᴹ (elimCon Δ) w Aσ aσ))

  Id-elimβH {Γ = Γ} w {A = A} a P d =
    patht (elimCon Γ) (Id-elimβ a P d)
          ([]Tmᴹ (elimCon Γ) (IdCtxᴹ (elimCon Γ) w (elimTy A) (elimTm a))
                 (Id-elimᴹ (elimCon Γ) (elimTy A) (elimTm a) (elimTy P) (elimTm d))
                 (reflSubᴹ (elimCon Γ) (elimTy A) (elimTm a)))
          (elimTm d)

  Id-elim[]TmH {Γ = Γ} {Δ = Δ} w {A = A} a P d σ {d'} ed pd =
    let Aσ = []Tyᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimSubst σ)
        aσ = []Tmᴹ (elimCon Δ) (elimCon Γ) (elimTm a) (elimSubst σ)
        ΓI = IdCtxᴹ (elimCon Γ) w (elimTy A) (elimTm a)
        ΔI = IdCtxᴹ (elimCon Δ) w Aσ aσ
        wk = ⁺Idᴹ (elimCon Δ) (elimCon Γ) (elimTy A) (elimTm a) (elimSubst σ)
    in
    patht ΔI (Id-elim[]Tm a P d σ ed pd)
          ([]Tmᴹ ΔI ΓI (Id-elimᴹ (elimCon Γ) (elimTy A) (elimTm a) (elimTy P) (elimTm d)) wk)
          (Id-elimᴹ (elimCon Δ) Aσ aσ ([]Tyᴹ ΔI ΓI (elimTy P) wk) (elimTm d'))
