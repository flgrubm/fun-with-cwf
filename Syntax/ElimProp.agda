-- Induction on the syntax into families of propositions
open import ACwF.Models using (Theory; HasId; HasEq)

module Syntax.ElimProp (t : Theory) where

open import Agda.Primitive using (_⊔_)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (isProp→SquareP)

open import Syntax.Base t

private
  variable
    Γ Δ Θ : Con

-- | Motives

-- A family over contexts, and families of propositions over substitutions,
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
-- The elements for the contexts are explicit arguments everywhere. (They
-- could be inferred, but an inferred argument that mentions the functions
-- being defined makes Agda traverse everything defined so far, and that is
-- what made the induction below slow.)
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
      Unitᴹ : (Γᴾ : PC Γ) → PT Γᴾ UnitTy
      unitᴹ : (Γᴾ : PC Γ) → Pt Γᴾ unit

      -- the empty type
      ⊥ᴹ      : (Γᴾ : PC Γ) → PT Γᴾ ⊥Ty
      q⊥ᴹ     : (Δᴾ : PC Δ) (σ : Subst Δ Γ) → Pt (▹ᴹ Δᴾ (⊥ᴹ Δᴾ)) (q⊥ σ)
      ⊥-elimᴹ : (Γᴾ : PC Γ) {A : Ty (Γ ▹ ⊥Ty)}
              → PT (▹ᴹ Γᴾ (⊥ᴹ Γᴾ)) A → Pt (▹ᴹ Γᴾ (⊥ᴹ Γᴾ)) (⊥-elim A)

      -- the booleans
      Boolᴹ  : (Γᴾ : PC Γ) → PT Γᴾ BoolTy
      trueᴹ  : (Γᴾ : PC Γ) → Pt Γᴾ Btrue
      falseᴹ : (Γᴾ : PC Γ) → Pt Γᴾ Bfalse
      qBoolᴹ : (Δᴾ : PC Δ) (σ : Subst Δ Γ) → Pt (▹ᴹ Δᴾ (Boolᴹ Δᴾ)) (qBool σ)
      Bool-elimᴹ : (Γᴾ : PC Γ) {A : Ty (Γ ▹ BoolTy)}
                 → PT (▹ᴹ Γᴾ (Boolᴹ Γᴾ)) A
                 → {t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)} → Pt Γᴾ t
                 → {f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty)} → Pt Γᴾ f
                 → Pt (▹ᴹ Γᴾ (Boolᴹ Γᴾ)) (Bool-elim A t f)

      -- the natural numbers
      Natᴹ  : (Γᴾ : PC Γ) → PT Γᴾ NatTy
      zeroᴹ : (Γᴾ : PC Γ) → Pt Γᴾ Nzero
      qNatᴹ : (Δᴾ : PC Δ) (σ : Subst Δ Γ) → Pt (▹ᴹ Δᴾ (Natᴹ Δᴾ)) (qNat σ)
      sucᴹ  : (Γᴾ : PC Γ) → Pt (▹ᴹ Γᴾ (Natᴹ Γᴾ)) Nsuc
      Nat-elimᴹ : (Γᴾ : PC Γ) {A : Ty (Γ ▹ NatTy)}
                  (Aᴾ : PT (▹ᴹ Γᴾ (Natᴹ Γᴾ)) A)
                → {Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty)} → Pt Γᴾ Az
                → {As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty)} → Pt (▹ᴹ (▹ᴹ Γᴾ (Natᴹ Γᴾ)) Aᴾ) As
                → Pt (▹ᴹ Γᴾ (Natᴹ Γᴾ)) (Nat-elim A Az As)

      -- Π-types
      Πᴹ   : (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
           → PT (▹ᴹ Γᴾ Aᴾ) B → PT Γᴾ (ΠTy A B)
      lamᴹ : (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)} {f : Tm (Γ ▹ A) B}
           → Pt (▹ᴹ Γᴾ Aᴾ) f → Pt Γᴾ (lam f)
      appᴹ : (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
           → PT (▹ᴹ Γᴾ Aᴾ) B → {t : Tm Γ (ΠTy A B)}
           → Pt Γᴾ t → Pt (▹ᴹ Γᴾ Aᴾ) (app t)

      -- Σ-types
      Σᴹ    : (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
            → PT (▹ᴹ Γᴾ Aᴾ) B → PT Γᴾ (ΣTy A B)
      pairᴹ : (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
            → PT (▹ᴹ Γᴾ Aᴾ) B
            → {a : Tm Γ A} → Pt Γᴾ a → {b : Tm Γ (B [ ⟨ a ⟩ ]Ty)} → Pt Γᴾ b
            → Pt Γᴾ (pair a b)
      π₁ᴹ   : (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
            → PT (▹ᴹ Γᴾ Aᴾ) B → {t : Tm Γ (ΣTy A B)}
            → Pt Γᴾ t → Pt Γᴾ (π₁ t)
      π₂ᴹ   : (Γᴾ : PC Γ) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {B : Ty (Γ ▹ A)}
            → PT (▹ᴹ Γᴾ Aᴾ) B → {t : Tm Γ (ΣTy A B)}
            → Pt Γᴾ t → Pt Γᴾ (π₂ t)

      -- equality types
      Eqᴹ     : (Γᴾ : PC Γ) (w : HasEq t) {A : Ty Γ} → PT Γᴾ A
              → {a b : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ b → PT Γᴾ (EqTy w A a b)
      reflEqᴹ : (Γᴾ : PC Γ) {w : HasEq t} {A : Ty Γ} → PT Γᴾ A
              → {a : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ (reflEq {w = w} a)

      -- identity types
      Idᴹ      : (Γᴾ : PC Γ) (w : HasId t) {A : Ty Γ} → PT Γᴾ A
               → {a b : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ b → PT Γᴾ (IdTy w A a b)
      reflIdᴹ  : (Γᴾ : PC Γ) {w : HasId t} {A : Ty Γ} → PT Γᴾ A
               → {a : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ (reflId {w = w} a)
      reflId'ᴹ : (Γᴾ : PC Γ) {w : HasId t} {A : Ty Γ} → PT Γᴾ A
               → {a : Tm Γ A} → Pt Γᴾ a → Pt Γᴾ (reflId' {w = w} a)

    -- the type of paths from `a`, and the context of the motive
    IdFromᴹ : (Γᴾ : PC Γ) (w : HasId t) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {a : Tm Γ A}
            → Pt Γᴾ a → PT (▹ᴹ Γᴾ Aᴾ) (IdFrom w a)
    IdFromᴹ Γᴾ w Aᴾ aᴾ =
      Idᴹ (▹ᴹ Γᴾ Aᴾ) w ([]Tyᴹ (▹ᴹ Γᴾ Aᴾ) Γᴾ Aᴾ (pᴹ Γᴾ Aᴾ))
          ([]Tmᴹ (▹ᴹ Γᴾ Aᴾ) Γᴾ aᴾ (pᴹ Γᴾ Aᴾ)) (qᴹ Γᴾ Aᴾ)

    IdCtxᴹ : (Γᴾ : PC Γ) (w : HasId t) {A : Ty Γ} (Aᴾ : PT Γᴾ A) {a : Tm Γ A}
           → Pt Γᴾ a → PC (IdCtx w A a)
    IdCtxᴹ Γᴾ w Aᴾ aᴾ = ▹ᴹ (▹ᴹ Γᴾ Aᴾ) (IdFromᴹ Γᴾ w Aᴾ aᴾ)

    field
      qIdᴹ     : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {w : HasId t} {A : Ty Γ} (Aᴾ : PT Γᴾ A)
                 {a : Tm Γ A} (aᴾ : Pt Γᴾ a) {σ : Subst Δ Γ} (σᴾ : PS Δᴾ Γᴾ σ)
               → Pt (IdCtxᴹ Δᴾ w ([]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ) ([]Tmᴹ Δᴾ Γᴾ aᴾ σᴾ)) (qId {w = w} a σ)
      Id-elimᴹ : (Γᴾ : PC Γ) {w : HasId t} {A : Ty Γ} (Aᴾ : PT Γᴾ A)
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
    ⁺⊥ᴹ : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ : Subst Δ Γ}
        → PS Δᴾ Γᴾ σ → PS (▹ᴹ Δᴾ (⊥ᴹ Δᴾ)) (▹ᴹ Γᴾ (⊥ᴹ Γᴾ)) (σ ⁺⊥)
    ⁺⊥ᴹ Δᴾ Γᴾ {σ} σᴾ =
      ⟪⟫ᴹ (▹ᴹ Δᴾ (⊥ᴹ Δᴾ)) Γᴾ (⊥ᴹ Γᴾ)
          (∘ᴹ (▹ᴹ Δᴾ (⊥ᴹ Δᴾ)) Δᴾ Γᴾ σᴾ (pᴹ Δᴾ (⊥ᴹ Δᴾ))) (q⊥ᴹ Δᴾ σ)

    ⁺Boolᴹ : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ : Subst Δ Γ}
           → PS Δᴾ Γᴾ σ → PS (▹ᴹ Δᴾ (Boolᴹ Δᴾ)) (▹ᴹ Γᴾ (Boolᴹ Γᴾ)) (σ ⁺Bool)
    ⁺Boolᴹ Δᴾ Γᴾ {σ} σᴾ =
      ⟪⟫ᴹ (▹ᴹ Δᴾ (Boolᴹ Δᴾ)) Γᴾ (Boolᴹ Γᴾ)
          (∘ᴹ (▹ᴹ Δᴾ (Boolᴹ Δᴾ)) Δᴾ Γᴾ σᴾ (pᴹ Δᴾ (Boolᴹ Δᴾ))) (qBoolᴹ Δᴾ σ)

    ⁺Natᴹ : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {σ : Subst Δ Γ}
          → PS Δᴾ Γᴾ σ → PS (▹ᴹ Δᴾ (Natᴹ Δᴾ)) (▹ᴹ Γᴾ (Natᴹ Γᴾ)) (σ ⁺Nat)
    ⁺Natᴹ Δᴾ Γᴾ {σ} σᴾ =
      ⟪⟫ᴹ (▹ᴹ Δᴾ (Natᴹ Δᴾ)) Γᴾ (Natᴹ Γᴾ)
          (∘ᴹ (▹ᴹ Δᴾ (Natᴹ Δᴾ)) Δᴾ Γᴾ σᴾ (pᴹ Δᴾ (Natᴹ Δᴾ))) (qNatᴹ Δᴾ σ)

    -- the successor
    suc⁺ᴹ : (Γᴾ : PC Γ) → PS (▹ᴹ Γᴾ (Natᴹ Γᴾ)) (▹ᴹ Γᴾ (Natᴹ Γᴾ)) suc⁺
    suc⁺ᴹ Γᴾ = ⟪⟫ᴹ (▹ᴹ Γᴾ (Natᴹ Γᴾ)) Γᴾ (Natᴹ Γᴾ) (pᴹ Γᴾ (Natᴹ Γᴾ)) (sucᴹ Γᴾ)

    -- for identity types
    reflSubᴹ : (Γᴾ : PC Γ) {w : HasId t} {A : Ty Γ} (Aᴾ : PT Γᴾ A) {a : Tm Γ A}
               (aᴾ : Pt Γᴾ a) → PS Γᴾ (IdCtxᴹ Γᴾ w Aᴾ aᴾ) (reflSub a)
    reflSubᴹ Γᴾ {w} Aᴾ aᴾ =
      ⟪⟫ᴹ Γᴾ (▹ᴹ Γᴾ Aᴾ) (IdFromᴹ Γᴾ w Aᴾ aᴾ) (⟨⟩ᴹ Γᴾ Aᴾ aᴾ) (reflId'ᴹ Γᴾ Aᴾ aᴾ)

    ⁺Idᴹ : (Δᴾ : PC Δ) (Γᴾ : PC Γ) {w : HasId t} {A : Ty Γ} (Aᴾ : PT Γᴾ A)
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

  elimC : (Γ : Con) → PC Γ
  elimS : (σ : Subst Δ Γ) → PS (elimC Δ) (elimC Γ) σ
  elimT : (A : Ty Γ) → PT (elimC Γ) A
  elimt : {A : Ty Γ} (a : Tm Γ A) → Pt (elimC Γ) a

  -- Agda checks these four one at a time, so the cases whose statements only
  -- make sense once a later one computes are given by helpers that are
  -- defined at the end. The four are only ever called on arguments of the
  -- case at hand, which is what the termination checker needs to see.
  private
    ⁺H : (A : Ty Γ) (σ : Subst Δ Γ) → PS (elimC (Δ ▹ A [ σ ]Ty)) (elimC (Γ ▹ A)) (_⁺ {A = A} σ)
    ⟪⟫H : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty))
        → PS (elimC Δ) (elimC (Γ ▹ A)) ⟪ σ , a ⟫
    ⟪⟫≡⁺∘⟨⟩H : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty))
             → PathP (λ i → PS (elimC Δ) (elimC (Γ ▹ A)) (⟪⟫≡⁺∘⟨⟩ σ a i))
                     (elimS ⟪ σ , a ⟫) (elimS (σ ⁺ ∘ ⟨ a ⟩))
    ⟨⟩∘H : {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
         → PathP (λ i → PS (elimC Δ) (elimC (Γ ▹ A)) (⟨⟩∘ a σ i))
                 (elimS (⟨ a ⟩ ∘ σ)) (elimS (σ ⁺ ∘ ⟨ a [ σ ]Tm ⟩))
    p⁺∘⟨q⟩≡idH : {A : Ty Γ}
               → PathP (λ i → PS (elimC (Γ ▹ A)) (elimC (Γ ▹ A)) (p⁺∘⟨q⟩≡id {A = A} i))
                       (elimS (p ⁺ ∘ ⟨ q ⟩)) (elimS id)
    ∘⁺H : {A : Ty Γ} (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
        → PathP (λ i → PS (elimC (Θ ▹ [][]Ty A σ' σ i)) (elimC (Γ ▹ A)) (∘⁺ {A = A} σ' σ i))
                (elimS ((σ ∘ σ') ⁺)) (elimS (σ ⁺ ∘ σ' ⁺))
    id⁺H : {A : Ty Γ}
         → PathP (λ i → PS (elimC (Γ ▹ [id]Ty A i)) (elimC (Γ ▹ A)) (id⁺ {A = A} i))
                 (elimS (id ⁺)) (elimS id)
    p∘⁺H : {A : Ty Γ} (σ : Subst Δ Γ)
         → PathP (λ i → PS (elimC (Δ ▹ A [ σ ]Ty)) (elimC Γ) (p∘⁺ {A = A} σ i))
                 (elimS (p ∘ σ ⁺)) (elimS (σ ∘ p))
    q[⁺]TmH : {A : Ty Γ} (σ : Subst Δ Γ) (e : A [ p ]Ty [ σ ⁺ ]Ty ≡ A [ σ ]Ty [ p ]Ty)
            → PathP (λ i → Pt (elimC (Δ ▹ A [ σ ]Ty)) (q[⁺]Tm σ e i))
                    (elimt (q [ σ ⁺ ]Tm)) (elimt q)
    Id[]TyH : (w : HasId t) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
            → PathP (λ i → PT (elimC Δ) (Id[]Ty w A a b σ i))
                    (elimT (IdTy w A a b [ σ ]Ty))
                    (elimT (IdTy w (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)))
    qId≡qH : (w : HasId t) {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
             (e : IdFrom w a [ σ ⁺ ∘ p ]Ty ≡ IdFrom w (a [ σ ]Tm) [ p ]Ty)
           → PathP (λ i → Pt (elimC (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm))) (qId≡q a σ e i))
                   (elimt (qId a σ)) (elimt q)
    Id-elimβH : (w : HasId t) {A : Ty Γ} (a : Tm Γ A)
                   (P : Ty (IdCtx w A a))
                   (d : Tm Γ (P [ reflSub a ]Ty))
              → PathP (λ i → Pt (elimC Γ) (Id-elimβ a P d i))
                      (elimt (Id-elim a P d [ reflSub a ]Tm)) (elimt d)
    Id-elim[]TmH : (w : HasId t) {A : Ty Γ} (a : Tm Γ A)
                   (P : Ty (IdCtx w A a))
                   (d : Tm Γ (P [ reflSub a ]Ty))
                   (σ : Subst Δ Γ)
                   {d' : Tm Δ (P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm) ]Ty)}
                   (ed : P [ reflSub a ]Ty [ σ ]Ty ≡ P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm) ]Ty)
                   (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
                 → PathP (λ i → Pt (elimC (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm)))
                                   (Id-elim[]Tm a P d σ ed pd i))
                         (elimt (Id-elim a P d [ σ ⁺Id ]Tm))
                         (elimt (Id-elim (a [ σ ]Tm) (P [ σ ⁺Id ]Ty) d'))
    Eq[]TyH : (w : HasEq t) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
            → PathP (λ i → PT (elimC Δ) (Eq[]Ty w A a b σ i))
                    (elimT (EqTy w A a b [ σ ]Ty))
                    (elimT (EqTy w (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)))
    Π[]TyH : (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
           → PathP (λ i → PT (elimC Δ) (Π[]Ty A B σ i))
                   (elimT (ΠTy A B [ σ ]Ty)) (elimT (ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)))
    ⊥-elim[]TmH : (A : Ty (Γ ▹ ⊥Ty)) (σ : Subst Δ Γ)
                → PathP (λ i → Pt (elimC (Δ ▹ ⊥Ty)) (⊥-elim[]Tm A σ i))
                        (elimt (⊥-elim A [ σ ⁺⊥ ]Tm))
                        (elimt (⊥-elim (A [ σ ⁺⊥ ]Ty)))
    Bool-elim[]TmH : (A : Ty (Γ ▹ BoolTy))
                     (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty)) (σ : Subst Δ Γ)
                     {t' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)}
                     {f' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)}
                     (et : A [ ⟨ Btrue ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)
                     (pt : PathP (λ i → Tm Δ (et i)) (t [ σ ]Tm) t')
                     (ef : A [ ⟨ Bfalse ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)
                     (pf : PathP (λ i → Tm Δ (ef i)) (f [ σ ]Tm) f')
                   → PathP (λ i → Pt (elimC (Δ ▹ BoolTy)) (Bool-elim[]Tm A t f σ et pt ef pf i))
                           (elimt (Bool-elim A t f [ σ ⁺Bool ]Tm))
                           (elimt (Bool-elim (A [ σ ⁺Bool ]Ty) t' f'))
    Nsuc[]TmH : (σ : Subst Δ Γ) (e : NatTy [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy [ p ]Ty)
              → PathP (λ i → Pt (elimC (Δ ▹ NatTy)) (Nsuc[]Tm σ e i))
                      (elimt (Nsuc [ σ ⁺Nat ]Tm)) (elimt Nsuc)
    Nat-elimβ-sH : (A : Ty (Γ ▹ NatTy))
                  (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                  (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                   (n : Tm Γ NatTy)
                   (e : A [ sucσ ]Ty [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Ty
                      ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty)
                 → PathP (λ i → Pt (elimC Γ) (Nat-elimβ-s A Az As n e i))
                         (elimt (As [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Tm))
                         (elimt (Nat-elim A Az As [ suc⁺ ∘ ⟨ n ⟩ ]Tm))
    Nat-elim[]TmH : (A : Ty (Γ ▹ NatTy))
                  (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                  (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                    (σ : Subst Δ Γ)
                    {Az' : Tm Δ (A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)}
                    (ez : A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)
                    (pz : PathP (λ i → Tm Δ (ez i)) (Az [ σ ]Tm) Az')
                    {As' : Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (A [ σ ⁺Nat ]Ty [ sucσ ]Ty)}
                    (es : A [ sucσ ]Ty [ (σ ⁺Nat) ⁺ ]Ty ≡ A [ σ ⁺Nat ]Ty [ sucσ ]Ty)
                    (ps : PathP (λ i → Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (es i))
                                (As [ (σ ⁺Nat) ⁺ ]Tm) As')
                  → PathP (λ i → Pt (elimC (Δ ▹ NatTy)) (Nat-elim[]Tm A Az As σ ez pz es ps i))
                          (elimt (Nat-elim A Az As [ σ ⁺Nat ]Tm))
                          (elimt (Nat-elim (A [ σ ⁺Nat ]Ty) Az' As'))
    Σ[]TyH : (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
           → PathP (λ i → PT (elimC Δ) (Σ[]Ty A B σ i))
                   (elimT (ΣTy A B [ σ ]Ty)) (elimT (ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)))
    pair[]TmH : {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty)) (σ : Subst Δ Γ)
                {b' : Tm Δ (B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)}
                (eb : B [ ⟨ a ⟩ ]Ty [ σ ]Ty ≡ B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)
                (pb : PathP (λ i → Tm Δ (eb i)) (b [ σ ]Tm) b')
                (e : ΣTy A B [ σ ]Ty ≡ ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
              → PathP (λ i → Pt (elimC Δ) (pair[]Tm a b σ eb pb e i))
                      (elimt (pair a b [ σ ]Tm)) (elimt (pair (a [ σ ]Tm) b'))
    lam[]TmH : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (σ : Subst Δ Γ)
               (e : ΠTy A B [ σ ]Ty ≡ ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
             → PathP (λ i → Pt (elimC Δ) (lam[]Tm f σ e i))
                     (elimt (lam f [ σ ]Tm)) (elimt (lam (f [ σ ⁺ ]Tm)))

  elimC ε       = εᴹ
  elimC (Γ ▹ A) = ▹ᴹ (elimC Γ) (elimT A)

  elimS (id {Γ = Γ}) = idᴹ (elimC Γ)
  elimS (_∘_ {Δ = Δ} {Γ = Γ} {Θ = Θ} σ σ') = ∘ᴹ (elimC Θ) (elimC Δ) (elimC Γ) (elimS σ) (elimS σ')
  elimS (! {Γ = Γ}) = !ᴹ (elimC Γ)
  elimS (p {Γ = Γ} {A = A}) = pᴹ (elimC Γ) (elimT A)
  elimS (_⁺ {A = A} σ) = ⁺H A σ
  elimS (⟨_⟩ {Γ = Γ} {A = A} a) = ⟨⟩ᴹ (elimC Γ) (elimT A) (elimt a)
  elimS (idl {Δ = Δ} {Γ = Γ} σ i) =
    pathS (elimC Δ) (elimC Γ) (idl σ)
          (∘ᴹ (elimC Δ) (elimC Γ) (elimC Γ) (idᴹ (elimC Γ)) (elimS σ)) (elimS σ) i
  elimS (idr {Δ = Δ} {Γ = Γ} σ i) =
    pathS (elimC Δ) (elimC Γ) (idr σ)
          (∘ᴹ (elimC Δ) (elimC Δ) (elimC Γ) (elimS σ) (idᴹ (elimC Δ))) (elimS σ) i
  elimS (assoc {Δ = Δ} {Γ = Γ} {Θ = Θ} {Ξ = Ξ} σ σ' σ'' i) =
    pathS (elimC Ξ) (elimC Γ) (assoc σ σ' σ'')
          (∘ᴹ (elimC Ξ) (elimC Θ) (elimC Γ)
              (∘ᴹ (elimC Θ) (elimC Δ) (elimC Γ) (elimS σ) (elimS σ')) (elimS σ''))
          (∘ᴹ (elimC Ξ) (elimC Δ) (elimC Γ)
              (elimS σ) (∘ᴹ (elimC Ξ) (elimC Θ) (elimC Δ) (elimS σ') (elimS σ''))) i
  elimS (isSetSubst {Δ = Δ} {Γ = Γ} σ τ e e' i j) =
    isProp→SquareP {B = λ i j → PS (elimC Δ) (elimC Γ) (isSetSubst σ τ e e' i j)}
                   (λ i j → isPropPS)
                   (λ i → elimS σ) (λ i → elimS τ) (λ j → elimS (e j)) (λ j → elimS (e' j)) i j
  elimS (!η {Γ = Γ} σ i) = pathS (elimC Γ) εᴹ (!η σ) (elimS σ) (!ᴹ (elimC Γ)) i
  elimS ⟪ σ , a ⟫         = ⟪⟫H σ a
  elimS (⟪⟫≡⁺∘⟨⟩ σ a i)   = ⟪⟫≡⁺∘⟨⟩H σ a i
  elimS (⟨⟩∘ a σ i)       = ⟨⟩∘H a σ i
  elimS (p⁺∘⟨q⟩≡id i)     = p⁺∘⟨q⟩≡idH i
  elimS (∘⁺ σ' σ i)       = ∘⁺H σ' σ i
  elimS (id⁺ i)           = id⁺H i
  elimS (p∘⁺ σ i)         = p∘⁺H σ i
  elimS (p∘⟨⟩≡id {Γ = Γ} {A = A} a i) =
    pathS (elimC Γ) (elimC Γ) (p∘⟨⟩≡id a)
          (∘ᴹ (elimC Γ) (▹ᴹ (elimC Γ) (elimT A)) (elimC Γ)
              (pᴹ (elimC Γ) (elimT A)) (⟨⟩ᴹ (elimC Γ) (elimT A) (elimt a)))
          (idᴹ (elimC Γ)) i

  elimT (_[_]Ty {Γ = Γ} {Δ = Δ} A σ) = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ)
  elimT ([id]Ty {Γ = Γ} A i) = [id]TyP (elimC Γ) (elimT A) i
  elimT ([][]Ty {Γ = Γ} {Θ = Θ} {Δ = Δ} A σ' σ i) =
    [][]TyP (elimC Θ) (elimC Δ) (elimC Γ) (elimT A) (elimS σ') (elimS σ) i
  elimT (isSetTy {Γ = Γ} A B e e' i j) =
    isProp→SquareP {B = λ i j → PT (elimC Γ) (isSetTy A B e e' i j)}
                   (λ i j → isPropPT)
                   (λ i → elimT A) (λ i → elimT B) (λ j → elimT (e j)) (λ j → elimT (e' j)) i j
  elimT (UnitTy {Γ = Γ}) = Unitᴹ (elimC Γ)
  elimT (Unit[]Ty {Δ = Δ} {Γ = Γ} σ i) =
    pathT (elimC Δ) (Unit[]Ty σ)
          ([]Tyᴹ (elimC Δ) (elimC Γ) (Unitᴹ (elimC Γ)) (elimS σ)) (Unitᴹ (elimC Δ)) i
  elimT (⊥Ty {Γ = Γ}) = ⊥ᴹ (elimC Γ)
  elimT (⊥[]Ty {Δ = Δ} {Γ = Γ} σ i) =
    pathT (elimC Δ) (⊥[]Ty σ)
          ([]Tyᴹ (elimC Δ) (elimC Γ) (⊥ᴹ (elimC Γ)) (elimS σ)) (⊥ᴹ (elimC Δ)) i
  elimT (BoolTy {Γ = Γ}) = Boolᴹ (elimC Γ)
  elimT (Bool[]Ty {Δ = Δ} {Γ = Γ} σ i) =
    pathT (elimC Δ) (Bool[]Ty σ)
          ([]Tyᴹ (elimC Δ) (elimC Γ) (Boolᴹ (elimC Γ)) (elimS σ)) (Boolᴹ (elimC Δ)) i
  elimT (NatTy {Γ = Γ}) = Natᴹ (elimC Γ)
  elimT (Nat[]Ty {Δ = Δ} {Γ = Γ} σ i) =
    pathT (elimC Δ) (Nat[]Ty σ)
          ([]Tyᴹ (elimC Δ) (elimC Γ) (Natᴹ (elimC Γ)) (elimS σ)) (Natᴹ (elimC Δ)) i
  elimT (ΠTy {Γ = Γ} A B) = Πᴹ (elimC Γ) (elimT A) (elimT B)
  elimT (Π[]Ty A B σ i) = Π[]TyH A B σ i
  elimT (ΣTy {Γ = Γ} A B) = Σᴹ (elimC Γ) (elimT A) (elimT B)
  elimT (Σ[]Ty A B σ i) = Σ[]TyH A B σ i
  elimT (IdTy {Γ = Γ} w A a b) = Idᴹ (elimC Γ) w (elimT A) (elimt a) (elimt b)
  elimT (Id[]Ty w A a b σ i) = Id[]TyH w A a b σ i
  elimT (EqTy {Γ = Γ} w A a b) = Eqᴹ (elimC Γ) w (elimT A) (elimt a) (elimt b)
  elimT (Eq[]Ty w A a b σ i) = Eq[]TyH w A a b σ i

  elimt (_[_]Tm {Γ = Γ} {Δ = Δ} a σ) = []Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ)
  elimt (q {Γ = Γ} {A = A}) = qᴹ (elimC Γ) (elimT A)
  elimt ([id]Tm {Γ = Γ} a i) =
    patht (elimC Γ) ([id]Tm a)
          ([]Tmᴹ (elimC Γ) (elimC Γ) (elimt a) (idᴹ (elimC Γ))) (elimt a) i
  elimt ([][]Tm {Γ = Γ} {Θ = Θ} {Δ = Δ} a σ' σ i) =
    patht (elimC Θ) ([][]Tm a σ' σ)
          ([]Tmᴹ (elimC Θ) (elimC Γ) (elimt a)
                 (∘ᴹ (elimC Θ) (elimC Δ) (elimC Γ) (elimS σ) (elimS σ')))
          ([]Tmᴹ (elimC Θ) (elimC Δ) ([]Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ)) (elimS σ')) i
  elimt (isSetTm {Γ = Γ} a b e e' i j) =
    isProp→SquareP {B = λ i j → Pt (elimC Γ) (isSetTm a b e e' i j)}
                   (λ i j → isPropPt)
                   (λ i → elimt a) (λ i → elimt b) (λ j → elimt (e j)) (λ j → elimt (e' j)) i j
  elimt (q[⁺]Tm σ e i) = q[⁺]TmH σ e i
  elimt (q[⟨⟩]Tm {Γ = Γ} {A = A} a e i) =
    patht (elimC Γ) (q[⟨⟩]Tm a e)
          ([]Tmᴹ (elimC Γ) (▹ᴹ (elimC Γ) (elimT A))
                 (qᴹ (elimC Γ) (elimT A)) (⟨⟩ᴹ (elimC Γ) (elimT A) (elimt a)))
          (elimt a) i
  -- the unit type
  elimt (unit {Γ = Γ}) = unitᴹ (elimC Γ)
  elimt (Unitη {Γ = Γ} u i) = patht (elimC Γ) (Unitη u) (elimt u) (unitᴹ (elimC Γ)) i
  elimt (unit[]Tm {Δ = Δ} {Γ = Γ} σ e i) =
    patht (elimC Δ) (unit[]Tm σ e)
          ([]Tmᴹ (elimC Δ) (elimC Γ) (unitᴹ (elimC Γ)) (elimS σ)) (unitᴹ (elimC Δ)) i
  -- the empty type
  elimt (q⊥ {Δ = Δ} {Γ = Γ} σ) = q⊥ᴹ (elimC Δ) σ
  elimt (q⊥≡q {Δ = Δ} {Γ = Γ} σ e i) =
    patht (▹ᴹ (elimC Δ) (⊥ᴹ (elimC Δ))) (q⊥≡q σ e)
          (q⊥ᴹ (elimC Δ) σ) (qᴹ (elimC Δ) (⊥ᴹ (elimC Δ))) i
  elimt (⊥-elim {Γ = Γ} A) = ⊥-elimᴹ (elimC Γ) (elimT A)
  elimt (⊥-elim[]Tm A σ i) = ⊥-elim[]TmH A σ i
  -- the booleans
  elimt (Btrue {Γ = Γ})  = trueᴹ (elimC Γ)
  elimt (Bfalse {Γ = Γ}) = falseᴹ (elimC Γ)
  elimt (Btrue[]Tm {Δ = Δ} {Γ = Γ} σ e i) =
    patht (elimC Δ) (Btrue[]Tm σ e)
          ([]Tmᴹ (elimC Δ) (elimC Γ) (trueᴹ (elimC Γ)) (elimS σ)) (trueᴹ (elimC Δ)) i
  elimt (Bfalse[]Tm {Δ = Δ} {Γ = Γ} σ e i) =
    patht (elimC Δ) (Bfalse[]Tm σ e)
          ([]Tmᴹ (elimC Δ) (elimC Γ) (falseᴹ (elimC Γ)) (elimS σ)) (falseᴹ (elimC Δ)) i
  elimt (qBool {Δ = Δ} {Γ = Γ} σ) = qBoolᴹ (elimC Δ) σ
  elimt (qBool≡q {Δ = Δ} {Γ = Γ} σ e i) =
    patht (▹ᴹ (elimC Δ) (Boolᴹ (elimC Δ))) (qBool≡q σ e)
          (qBoolᴹ (elimC Δ) σ) (qᴹ (elimC Δ) (Boolᴹ (elimC Δ))) i
  elimt (Bool-elim {Γ = Γ} A u v) = Bool-elimᴹ (elimC Γ) (elimT A) (elimt u) (elimt v)
  elimt (Bool-elimβ-t {Γ = Γ} A u v i) =
    patht (elimC Γ) (Bool-elimβ-t A u v)
          ([]Tmᴹ (elimC Γ) (▹ᴹ (elimC Γ) (Boolᴹ (elimC Γ)))
                 (Bool-elimᴹ (elimC Γ) (elimT A) (elimt u) (elimt v))
                 (⟨⟩ᴹ (elimC Γ) (Boolᴹ (elimC Γ)) (trueᴹ (elimC Γ))))
          (elimt u) i
  elimt (Bool-elimβ-f {Γ = Γ} A u v i) =
    patht (elimC Γ) (Bool-elimβ-f A u v)
          ([]Tmᴹ (elimC Γ) (▹ᴹ (elimC Γ) (Boolᴹ (elimC Γ)))
                 (Bool-elimᴹ (elimC Γ) (elimT A) (elimt u) (elimt v))
                 (⟨⟩ᴹ (elimC Γ) (Boolᴹ (elimC Γ)) (falseᴹ (elimC Γ))))
          (elimt v) i
  elimt (Bool-elim[]Tm A u v σ et pt ef pf i) = Bool-elim[]TmH A u v σ et pt ef pf i
  -- the natural numbers
  elimt (Nzero {Γ = Γ}) = zeroᴹ (elimC Γ)
  elimt (Nzero[]Tm {Δ = Δ} {Γ = Γ} σ e i) =
    patht (elimC Δ) (Nzero[]Tm σ e)
          ([]Tmᴹ (elimC Δ) (elimC Γ) (zeroᴹ (elimC Γ)) (elimS σ)) (zeroᴹ (elimC Δ)) i
  elimt (qNat {Δ = Δ} {Γ = Γ} σ) = qNatᴹ (elimC Δ) σ
  elimt (qNat≡q {Δ = Δ} {Γ = Γ} σ e i) =
    patht (▹ᴹ (elimC Δ) (Natᴹ (elimC Δ))) (qNat≡q σ e)
          (qNatᴹ (elimC Δ) σ) (qᴹ (elimC Δ) (Natᴹ (elimC Δ))) i
  elimt (Nsuc {Γ = Γ}) = sucᴹ (elimC Γ)
  elimt (Nsuc[]Tm σ e i) = Nsuc[]TmH σ e i
  elimt (Nat-elim {Γ = Γ} A Az As) = Nat-elimᴹ (elimC Γ) (elimT A) (elimt Az) (elimt As)
  elimt (Nat-elimβ-z {Γ = Γ} A Az As i) =
    patht (elimC Γ) (Nat-elimβ-z A Az As)
          ([]Tmᴹ (elimC Γ) (▹ᴹ (elimC Γ) (Natᴹ (elimC Γ)))
                 (Nat-elimᴹ (elimC Γ) (elimT A) (elimt Az) (elimt As))
                 (⟨⟩ᴹ (elimC Γ) (Natᴹ (elimC Γ)) (zeroᴹ (elimC Γ))))
          (elimt Az) i
  elimt (Nat-elimβ-s A Az As n e i) = Nat-elimβ-sH A Az As n e i
  elimt (Nat-elim[]Tm A Az As σ ez pz es ps i) = Nat-elim[]TmH A Az As σ ez pz es ps i
  -- Π-types
  elimt (lam {Γ = Γ} {A = A} {B = B} f) = lamᴹ (elimC Γ) (elimT A) (elimt f)
  elimt (app {Γ = Γ} {A = A} {B = B} u) = appᴹ (elimC Γ) (elimT A) (elimT B) (elimt u)
  elimt (Πβ {Γ = Γ} {A = A} {B = B} f i) =
    patht (▹ᴹ (elimC Γ) (elimT A)) (Πβ f)
          (appᴹ (elimC Γ) (elimT A) (elimT B) (lamᴹ (elimC Γ) (elimT A) (elimt f))) (elimt f) i
  elimt (Πη {Γ = Γ} {A = A} {B = B} u i) =
    patht (elimC Γ) (Πη u)
          (lamᴹ (elimC Γ) (elimT A) (appᴹ (elimC Γ) (elimT A) (elimT B) (elimt u))) (elimt u) i
  elimt (lam[]Tm f σ e i) = lam[]TmH f σ e i
  -- Σ-types
  elimt (pair {Γ = Γ} {A = A} {B = B} a b) = pairᴹ (elimC Γ) (elimT A) (elimT B) (elimt a) (elimt b)
  elimt (π₁ {Γ = Γ} {A = A} {B = B} u) = π₁ᴹ (elimC Γ) (elimT A) (elimT B) (elimt u)
  elimt (π₂ {Γ = Γ} {A = A} {B = B} u) = π₂ᴹ (elimC Γ) (elimT A) (elimT B) (elimt u)
  elimt (Σβ₁ {Γ = Γ} {A = A} {B = B} a b i) =
    patht (elimC Γ) (Σβ₁ a b)
          (π₁ᴹ (elimC Γ) (elimT A) (elimT B)
               (pairᴹ (elimC Γ) (elimT A) (elimT B) (elimt a) (elimt b)))
          (elimt a) i
  elimt (Σβ₂ {Γ = Γ} {A = A} {B = B} a b i) =
    patht (elimC Γ) (Σβ₂ a b)
          (π₂ᴹ (elimC Γ) (elimT A) (elimT B)
               (pairᴹ (elimC Γ) (elimT A) (elimT B) (elimt a) (elimt b)))
          (elimt b) i
  elimt (Ση {Γ = Γ} {A = A} {B = B} u i) =
    patht (elimC Γ) (Ση u)
          (pairᴹ (elimC Γ) (elimT A) (elimT B)
                 (π₁ᴹ (elimC Γ) (elimT A) (elimT B) (elimt u))
                 (π₂ᴹ (elimC Γ) (elimT A) (elimT B) (elimt u)))
          (elimt u) i
  elimt (pair[]Tm a b σ eb pb e i) = pair[]TmH a b σ eb pb e i
  -- identity types
  elimt (reflId {Γ = Γ} {A = A} a) = reflIdᴹ (elimC Γ) (elimT A) (elimt a)
  elimt (reflId[]Tm {Γ = Γ} {Δ = Δ} {A = A} a σ e i) =
    patht (elimC Δ) (reflId[]Tm a σ e)
          ([]Tmᴹ (elimC Δ) (elimC Γ) (reflIdᴹ (elimC Γ) (elimT A) (elimt a)) (elimS σ))
          (reflIdᴹ (elimC Δ) ([]Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ))
                   ([]Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ))) i
  elimt (reflId' {Γ = Γ} {A = A} a) = reflId'ᴹ (elimC Γ) (elimT A) (elimt a)
  elimt (reflId≡reflId' {Γ = Γ} {A = A} a e i) =
    patht (elimC Γ) (reflId≡reflId' a e)
          (reflIdᴹ (elimC Γ) (elimT A) (elimt a)) (reflId'ᴹ (elimC Γ) (elimT A) (elimt a)) i
  elimt (qId {Γ = Γ} {Δ = Δ} {A = A} a σ) =
    qIdᴹ (elimC Δ) (elimC Γ) (elimT A) (elimt a) (elimS σ)
  elimt (qId≡q {w = w} a σ e i) = qId≡qH w a σ e i
  elimt (Id-elim {Γ = Γ} {A = A} a P d) =
    Id-elimᴹ (elimC Γ) (elimT A) (elimt a) (elimT P) (elimt d)
  elimt (Id-elimβ {w = w} a P d i) = Id-elimβH w a P d i
  elimt (Id-elim[]Tm {w = w} a P d σ ed pd i) = Id-elim[]TmH w a P d σ ed pd i
  -- equality types
  elimt (reflEq {Γ = Γ} {A = A} a) = reflEqᴹ (elimC Γ) (elimT A) (elimt a)
  elimt (reflect {Γ = Γ} {a = a} {b = b} e i) =
    patht (elimC Γ) (reflect e) (elimt a) (elimt b) i
  elimt (Eqη {Γ = Γ} {A = A} {a = a} e i) =
    patht (elimC Γ) (Eqη e) (reflEqᴹ (elimC Γ) (elimT A) (elimt a)) (elimt e) i
  elimt (reflEq[]Tm {Γ = Γ} {Δ = Δ} {A = A} a σ e i) =
    patht (elimC Δ) (reflEq[]Tm a σ e)
          ([]Tmᴹ (elimC Δ) (elimC Γ) (reflEqᴹ (elimC Γ) (elimT A) (elimt a)) (elimS σ))
          (reflEqᴹ (elimC Δ) ([]Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ))
                   ([]Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ))) i

  -- | The helpers

  ⁺H {Γ = Γ} {Δ = Δ} A σ = ⁺ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ)

  ⟪⟫H {Γ = Γ} {Δ = Δ} {A = A} σ a = ⟪⟫ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) (elimt a)

  ⟪⟫≡⁺∘⟨⟩H {Γ = Γ} {Δ = Δ} {A = A} σ a =
    pathS (elimC Δ) (▹ᴹ (elimC Γ) (elimT A)) (⟪⟫≡⁺∘⟨⟩ σ a)
          (⟪⟫ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) (elimt a))
          (⁺⟨⟩ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) (elimt a))

  ⟨⟩∘H {Γ = Γ} {Δ = Δ} {A = A} a σ =
    pathS (elimC Δ) (▹ᴹ (elimC Γ) (elimT A)) (⟨⟩∘ a σ)
          (∘ᴹ (elimC Δ) (elimC Γ) (▹ᴹ (elimC Γ) (elimT A))
              (⟨⟩ᴹ (elimC Γ) (elimT A) (elimt a)) (elimS σ))
          (⁺⟨⟩ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ)
                ([]Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ)))

  p⁺∘⟨q⟩≡idH {Γ = Γ} {A = A} =
    let ΓA = ▹ᴹ (elimC Γ) (elimT A) in
    pathS ΓA ΓA (p⁺∘⟨q⟩≡id {A = A})
          (⁺⟨⟩ᴹ ΓA (elimC Γ) (elimT A) (pᴹ (elimC Γ) (elimT A)) (qᴹ (elimC Γ) (elimT A)))
          (idᴹ ΓA)

  ∘⁺H {Γ = Γ} {Θ = Θ} {Δ = Δ} {A = A} σ' σ =
    let Aσ = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) in
    pathSᴰ (λ i → ▹ᴹ (elimC Θ)
                     ([][]TyP (elimC Θ) (elimC Δ) (elimC Γ) (elimT A) (elimS σ') (elimS σ) i))
           (▹ᴹ (elimC Γ) (elimT A)) (∘⁺ σ' σ)
           (⁺ᴹ (elimC Θ) (elimC Γ) (elimT A)
               (∘ᴹ (elimC Θ) (elimC Δ) (elimC Γ) (elimS σ) (elimS σ')))
           (∘ᴹ (▹ᴹ (elimC Θ) ([]Tyᴹ (elimC Θ) (elimC Δ) Aσ (elimS σ'))) (▹ᴹ (elimC Δ) Aσ)
               (▹ᴹ (elimC Γ) (elimT A))
               (⁺ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ))
               (⁺ᴹ (elimC Θ) (elimC Δ) Aσ (elimS σ')))

  id⁺H {Γ = Γ} {A = A} =
    pathSᴰ (λ i → ▹ᴹ (elimC Γ) ([id]TyP (elimC Γ) (elimT A) i))
           (▹ᴹ (elimC Γ) (elimT A)) (id⁺ {A = A})
           (⁺ᴹ (elimC Γ) (elimC Γ) (elimT A) (idᴹ (elimC Γ)))
           (idᴹ (▹ᴹ (elimC Γ) (elimT A)))

  p∘⁺H {Γ = Γ} {Δ = Δ} {A = A} σ =
    let Aσ = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) in
    pathS (▹ᴹ (elimC Δ) Aσ) (elimC Γ) (p∘⁺ σ)
          (∘ᴹ (▹ᴹ (elimC Δ) Aσ) (▹ᴹ (elimC Γ) (elimT A)) (elimC Γ)
              (pᴹ (elimC Γ) (elimT A)) (⁺ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ)))
          (∘ᴹ (▹ᴹ (elimC Δ) Aσ) (elimC Δ) (elimC Γ) (elimS σ) (pᴹ (elimC Δ) Aσ))

  q[⁺]TmH {Γ = Γ} {Δ = Δ} {A = A} σ e =
    let Aσ = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) in
    patht (▹ᴹ (elimC Δ) Aσ) (q[⁺]Tm σ e)
          ([]Tmᴹ (▹ᴹ (elimC Δ) Aσ) (▹ᴹ (elimC Γ) (elimT A))
                 (qᴹ (elimC Γ) (elimT A)) (⁺ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ)))
          (qᴹ (elimC Δ) Aσ)

  Π[]TyH {Γ = Γ} {Δ = Δ} A B σ =
    let Aσ = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) in
    pathT (elimC Δ) (Π[]Ty A B σ)
          ([]Tyᴹ (elimC Δ) (elimC Γ) (Πᴹ (elimC Γ) (elimT A) (elimT B)) (elimS σ))
          (Πᴹ (elimC Δ) Aσ
              ([]Tyᴹ (▹ᴹ (elimC Δ) Aσ) (▹ᴹ (elimC Γ) (elimT A)) (elimT B)
                     (⁺ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ))))

  lam[]TmH {Γ = Γ} {Δ = Δ} {A = A} {B = B} f σ e =
    let Aσ = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) in
    patht (elimC Δ) (lam[]Tm f σ e)
          ([]Tmᴹ (elimC Δ) (elimC Γ) (lamᴹ (elimC Γ) (elimT A) (elimt f)) (elimS σ))
          (lamᴹ (elimC Δ) Aσ
                ([]Tmᴹ (▹ᴹ (elimC Δ) Aσ) (▹ᴹ (elimC Γ) (elimT A)) (elimt f)
                       (⁺ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ))))

  Σ[]TyH {Γ = Γ} {Δ = Δ} A B σ =
    let Aσ = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) in
    pathT (elimC Δ) (Σ[]Ty A B σ)
          ([]Tyᴹ (elimC Δ) (elimC Γ) (Σᴹ (elimC Γ) (elimT A) (elimT B)) (elimS σ))
          (Σᴹ (elimC Δ) Aσ
              ([]Tyᴹ (▹ᴹ (elimC Δ) Aσ) (▹ᴹ (elimC Γ) (elimT A)) (elimT B)
                     (⁺ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ))))

  pair[]TmH {Γ = Γ} {Δ = Δ} {A = A} {B = B} a b σ {b'} eb pb e =
    let Aσ = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ) in
    patht (elimC Δ) (pair[]Tm a b σ eb pb e)
          ([]Tmᴹ (elimC Δ) (elimC Γ)
                 (pairᴹ (elimC Γ) (elimT A) (elimT B) (elimt a) (elimt b)) (elimS σ))
          (pairᴹ (elimC Δ) Aσ
                 ([]Tyᴹ (▹ᴹ (elimC Δ) Aσ) (▹ᴹ (elimC Γ) (elimT A)) (elimT B)
                        (⁺ᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ)))
                 ([]Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ)) (elimt b'))

  Eq[]TyH {Γ = Γ} {Δ = Δ} w A a b σ =
    pathT (elimC Δ) (Eq[]Ty w A a b σ)
          ([]Tyᴹ (elimC Δ) (elimC Γ) (Eqᴹ (elimC Γ) w (elimT A) (elimt a) (elimt b)) (elimS σ))
          (Eqᴹ (elimC Δ) w ([]Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ))
               ([]Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ))
               ([]Tmᴹ (elimC Δ) (elimC Γ) (elimt b) (elimS σ)))

  Id[]TyH {Γ = Γ} {Δ = Δ} w A a b σ =
    pathT (elimC Δ) (Id[]Ty w A a b σ)
          ([]Tyᴹ (elimC Δ) (elimC Γ) (Idᴹ (elimC Γ) w (elimT A) (elimt a) (elimt b)) (elimS σ))
          (Idᴹ (elimC Δ) w ([]Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ))
               ([]Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ))
               ([]Tmᴹ (elimC Δ) (elimC Γ) (elimt b) (elimS σ)))

  ⊥-elim[]TmH {Γ = Γ} {Δ = Δ} A σ =
    let Γ⊥ = ▹ᴹ (elimC Γ) (⊥ᴹ (elimC Γ))
        Δ⊥ = ▹ᴹ (elimC Δ) (⊥ᴹ (elimC Δ))
        wk = ⁺⊥ᴹ (elimC Δ) (elimC Γ) (elimS σ)
    in
    patht Δ⊥ (⊥-elim[]Tm A σ)
          ([]Tmᴹ Δ⊥ Γ⊥ (⊥-elimᴹ (elimC Γ) (elimT A)) wk)
          (⊥-elimᴹ (elimC Δ) ([]Tyᴹ Δ⊥ Γ⊥ (elimT A) wk))

  Bool-elim[]TmH {Γ = Γ} {Δ = Δ} A u v σ {u'} {v'} et pt ef pf =
    let ΓB = ▹ᴹ (elimC Γ) (Boolᴹ (elimC Γ))
        ΔB = ▹ᴹ (elimC Δ) (Boolᴹ (elimC Δ))
        wk = ⁺Boolᴹ (elimC Δ) (elimC Γ) (elimS σ)
    in
    patht ΔB (Bool-elim[]Tm A u v σ et pt ef pf)
          ([]Tmᴹ ΔB ΓB (Bool-elimᴹ (elimC Γ) (elimT A) (elimt u) (elimt v)) wk)
          (Bool-elimᴹ (elimC Δ) ([]Tyᴹ ΔB ΓB (elimT A) wk) (elimt u') (elimt v'))

  Nsuc[]TmH {Δ = Δ} {Γ = Γ} σ e =
    let ΓN = ▹ᴹ (elimC Γ) (Natᴹ (elimC Γ))
        ΔN = ▹ᴹ (elimC Δ) (Natᴹ (elimC Δ))
    in
    patht ΔN (Nsuc[]Tm σ e)
          ([]Tmᴹ ΔN ΓN (sucᴹ (elimC Γ)) (⁺Natᴹ (elimC Δ) (elimC Γ) (elimS σ)))
          (sucᴹ (elimC Δ))

  Nat-elimβ-sH {Γ = Γ} A Az As n e =
    let ΓN = ▹ᴹ (elimC Γ) (Natᴹ (elimC Γ))
        nᴾ = ⟨⟩ᴹ (elimC Γ) (Natᴹ (elimC Γ)) (elimt n)
        el = Nat-elimᴹ (elimC Γ) (elimT A) (elimt Az) (elimt As)
    in
    patht (elimC Γ) (Nat-elimβ-s A Az As n e)
          ([]Tmᴹ (elimC Γ) (▹ᴹ ΓN (elimT A)) (elimt As)
                 (⟪⟫ᴹ (elimC Γ) ΓN (elimT A) nᴾ ([]Tmᴹ (elimC Γ) ΓN el nᴾ)))
          ([]Tmᴹ (elimC Γ) ΓN el (∘ᴹ (elimC Γ) ΓN ΓN (suc⁺ᴹ (elimC Γ)) nᴾ))

  Nat-elim[]TmH {Γ = Γ} {Δ = Δ} A Az As σ {Az'} ez pz {As'} es ps =
    let ΓN = ▹ᴹ (elimC Γ) (Natᴹ (elimC Γ))
        ΔN = ▹ᴹ (elimC Δ) (Natᴹ (elimC Δ))
        wk = ⁺Natᴹ (elimC Δ) (elimC Γ) (elimS σ)
    in
    patht ΔN (Nat-elim[]Tm A Az As σ ez pz es ps)
          ([]Tmᴹ ΔN ΓN (Nat-elimᴹ (elimC Γ) (elimT A) (elimt Az) (elimt As)) wk)
          (Nat-elimᴹ (elimC Δ) ([]Tyᴹ ΔN ΓN (elimT A) wk) (elimt Az') (elimt As'))

  qId≡qH {Γ = Γ} {Δ = Δ} w {A = A} a σ e =
    let Aσ = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ)
        aσ = []Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ)
    in
    patht (IdCtxᴹ (elimC Δ) w Aσ aσ) (qId≡q a σ e)
          (qIdᴹ (elimC Δ) (elimC Γ) (elimT A) (elimt a) (elimS σ))
          (qᴹ (▹ᴹ (elimC Δ) Aσ) (IdFromᴹ (elimC Δ) w Aσ aσ))

  Id-elimβH {Γ = Γ} w {A = A} a P d =
    patht (elimC Γ) (Id-elimβ a P d)
          ([]Tmᴹ (elimC Γ) (IdCtxᴹ (elimC Γ) w (elimT A) (elimt a))
                 (Id-elimᴹ (elimC Γ) (elimT A) (elimt a) (elimT P) (elimt d))
                 (reflSubᴹ (elimC Γ) (elimT A) (elimt a)))
          (elimt d)

  Id-elim[]TmH {Γ = Γ} {Δ = Δ} w {A = A} a P d σ {d'} ed pd =
    let Aσ = []Tyᴹ (elimC Δ) (elimC Γ) (elimT A) (elimS σ)
        aσ = []Tmᴹ (elimC Δ) (elimC Γ) (elimt a) (elimS σ)
        ΓI = IdCtxᴹ (elimC Γ) w (elimT A) (elimt a)
        ΔI = IdCtxᴹ (elimC Δ) w Aσ aσ
        wk = ⁺Idᴹ (elimC Δ) (elimC Γ) (elimT A) (elimt a) (elimS σ)
    in
    patht ΔI (Id-elim[]Tm a P d σ ed pd)
          ([]Tmᴹ ΔI ΓI (Id-elimᴹ (elimC Γ) (elimT A) (elimt a) (elimT P) (elimt d)) wk)
          (Id-elimᴹ (elimC Δ) Aσ aσ ([]Tyᴹ ΔI ΓI (elimT P) wk) (elimt d'))
