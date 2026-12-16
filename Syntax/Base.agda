-- The syntax of type theory, as a quotient inductive-inductive type
-- for the theory `t`
open import ACwF.Models using (Theory; HasId; HasEq)

module Syntax.Base (t : Theory) where

open import Cubical.Foundations.Prelude

infixl 30 _▹_
infixr 9  _∘_
infix  40 _[_]Ty _[_]Tm

data Con   : Type
data Subst : Con → Con → Type
data Ty    : Con → Type
data Tm    : (Γ : Con) → Ty Γ → Type

-- Agda brings the constructors of a mutual family into scope one type at a
-- time, but the constructors of these four types refer to each other in
-- both directions.  So the ones that are needed early are first declared under
-- primed names, and defined to be the constructors once those exist.  The
-- primed names are not meant to be used: they unfold to the real ones.
private
  infixr 9  _∘'_
  infix  40 _[_]Ty' _[_]Tm'

  id'     : {Γ : Con} → Subst Γ Γ
  _∘'_    : {Γ Δ Θ : Con} (σ : Subst Δ Γ) (σ' : Subst Θ Δ) → Subst Θ Γ
  _[_]Ty' : {Γ Δ : Con} (A : Ty Γ) (σ : Subst Δ Γ) → Ty Δ
  [id]Ty' : {Γ : Con} (A : Ty Γ) → A [ id' ]Ty' ≡ A
  [][]Ty' : {Γ Δ Θ : Con} (A : Ty Γ) (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
          → A [ σ ∘' σ' ]Ty' ≡ A [ σ ]Ty' [ σ' ]Ty'
  _[_]Tm' : {Γ Δ : Con} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ) → Tm Δ (A [ σ ]Ty')

-- | Contexts

data Con where
  ε   : Con
  _▹_ : (Γ : Con) (A : Ty Γ) → Con

private
  p' : {Γ : Con} {A : Ty Γ} → Subst (Γ ▹ A) Γ
  q' : {Γ : Con} {A : Ty Γ} → Tm (Γ ▹ A) (A [ p' ]Ty')

-- | Substitutions

data Subst where
  -- the category
  id    : {Γ : Con} → Subst Γ Γ
  _∘_   : {Γ Δ Θ : Con} (σ : Subst Δ Γ) (σ' : Subst Θ Δ) → Subst Θ Γ
  idl   : {Γ Δ : Con} (σ : Subst Δ Γ) → id ∘ σ ≡ σ
  idr   : {Γ Δ : Con} (σ : Subst Δ Γ) → σ ∘ id ≡ σ
  assoc : {Γ Δ Θ Ξ : Con} (σ : Subst Δ Γ) (σ' : Subst Θ Δ) (σ'' : Subst Ξ Θ)
        → (σ ∘ σ') ∘ σ'' ≡ σ ∘ (σ' ∘ σ'')
  isSetSubst : {Γ Δ : Con} → isSet (Subst Δ Γ)
  -- the empty context is terminal
  !  : {Γ : Con} → Subst Γ ε
  !η : {Γ : Con} (σ : Subst Γ ε) → σ ≡ !
  -- context extension, in the single substitution calculus
  p   : {Γ : Con} {A : Ty Γ} → Subst (Γ ▹ A) Γ
  _⁺  : {Γ Δ : Con} {A : Ty Γ} (σ : Subst Δ Γ) → Subst (Δ ▹ A [ σ ]Ty') (Γ ▹ A)
  ⟨_⟩ : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) → Subst Γ (Γ ▹ A)
  ⟨⟩∘ : {Γ Δ : Con} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
      → ⟨ a ⟩ ∘ σ ≡ σ ⁺ ∘ ⟨ a [ σ ]Tm' ⟩
  p⁺∘⟨q⟩≡id : {Γ : Con} {A : Ty Γ} → p' ⁺ ∘ ⟨ q' ⟩ ≡ id {Γ ▹ A}
  ∘⁺  : {Γ Δ Θ : Con} {A : Ty Γ} (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
      → PathP (λ i → Subst (Θ ▹ [][]Ty' A σ' σ i) (Γ ▹ A)) ((σ ∘' σ') ⁺) (σ ⁺ ∘ σ' ⁺)
  id⁺ : {Γ : Con} {A : Ty Γ}
      → PathP (λ i → Subst (Γ ▹ [id]Ty' A i) (Γ ▹ A)) (id' ⁺) id
  p∘⁺ : {Γ Δ : Con} {A : Ty Γ} (σ : Subst Δ Γ) → p {A = A} ∘ σ ⁺ ≡ σ ∘ p
  p∘⟨⟩≡id : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) → p ∘ ⟨ a ⟩ ≡ id
  -- pairing: weakening followed by instantiation.  (It is a constructor, and
  -- not defined, so that it is interpreted by the pairing of a model.)
  ⟪_,_⟫ : {Γ Δ : Con} {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty')) → Subst Δ (Γ ▹ A)
  ⟪⟫≡⁺∘⟨⟩ : {Γ Δ : Con} {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty'))
          → ⟪ σ , a ⟫ ≡ σ ⁺ ∘ ⟨ a ⟩

id'  = id
_∘'_ = _∘_
p'   = p

-- | Types

data Ty where
  _[_]Ty  : {Γ Δ : Con} (A : Ty Γ) (σ : Subst Δ Γ) → Ty Δ
  [id]Ty  : {Γ : Con} (A : Ty Γ) → A [ id ]Ty ≡ A
  [][]Ty  : {Γ Δ Θ : Con} (A : Ty Γ) (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
          → A [ σ ∘ σ' ]Ty ≡ A [ σ ]Ty [ σ' ]Ty
  isSetTy : {Γ : Con} → isSet (Ty Γ)
  -- the unit type
  UnitTy   : {Γ : Con} → Ty Γ
  Unit[]Ty : {Γ Δ : Con} (σ : Subst Δ Γ) → UnitTy [ σ ]Ty ≡ UnitTy
  -- the empty type
  ⊥Ty   : {Γ : Con} → Ty Γ
  ⊥[]Ty : {Γ Δ : Con} (σ : Subst Δ Γ) → ⊥Ty [ σ ]Ty ≡ ⊥Ty
  -- the booleans
  BoolTy   : {Γ : Con} → Ty Γ
  Bool[]Ty : {Γ Δ : Con} (σ : Subst Δ Γ) → BoolTy [ σ ]Ty ≡ BoolTy
  -- the natural numbers
  NatTy   : {Γ : Con} → Ty Γ
  Nat[]Ty : {Γ Δ : Con} (σ : Subst Δ Γ) → NatTy [ σ ]Ty ≡ NatTy
  -- Σ-types
  ΣTy   : {Γ : Con} (A : Ty Γ) (B : Ty (Γ ▹ A)) → Ty Γ
  Σ[]Ty : {Γ Δ : Con} (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
        → ΣTy A B [ σ ]Ty ≡ ΣTy (A [ σ ]Ty') (B [ σ ⁺ ]Ty)
  -- identity types, in the theories that have them
  IdTy   : {Γ : Con} (w : HasId t) (A : Ty Γ) (a b : Tm Γ A) → Ty Γ
  Id[]Ty : {Γ Δ : Con} (w : HasId t) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
         → IdTy w A a b [ σ ]Ty ≡ IdTy w (A [ σ ]Ty') (a [ σ ]Tm') (b [ σ ]Tm')
  -- equality types, in the theories that have them
  EqTy   : {Γ : Con} (w : HasEq t) (A : Ty Γ) (a b : Tm Γ A) → Ty Γ
  Eq[]Ty : {Γ Δ : Con} (w : HasEq t) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
         → EqTy w A a b [ σ ]Ty ≡ EqTy w (A [ σ ]Ty') (a [ σ ]Tm') (b [ σ ]Tm')
  -- Π-types
  ΠTy   : {Γ : Con} (A : Ty Γ) (B : Ty (Γ ▹ A)) → Ty Γ
  Π[]Ty : {Γ Δ : Con} (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
        → ΠTy A B [ σ ]Ty ≡ ΠTy (A [ σ ]Ty') (B [ σ ⁺ ]Ty)

_[_]Ty' = _[_]Ty
[id]Ty' = [id]Ty
[][]Ty' = [][]Ty

-- | Derived notions

-- The substitutions that the rules for the eliminators mention are defined
-- with pairing.  They are made of terms, so they can only be defined after
-- those; the terms are stated with them.

infix 30 _⁺⊥ _⁺Bool _⁺Nat _⁺Id

-- weakening into a context extended by the empty type, the booleans or the
-- natural numbers
_⁺⊥    : {Γ Δ : Con} (σ : Subst Δ Γ) → Subst (Δ ▹ ⊥Ty) (Γ ▹ ⊥Ty)
_⁺Bool : {Γ Δ : Con} (σ : Subst Δ Γ) → Subst (Δ ▹ BoolTy) (Γ ▹ BoolTy)
_⁺Nat  : {Γ Δ : Con} (σ : Subst Δ Γ) → Subst (Δ ▹ NatTy) (Γ ▹ NatTy)

-- the substitution (γ , n) ↦ (γ , suc n), and (γ , n , a) ↦ (γ , suc n)
suc⁺ : {Γ : Con} → Subst (Γ ▹ NatTy) (Γ ▹ NatTy)
sucσ : {Γ : Con} {A : Ty (Γ ▹ NatTy)} → Subst (Γ ▹ NatTy ▹ A) (Γ ▹ NatTy)

-- the type of paths from `a` to the last variable, and the context of the
-- motive of the eliminator of identity types
IdFrom : {Γ : Con} (w : HasId t) {A : Ty Γ} (a : Tm Γ A) → Ty (Γ ▹ A)
IdFrom w {A} a = IdTy w (A [ p ]Ty) (a [ p ]Tm') q'

IdCtx : {Γ : Con} (w : HasId t) (A : Ty Γ) (a : Tm Γ A) → Con
IdCtx {Γ} w A a = Γ ▹ A ▹ IdFrom w a

-- the substitution γ ↦ (γ , a , refl), and weakening into `IdCtx`
reflSub : {Γ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A) → Subst Γ (IdCtx w A a)
_⁺Id    : {Γ Δ : Con} {w : HasId t} {A : Ty Γ} {a : Tm Γ A} (σ : Subst Δ Γ)
        → Subst (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm')) (IdCtx w A a)

-- | Terms

data Tm where
  _[_]Tm  : {Γ Δ : Con} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ) → Tm Δ (A [ σ ]Ty)
  [id]Tm  : {Γ : Con} {A : Ty Γ} (a : Tm Γ A)
          → PathP (λ i → Tm Γ ([id]Ty A i)) (a [ id ]Tm) a
  [][]Tm  : {Γ Δ Θ : Con} {A : Ty Γ} (a : Tm Γ A) (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
          → PathP (λ i → Tm Θ ([][]Ty A σ' σ i)) (a [ σ ∘ σ' ]Tm) (a [ σ ]Tm [ σ' ]Tm)
  isSetTm : {Γ : Con} {A : Ty Γ} → isSet (Tm Γ A)
  q       : {Γ : Con} {A : Ty Γ} → Tm (Γ ▹ A) (A [ p ]Ty)
  -- over any path between the types
  q[⁺]Tm  : {Γ Δ : Con} {A : Ty Γ} (σ : Subst Δ Γ)
            (e : A [ p ]Ty [ σ ⁺ ]Ty ≡ A [ σ ]Ty [ p ]Ty)
          → PathP (λ i → Tm (Δ ▹ A [ σ ]Ty) (e i)) (q [ σ ⁺ ]Tm) q
  q[⟨⟩]Tm : {Γ : Con} {A : Ty Γ} (a : Tm Γ A)
            (e : A [ p ]Ty [ ⟨ a ⟩ ]Ty ≡ A)
          → PathP (λ i → Tm Γ (e i)) (q [ ⟨ a ⟩ ]Tm) a
  -- the unit type
  unit     : {Γ : Con} → Tm Γ UnitTy
  Unitη    : {Γ : Con} (t : Tm Γ UnitTy) → t ≡ unit
  unit[]Tm : {Γ Δ : Con} (σ : Subst Δ Γ) (e : UnitTy [ σ ]Ty ≡ UnitTy)
           → PathP (λ i → Tm Δ (e i)) (unit [ σ ]Tm) unit
  -- the empty type: the variable retyped for the weakening `σ ⁺⊥` (Forded),
  -- and the eliminator, stable under that weakening
  q⊥   : {Γ Δ : Con} (σ : Subst Δ Γ) → Tm (Δ ▹ ⊥Ty) (⊥Ty [ σ ∘ p ]Ty)
  q⊥≡q : {Γ Δ : Con} (σ : Subst Δ Γ) (e : ⊥Ty [ σ ∘ p ]Ty ≡ ⊥Ty [ p ]Ty)
       → PathP (λ i → Tm (Δ ▹ ⊥Ty) (e i)) (q⊥ σ) q
  ⊥-elim : {Γ : Con} (A : Ty (Γ ▹ ⊥Ty)) → Tm (Γ ▹ ⊥Ty) A
  ⊥-elim[]Tm : {Γ Δ : Con} (A : Ty (Γ ▹ ⊥Ty)) (σ : Subst Δ Γ)
             → ⊥-elim A [ σ ⁺⊥ ]Tm ≡ ⊥-elim (A [ σ ⁺⊥ ]Ty)
  -- the booleans: the two elements, the variable retyped for the weakening
  -- `σ ⁺Bool` (Forded), and the eliminator, stable under that weakening
  Btrue      : {Γ : Con} → Tm Γ BoolTy
  Bfalse     : {Γ : Con} → Tm Γ BoolTy
  Btrue[]Tm  : {Γ Δ : Con} (σ : Subst Δ Γ) (e : BoolTy [ σ ]Ty ≡ BoolTy)
             → PathP (λ i → Tm Δ (e i)) (Btrue [ σ ]Tm) Btrue
  Bfalse[]Tm : {Γ Δ : Con} (σ : Subst Δ Γ) (e : BoolTy [ σ ]Ty ≡ BoolTy)
             → PathP (λ i → Tm Δ (e i)) (Bfalse [ σ ]Tm) Bfalse
  qBool   : {Γ Δ : Con} (σ : Subst Δ Γ) → Tm (Δ ▹ BoolTy) (BoolTy [ σ ∘ p ]Ty)
  qBool≡q : {Γ Δ : Con} (σ : Subst Δ Γ) (e : BoolTy [ σ ∘ p ]Ty ≡ BoolTy [ p ]Ty)
          → PathP (λ i → Tm (Δ ▹ BoolTy) (e i)) (qBool σ) q
  Bool-elim : {Γ : Con} (A : Ty (Γ ▹ BoolTy))
              (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
            → Tm (Γ ▹ BoolTy) A
  Bool-elimβ-t : {Γ : Con} (A : Ty (Γ ▹ BoolTy))
                 (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
               → Bool-elim A t f [ ⟨ Btrue ⟩ ]Tm ≡ t
  Bool-elimβ-f : {Γ : Con} (A : Ty (Γ ▹ BoolTy))
                 (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
               → Bool-elim A t f [ ⟨ Bfalse ⟩ ]Tm ≡ f
  Bool-elim[]Tm : {Γ Δ : Con} (A : Ty (Γ ▹ BoolTy))
                  (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
                  (σ : Subst Δ Γ)
                  {t' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)}
                  {f' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)}
                  (et : A [ ⟨ Btrue ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)
                  (pt : PathP (λ i → Tm Δ (et i)) (t [ σ ]Tm) t')
                  (ef : A [ ⟨ Bfalse ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)
                  (pf : PathP (λ i → Tm Δ (ef i)) (f [ σ ]Tm) f')
                → Bool-elim A t f [ σ ⁺Bool ]Tm ≡ Bool-elim (A [ σ ⁺Bool ]Ty) t' f'
  -- the natural numbers: zero, the variable retyped for the weakening
  -- `σ ⁺Nat` (Forded), the successor of the last variable, and the eliminator
  Nzero     : {Γ : Con} → Tm Γ NatTy
  Nzero[]Tm : {Γ Δ : Con} (σ : Subst Δ Γ) (e : NatTy [ σ ]Ty ≡ NatTy)
            → PathP (λ i → Tm Δ (e i)) (Nzero [ σ ]Tm) Nzero
  qNat   : {Γ Δ : Con} (σ : Subst Δ Γ) → Tm (Δ ▹ NatTy) (NatTy [ σ ∘ p ]Ty)
  qNat≡q : {Γ Δ : Con} (σ : Subst Δ Γ) (e : NatTy [ σ ∘ p ]Ty ≡ NatTy [ p ]Ty)
         → PathP (λ i → Tm (Δ ▹ NatTy) (e i)) (qNat σ) q
  Nsuc     : {Γ : Con} → Tm (Γ ▹ NatTy) (NatTy [ p ]Ty)
  Nsuc[]Tm : {Γ Δ : Con} (σ : Subst Δ Γ) (e : NatTy [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy [ p ]Ty)
           → PathP (λ i → Tm (Δ ▹ NatTy) (e i)) (Nsuc [ σ ⁺Nat ]Tm) Nsuc
  Nat-elim : {Γ : Con} (A : Ty (Γ ▹ NatTy))
             (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
             (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
           → Tm (Γ ▹ NatTy) A
  Nat-elimβ-z : {Γ : Con} (A : Ty (Γ ▹ NatTy))
                (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
              → Nat-elim A Az As [ ⟨ Nzero ⟩ ]Tm ≡ Az
  Nat-elimβ-s : {Γ : Con} (A : Ty (Γ ▹ NatTy))
                (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                (n : Tm Γ NatTy)
                (e : A [ sucσ ]Ty [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Ty
                   ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty)
              → PathP (λ i → Tm Γ (e i))
                      (As [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Tm)
                      (Nat-elim A Az As [ suc⁺ ∘ ⟨ n ⟩ ]Tm)
  Nat-elim[]Tm : {Γ Δ : Con} (A : Ty (Γ ▹ NatTy))
                 (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                 (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                 (σ : Subst Δ Γ)
                 {Az' : Tm Δ (A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)}
                 (ez : A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)
                 (pz : PathP (λ i → Tm Δ (ez i)) (Az [ σ ]Tm) Az')
                 {As' : Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (A [ σ ⁺Nat ]Ty [ sucσ ]Ty)}
                 (es : A [ sucσ ]Ty [ (σ ⁺Nat) ⁺ ]Ty ≡ A [ σ ⁺Nat ]Ty [ sucσ ]Ty)
                 (ps : PathP (λ i → Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (es i)) (As [ (σ ⁺Nat) ⁺ ]Tm) As')
               → Nat-elim A Az As [ σ ⁺Nat ]Tm ≡ Nat-elim (A [ σ ⁺Nat ]Ty) Az' As'
  -- Π-types
  lam : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) → Tm Γ (ΠTy A B)
  app : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (ΠTy A B)) → Tm (Γ ▹ A) B
  Πβ  : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) → app (lam f) ≡ f
  Πη  : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (ΠTy A B)) → lam (app F) ≡ F
  lam[]Tm : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (σ : Subst Δ Γ)
            (e : ΠTy A B [ σ ]Ty ≡ ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
          → PathP (λ i → Tm Δ (e i)) (lam f [ σ ]Tm) (lam (f [ σ ⁺ ]Tm))
  -- Σ-types
  pair : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
       → Tm Γ (ΣTy A B)
  π₁   : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B)) → Tm Γ A
  π₂   : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B)) → Tm Γ (B [ ⟨ π₁ t ⟩ ]Ty)
  Σβ₁  : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
       → π₁ (pair a b) ≡ a
  Σβ₂  : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
       → PathP (λ i → Tm Γ (B [ ⟨ Σβ₁ a b i ⟩ ]Ty)) (π₂ (pair a b)) b
  Ση   : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B))
       → pair (π₁ t) (π₂ t) ≡ t
  pair[]Tm : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
             (σ : Subst Δ Γ)
             {b' : Tm Δ (B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)}
             (eb : B [ ⟨ a ⟩ ]Ty [ σ ]Ty ≡ B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)
             (pb : PathP (λ i → Tm Δ (eb i)) (b [ σ ]Tm) b')
             (e : ΣTy A B [ σ ]Ty ≡ ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
           → PathP (λ i → Tm Δ (e i)) (pair a b [ σ ]Tm) (pair (a [ σ ]Tm) b')
  -- identity types: reflexivity, also in the form that `reflSub` needs
  -- (Forded), the variable for the path retyped for the weakening `σ ⁺Id`
  -- (Forded), and the eliminator
  reflId     : {Γ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A) → Tm Γ (IdTy w A a a)
  reflId[]Tm : {Γ Δ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
               (e : IdTy w A a a [ σ ]Ty ≡ IdTy w (A [ σ ]Ty) (a [ σ ]Tm) (a [ σ ]Tm))
             → PathP (λ i → Tm Δ (e i)) (reflId a [ σ ]Tm) (reflId (a [ σ ]Tm))
  reflId'    : {Γ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A)
             → Tm Γ (IdFrom w a [ ⟨ a ⟩ ]Ty)
  reflId≡reflId' : {Γ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A)
                   (e : IdTy w A a a ≡ IdFrom w a [ ⟨ a ⟩ ]Ty)
                 → PathP (λ i → Tm Γ (e i)) (reflId a) (reflId' a)
  qId   : {Γ Δ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
        → Tm (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm')) (IdFrom w a [ σ ⁺ ∘ p ]Ty)
  qId≡q : {Γ Δ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
          (e : IdFrom w a [ σ ⁺ ∘ p ]Ty ≡ IdFrom w (a [ σ ]Tm') [ p ]Ty)
        → PathP (λ i → Tm (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm')) (e i)) (qId a σ) q
  Id-elim  : {Γ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A)
             (P : Ty (IdCtx w A a)) (d : Tm Γ (P [ reflSub a ]Ty))
           → Tm (IdCtx w A a) P
  Id-elimβ : {Γ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A)
             (P : Ty (IdCtx w A a)) (d : Tm Γ (P [ reflSub a ]Ty))
           → Id-elim a P d [ reflSub a ]Tm ≡ d
  Id-elim[]Tm : {Γ Δ : Con} {w : HasId t} {A : Ty Γ} (a : Tm Γ A)
                (P : Ty (IdCtx w A a)) (d : Tm Γ (P [ reflSub a ]Ty))
                (σ : Subst Δ Γ)
                {d' : Tm Δ (P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm') ]Ty)}
                (ed : P [ reflSub a ]Ty [ σ ]Ty ≡ P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm') ]Ty)
                (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
              → Id-elim a P d [ σ ⁺Id ]Tm ≡ Id-elim (a [ σ ]Tm') (P [ σ ⁺Id ]Ty) d'
  -- equality types: reflexivity, equality reflection, and uniqueness of
  -- equality proofs
  reflEq  : {Γ : Con} {w : HasEq t} {A : Ty Γ} (a : Tm Γ A) → Tm Γ (EqTy w A a a)
  reflect : {Γ : Con} {w : HasEq t} {A : Ty Γ} {a b : Tm Γ A} (e : Tm Γ (EqTy w A a b)) → a ≡ b
  Eqη     : {Γ : Con} {w : HasEq t} {A : Ty Γ} {a b : Tm Γ A} (e : Tm Γ (EqTy w A a b))
          → PathP (λ i → Tm Γ (EqTy w A a (reflect e i))) (reflEq a) e
  reflEq[]Tm : {Γ Δ : Con} {w : HasEq t} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
               (e : EqTy w A a a [ σ ]Ty ≡ EqTy w (A [ σ ]Ty) (a [ σ ]Tm) (a [ σ ]Tm))
             → PathP (λ i → Tm Δ (e i)) (reflEq a [ σ ]Tm) (reflEq (a [ σ ]Tm))

_[_]Tm' = _[_]Tm
q'      = q

-- | The derived notions, defined


σ ⁺⊥    = ⟪ σ ∘ p , q⊥ σ ⟫
σ ⁺Bool = ⟪ σ ∘ p , qBool σ ⟫
σ ⁺Nat  = ⟪ σ ∘ p , qNat σ ⟫

suc⁺ = ⟪ p , Nsuc ⟫
sucσ = suc⁺ ∘ p

reflSub a      = ⟪ ⟨ a ⟩ , reflId' a ⟫
_⁺Id {a = a} σ = ⟪ σ ⁺ ∘ p , qId a σ ⟫
