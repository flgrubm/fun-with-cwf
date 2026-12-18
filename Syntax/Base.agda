-- The syntax of type theory, as a QIIT for the theory t
open import CwF.Models using (TypeFormer ; TypeFormers)

module Syntax.Base (fs : TypeFormers) where

open import Cubical.Foundations.Powerset using (_∈_)

open import Cubical.Foundations.Prelude

open TypeFormer

-- The theory has the type former f
has : TypeFormer → Type
has f = f ∈ fs

infixl 30 _▹_
infixr 9  _∘_
infix  40 _[_]Ty _[_]Tm

data Con   : Type
data Subst : Con → Con → Type
data Ty    : Con → Type
data Tm    : (Γ : Con) → Ty Γ → Type

private
  variable
    Γ Δ Θ Ξ : Con

-- Agda brings the constructors of a mutual family into scope one type at a
-- time, but the constructors of these four types refer to each other in
-- both directions. So the ones that are needed early are first declared under
-- primed names and defined to be the constructors once those exist. The
-- primed names are not meant to be used: they unfold to the real ones.
private
  infixr 9  _∘'_
  infix  40 _[_]Ty' _[_]Tm'

  id'     : Subst Γ Γ
  _∘'_    : (σ : Subst Δ Γ) (σ' : Subst Θ Δ) → Subst Θ Γ
  _[_]Ty' : (A : Ty Γ) (σ : Subst Δ Γ) → Ty Δ
  [id]Ty' : (A : Ty Γ) → A [ id' ]Ty' ≡ A
  [][]Ty' : (A : Ty Γ) (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
          → A [ σ ∘' σ' ]Ty' ≡ A [ σ ]Ty' [ σ' ]Ty'
  _[_]Tm' : {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ) → Tm Δ (A [ σ ]Ty')

-- | Contexts

data Con where
  ε   : Con
  _▹_ : (Γ : Con) (A : Ty Γ) → Con

private
  p' : {A : Ty Γ} → Subst (Γ ▹ A) Γ
  q' : {A : Ty Γ} → Tm (Γ ▹ A) (A [ p' ]Ty')

-- | Substitutions

data Subst where
  -- the category
  id    : Subst Γ Γ
  _∘_   : (σ : Subst Δ Γ) (σ' : Subst Θ Δ) → Subst Θ Γ
  idl   : (σ : Subst Δ Γ) → id ∘ σ ≡ σ
  idr   : (σ : Subst Δ Γ) → σ ∘ id ≡ σ
  assoc : (σ : Subst Δ Γ) (σ' : Subst Θ Δ) (σ'' : Subst Ξ Θ)
        → (σ ∘ σ') ∘ σ'' ≡ σ ∘ (σ' ∘ σ'')
  isSetSubst : isSet (Subst Δ Γ)
  -- the empty context is terminal
  !  : Subst Γ ε
  !η : (σ : Subst Γ ε) → σ ≡ !
  -- context extension, in the single substitution calculus
  p   : {A : Ty Γ} → Subst (Γ ▹ A) Γ
  _⁺  : {A : Ty Γ} (σ : Subst Δ Γ) → Subst (Δ ▹ A [ σ ]Ty') (Γ ▹ A)
  ⟨_⟩ : {A : Ty Γ} (a : Tm Γ A) → Subst Γ (Γ ▹ A)
  ⟨⟩∘ : {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
      → ⟨ a ⟩ ∘ σ ≡ σ ⁺ ∘ ⟨ a [ σ ]Tm' ⟩
  p⁺∘⟨q⟩≡id : {A : Ty Γ} → p' ⁺ ∘ ⟨ q' ⟩ ≡ id {Γ ▹ A}
  ∘⁺  : {A : Ty Γ} (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
      → PathP (λ i → Subst (Θ ▹ [][]Ty' A σ' σ i) (Γ ▹ A)) ((σ ∘' σ') ⁺) (σ ⁺ ∘ σ' ⁺)
  id⁺ : {A : Ty Γ}
      → PathP (λ i → Subst (Γ ▹ [id]Ty' A i) (Γ ▹ A)) (id' ⁺) id
  p∘⁺ : {A : Ty Γ} (σ : Subst Δ Γ) → p {A = A} ∘ σ ⁺ ≡ σ ∘ p
  p∘⟨⟩≡id : {A : Ty Γ} (a : Tm Γ A) → p ∘ ⟨ a ⟩ ≡ id
  -- pairing: weakening followed by instantiation
  ⟪_,_⟫ : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty')) → Subst Δ (Γ ▹ A)
  ⟪⟫≡⁺∘⟨⟩ : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty'))
          → ⟪ σ , a ⟫ ≡ σ ⁺ ∘ ⟨ a ⟩

id'  = id
_∘'_ = _∘_
p'   = p

-- | Types

data Ty where
  _[_]Ty  : (A : Ty Γ) (σ : Subst Δ Γ) → Ty Δ
  [id]Ty  : (A : Ty Γ) → A [ id ]Ty ≡ A
  [][]Ty  : (A : Ty Γ) (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
          → A [ σ ∘ σ' ]Ty ≡ A [ σ ]Ty [ σ' ]Ty
  isSetTy : isSet (Ty Γ)
  -- Π-types
  ΠTy   : has Π-types → (A : Ty Γ) (B : Ty (Γ ▹ A)) → Ty Γ
  Π[]Ty : (w : has Π-types) (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
        → ΠTy w A B [ σ ]Ty ≡ ΠTy w (A [ σ ]Ty') (B [ σ ⁺ ]Ty)
  -- Π-types without η
  Π⁻Ty   : has Π-types-without-η → (A : Ty Γ) (B : Ty (Γ ▹ A)) → Ty Γ
  Π⁻[]Ty : (w : has Π-types-without-η) (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
         → Π⁻Ty w A B [ σ ]Ty ≡ Π⁻Ty w (A [ σ ]Ty') (B [ σ ⁺ ]Ty)
  -- Σ-types
  ΣTy   : has Σ-types → (A : Ty Γ) (B : Ty (Γ ▹ A)) → Ty Γ
  Σ[]Ty : (w : has Σ-types) (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
        → ΣTy w A B [ σ ]Ty ≡ ΣTy w (A [ σ ]Ty') (B [ σ ⁺ ]Ty)
  -- the empty type
  ⊥Ty   : has ⊥-type → Ty Γ
  ⊥[]Ty : (w : has ⊥-type) (σ : Subst Δ Γ) → ⊥Ty w [ σ ]Ty ≡ ⊥Ty w
  -- the unit type
  UnitTy   : has Unit-type → Ty Γ
  Unit[]Ty : (w : has Unit-type) (σ : Subst Δ Γ) → UnitTy w [ σ ]Ty ≡ UnitTy w
  -- the booleans
  BoolTy   : has Bool-type → Ty Γ
  Bool[]Ty : (w : has Bool-type) (σ : Subst Δ Γ) → BoolTy w [ σ ]Ty ≡ BoolTy w
  -- the natural numbers
  NatTy   : has Nat-type → Ty Γ
  Nat[]Ty : (w : has Nat-type) (σ : Subst Δ Γ) → NatTy w [ σ ]Ty ≡ NatTy w
  -- equality types
  EqTy   : has Eq-types → (A : Ty Γ) (a b : Tm Γ A) → Ty Γ
  Eq[]Ty : (w : has Eq-types) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
         → EqTy w A a b [ σ ]Ty ≡ EqTy w (A [ σ ]Ty') (a [ σ ]Tm') (b [ σ ]Tm')
  -- identity types
  IdTy   : has Id-types → (A : Ty Γ) (a b : Tm Γ A) → Ty Γ
  Id[]Ty : (w : has Id-types) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
         → IdTy w A a b [ σ ]Ty ≡ IdTy w (A [ σ ]Ty') (a [ σ ]Tm') (b [ σ ]Tm')


_[_]Ty' = _[_]Ty
[id]Ty' = [id]Ty
[][]Ty' = [][]Ty

-- | Derived notions

-- The substitutions that the rules for the eliminators mention are defined
-- with pairing. They are made of terms, so they can only be defined after
-- those; the terms are stated with them.

infix 30 _⁺⊥ _⁺Bool _⁺Nat _⁺Id

-- weakening into a context extended by the empty, bool or nat
_⁺⊥    : {w : has ⊥-type} (σ : Subst Δ Γ) → Subst (Δ ▹ ⊥Ty w) (Γ ▹ ⊥Ty w)
_⁺Bool : {w : has Bool-type} (σ : Subst Δ Γ) → Subst (Δ ▹ BoolTy w) (Γ ▹ BoolTy w)
_⁺Nat  : {w : has Nat-type} (σ : Subst Δ Γ) → Subst (Δ ▹ NatTy w) (Γ ▹ NatTy w)

-- the substitution (γ , n) ↦ (γ , suc n), and (γ , n , a) ↦ (γ , suc n)
suc⁺ : {w : has Nat-type} → Subst (Γ ▹ NatTy w) (Γ ▹ NatTy w)
sucσ : {w : has Nat-type} {A : Ty (Γ ▹ NatTy w)} → Subst (Γ ▹ NatTy w ▹ A) (Γ ▹ NatTy w)

-- the type of paths from a to the last variable and the context of the motive of the eliminator of identity types
IdFrom : (w : has Id-types) {A : Ty Γ} (a : Tm Γ A) → Ty (Γ ▹ A)
IdFrom w {A} a = IdTy w (A [ p ]Ty) (a [ p ]Tm') q'

IdCtx : (w : has Id-types) (A : Ty Γ) (a : Tm Γ A) → Con
IdCtx {Γ} w A a = Γ ▹ A ▹ IdFrom w a

-- the substitution γ ↦ (γ , a , refl) and weakening into IdCtx
reflSub : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A) → Subst Γ (IdCtx w A a)
_⁺Id    : {w : has Id-types} {A : Ty Γ} {a : Tm Γ A} (σ : Subst Δ Γ)
        → Subst (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm')) (IdCtx w A a)

-- | Terms

data Tm where
  _[_]Tm  : {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ) → Tm Δ (A [ σ ]Ty)
  [id]Tm  : {A : Ty Γ} (a : Tm Γ A)
          → PathP (λ i → Tm Γ ([id]Ty A i)) (a [ id ]Tm) a
  [][]Tm  : {A : Ty Γ} (a : Tm Γ A) (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
          → PathP (λ i → Tm Θ ([][]Ty A σ' σ i)) (a [ σ ∘ σ' ]Tm) (a [ σ ]Tm [ σ' ]Tm)
  isSetTm : {A : Ty Γ} → isSet (Tm Γ A)
  q       : {A : Ty Γ} → Tm (Γ ▹ A) (A [ p ]Ty)
  -- over any path between the types
  q[⁺]Tm  : {A : Ty Γ} (σ : Subst Δ Γ)
            (e : A [ p ]Ty [ σ ⁺ ]Ty ≡ A [ σ ]Ty [ p ]Ty)
          → PathP (λ i → Tm (Δ ▹ A [ σ ]Ty) (e i)) (q [ σ ⁺ ]Tm) q
  q[⟨⟩]Tm : {A : Ty Γ} (a : Tm Γ A)
            (e : A [ p ]Ty [ ⟨ a ⟩ ]Ty ≡ A)
          → PathP (λ i → Tm Γ (e i)) (q [ ⟨ a ⟩ ]Tm) a
  -- Π-types
  lam : {w : has Π-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) → Tm Γ (ΠTy w A B)
  app : {w : has Π-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (ΠTy w A B)) → Tm (Γ ▹ A) B
  Πβ  : {w : has Π-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) → app (lam {w = w} f) ≡ f
  Πη  : {w : has Π-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (ΠTy w A B)) → lam (app F) ≡ F
  lam[]Tm : {w : has Π-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (σ : Subst Δ Γ)
            (e : ΠTy w A B [ σ ]Ty ≡ ΠTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
          → PathP (λ i → Tm Δ (e i)) (lam f [ σ ]Tm) (lam (f [ σ ⁺ ]Tm))
  -- Π-types without η: the substitution law for app⁻ is a constructor, as it
  -- does not follow from the one for lam⁻
  lam⁻ : {w : has Π-types-without-η} {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B)
       → Tm Γ (Π⁻Ty w A B)
  app⁻ : {w : has Π-types-without-η} {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (Π⁻Ty w A B))
       → Tm (Γ ▹ A) B
  Π⁻β  : {w : has Π-types-without-η} {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B)
       → app⁻ (lam⁻ {w = w} f) ≡ f
  lam⁻[]Tm : {w : has Π-types-without-η} {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B)
             (σ : Subst Δ Γ)
             (e : Π⁻Ty w A B [ σ ]Ty ≡ Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
           → PathP (λ i → Tm Δ (e i)) (lam⁻ f [ σ ]Tm) (lam⁻ (f [ σ ⁺ ]Tm))
  app⁻[]Tm : {w : has Π-types-without-η} {A : Ty Γ} {B : Ty (Γ ▹ A)} (F : Tm Γ (Π⁻Ty w A B))
             (σ : Subst Δ Γ) {F' : Tm Δ (Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))}
             (e : Π⁻Ty w A B [ σ ]Ty ≡ Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
             (pF : PathP (λ i → Tm Δ (e i)) (F [ σ ]Tm) F')
           → app⁻ F [ σ ⁺ ]Tm ≡ app⁻ F'
  -- Σ-types
  pair : {w : has Σ-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
       → Tm Γ (ΣTy w A B)
  π₁   : {w : has Σ-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy w A B)) → Tm Γ A
  π₂   : {w : has Σ-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy w A B))
       → Tm Γ (B [ ⟨ π₁ t ⟩ ]Ty)
  Σβ₁  : {w : has Σ-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
       → π₁ (pair {w = w} a b) ≡ a
  Σβ₂  : {w : has Σ-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
       → PathP (λ i → Tm Γ (B [ ⟨ Σβ₁ {w = w} a b i ⟩ ]Ty)) (π₂ (pair a b)) b
  Ση   : {w : has Σ-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy w A B))
       → pair (π₁ t) (π₂ t) ≡ t
  pair[]Tm : {w : has Σ-types} {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
             (σ : Subst Δ Γ)
             {b' : Tm Δ (B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)}
             (eb : B [ ⟨ a ⟩ ]Ty [ σ ]Ty ≡ B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)
             (pb : PathP (λ i → Tm Δ (eb i)) (b [ σ ]Tm) b')
             (e : ΣTy w A B [ σ ]Ty ≡ ΣTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
           → PathP (λ i → Tm Δ (e i)) (pair a b [ σ ]Tm) (pair (a [ σ ]Tm) b')
  -- the empty type: the variable retyped for the weakening `σ ⁺⊥` (Forded),
  -- and the eliminator, stable under that weakening
  q⊥   : {w : has ⊥-type} (σ : Subst Δ Γ) → Tm (Δ ▹ ⊥Ty w) (⊥Ty w [ σ ∘ p ]Ty)
  q⊥≡q : {w : has ⊥-type} (σ : Subst Δ Γ) (e : ⊥Ty w [ σ ∘ p ]Ty ≡ ⊥Ty w [ p ]Ty)
       → PathP (λ i → Tm (Δ ▹ ⊥Ty w) (e i)) (q⊥ σ) q
  ⊥-elim : {w : has ⊥-type} (A : Ty (Γ ▹ ⊥Ty w)) → Tm (Γ ▹ ⊥Ty w) A
  ⊥-elim[]Tm : {w : has ⊥-type} (A : Ty (Γ ▹ ⊥Ty w)) (σ : Subst Δ Γ)
             → ⊥-elim A [ σ ⁺⊥ ]Tm ≡ ⊥-elim (A [ σ ⁺⊥ ]Ty)
  -- the unit type
  unit     : {w : has Unit-type} → Tm Γ (UnitTy w)
  Unitη    : {w : has Unit-type} (t : Tm Γ (UnitTy w)) → t ≡ unit
  unit[]Tm : {w : has Unit-type} (σ : Subst Δ Γ) (e : UnitTy w [ σ ]Ty ≡ UnitTy w)
           → PathP (λ i → Tm Δ (e i)) (unit [ σ ]Tm) unit
  -- the booleans: the two elements, the variable retyped for the weakening
  -- `σ ⁺Bool` (Forded), and the eliminator, stable under that weakening
  Btrue      : {w : has Bool-type} → Tm Γ (BoolTy w)
  Bfalse     : {w : has Bool-type} → Tm Γ (BoolTy w)
  Btrue[]Tm  : {w : has Bool-type} (σ : Subst Δ Γ) (e : BoolTy w [ σ ]Ty ≡ BoolTy w)
             → PathP (λ i → Tm Δ (e i)) (Btrue [ σ ]Tm) Btrue
  Bfalse[]Tm : {w : has Bool-type} (σ : Subst Δ Γ) (e : BoolTy w [ σ ]Ty ≡ BoolTy w)
             → PathP (λ i → Tm Δ (e i)) (Bfalse [ σ ]Tm) Bfalse
  qBool   : {w : has Bool-type} (σ : Subst Δ Γ) → Tm (Δ ▹ BoolTy w) (BoolTy w [ σ ∘ p ]Ty)
  qBool≡q : {w : has Bool-type} (σ : Subst Δ Γ) (e : BoolTy w [ σ ∘ p ]Ty ≡ BoolTy w [ p ]Ty)
          → PathP (λ i → Tm (Δ ▹ BoolTy w) (e i)) (qBool σ) q
  Bool-elim : {w : has Bool-type} (A : Ty (Γ ▹ BoolTy w))
              (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
            → Tm (Γ ▹ BoolTy w) A
  Bool-elimβ-t : {w : has Bool-type} (A : Ty (Γ ▹ BoolTy w))
                 (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
               → Bool-elim A t f [ ⟨ Btrue ⟩ ]Tm ≡ t
  Bool-elimβ-f : {w : has Bool-type} (A : Ty (Γ ▹ BoolTy w))
                 (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
               → Bool-elim A t f [ ⟨ Bfalse ⟩ ]Tm ≡ f
  Bool-elim[]Tm : {w : has Bool-type} (A : Ty (Γ ▹ BoolTy w))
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
  Nzero     : {w : has Nat-type} → Tm Γ (NatTy w)
  Nzero[]Tm : {w : has Nat-type} (σ : Subst Δ Γ) (e : NatTy w [ σ ]Ty ≡ NatTy w)
            → PathP (λ i → Tm Δ (e i)) (Nzero [ σ ]Tm) Nzero
  qNat   : {w : has Nat-type} (σ : Subst Δ Γ) → Tm (Δ ▹ NatTy w) (NatTy w [ σ ∘ p ]Ty)
  qNat≡q : {w : has Nat-type} (σ : Subst Δ Γ) (e : NatTy w [ σ ∘ p ]Ty ≡ NatTy w [ p ]Ty)
         → PathP (λ i → Tm (Δ ▹ NatTy w) (e i)) (qNat σ) q
  Nsuc     : {w : has Nat-type} → Tm (Γ ▹ NatTy w) (NatTy w [ p ]Ty)
  Nsuc[]Tm : {w : has Nat-type} (σ : Subst Δ Γ) (e : NatTy w [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy w [ p ]Ty)
           → PathP (λ i → Tm (Δ ▹ NatTy w) (e i)) (Nsuc [ σ ⁺Nat ]Tm) Nsuc
  Nat-elim : {w : has Nat-type} (A : Ty (Γ ▹ NatTy w))
             (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
             (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
           → Tm (Γ ▹ NatTy w) A
  Nat-elimβ-z : {w : has Nat-type} (A : Ty (Γ ▹ NatTy w))
                (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
              → Nat-elim A Az As [ ⟨ Nzero ⟩ ]Tm ≡ Az
  Nat-elimβ-s : {w : has Nat-type} (A : Ty (Γ ▹ NatTy w))
                (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
                (n : Tm Γ (NatTy w))
                (e : A [ sucσ ]Ty [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Ty
                   ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty)
              → PathP (λ i → Tm Γ (e i))
                      (As [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Tm)
                      (Nat-elim A Az As [ suc⁺ ∘ ⟨ n ⟩ ]Tm)
  Nat-elim[]Tm : {w : has Nat-type} (A : Ty (Γ ▹ NatTy w))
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
               → Nat-elim A Az As [ σ ⁺Nat ]Tm ≡ Nat-elim (A [ σ ⁺Nat ]Ty) Az' As'
  -- equality types: reflexivity, equality reflection, and uniqueness of
  -- equality proofs
  reflEq  : {w : has Eq-types} {A : Ty Γ} (a : Tm Γ A) → Tm Γ (EqTy w A a a)
  reflect : {w : has Eq-types} {A : Ty Γ} {a b : Tm Γ A} (e : Tm Γ (EqTy w A a b)) → a ≡ b
  Eqη     : {w : has Eq-types} {A : Ty Γ} {a b : Tm Γ A} (e : Tm Γ (EqTy w A a b))
          → PathP (λ i → Tm Γ (EqTy w A a (reflect e i))) (reflEq a) e
  reflEq[]Tm : {w : has Eq-types} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
               (e : EqTy w A a a [ σ ]Ty ≡ EqTy w (A [ σ ]Ty) (a [ σ ]Tm) (a [ σ ]Tm))
             → PathP (λ i → Tm Δ (e i)) (reflEq a [ σ ]Tm) (reflEq (a [ σ ]Tm))
  -- identity types: reflexivity, also in the form that `reflSub` needs
  -- (Forded), the variable for the path retyped for the weakening `σ ⁺Id`
  -- (Forded), and the eliminator
  reflId     : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A) → Tm Γ (IdTy w A a a)
  reflId[]Tm : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
               (e : IdTy w A a a [ σ ]Ty ≡ IdTy w (A [ σ ]Ty) (a [ σ ]Tm) (a [ σ ]Tm))
             → PathP (λ i → Tm Δ (e i)) (reflId a [ σ ]Tm) (reflId (a [ σ ]Tm))
  reflId'    : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A)
             → Tm Γ (IdFrom w a [ ⟨ a ⟩ ]Ty)
  reflId≡reflId' : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A)
                   (e : IdTy w A a a ≡ IdFrom w a [ ⟨ a ⟩ ]Ty)
                 → PathP (λ i → Tm Γ (e i)) (reflId a) (reflId' a)
  qId   : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
        → Tm (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm')) (IdFrom w a [ σ ⁺ ∘ p ]Ty)
  qId≡q : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
          (e : IdFrom w a [ σ ⁺ ∘ p ]Ty ≡ IdFrom w (a [ σ ]Tm') [ p ]Ty)
        → PathP (λ i → Tm (IdCtx w (A [ σ ]Ty) (a [ σ ]Tm')) (e i)) (qId a σ) q
  Id-elim  : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A)
             (P : Ty (IdCtx w A a)) (d : Tm Γ (P [ reflSub a ]Ty))
           → Tm (IdCtx w A a) P
  Id-elimβ : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A)
             (P : Ty (IdCtx w A a)) (d : Tm Γ (P [ reflSub a ]Ty))
           → Id-elim a P d [ reflSub a ]Tm ≡ d
  Id-elim[]Tm : {w : has Id-types} {A : Ty Γ} (a : Tm Γ A)
                (P : Ty (IdCtx w A a)) (d : Tm Γ (P [ reflSub a ]Ty))
                (σ : Subst Δ Γ)
                {d' : Tm Δ (P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm') ]Ty)}
                (ed : P [ reflSub a ]Ty [ σ ]Ty ≡ P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm') ]Ty)
                (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
              → Id-elim a P d [ σ ⁺Id ]Tm ≡ Id-elim (a [ σ ]Tm') (P [ σ ⁺Id ]Ty) d'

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
