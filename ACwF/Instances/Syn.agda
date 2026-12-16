-- | The syntactic model
--
-- This import has to come first as the module is parameterized by a Theory
open import ACwF.Models using (Theory; HasId; HasEq)

module ACwF.Instances.Syn (t : Theory) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category

open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)

open import ACwF.Base
open import ACwF.Unit
open import ACwF.Pi
open import ACwF.Sigma
open import ACwF.Empty
open import ACwF.Bool
open import ACwF.Nat
open import ACwF.Eq
open import ACwF.Id
open import ACwF.Models

open import Syntax.Base t

-- The category of contexts and substitutions
SynCat : Category ℓ-zero ℓ-zero
SynCat .Category.ob              = Con
SynCat .Category.Hom[_,_] Δ Γ    = Subst Δ Γ
SynCat .Category.id              = id
SynCat .Category._⋆_ σ' σ        = σ ∘ σ'
SynCat .Category.⋆IdL σ          = idr σ
SynCat .Category.⋆IdR σ          = idl σ
SynCat .Category.⋆Assoc σ'' σ' σ = sym (assoc σ σ' σ'')
SynCat .Category.isSetHom        = isSetSubst

open Algebraic SynCat

private
  variable
    Γ Δ Θ : Con

  -- The paths of types that the two computation rules for the variable lie
  -- over. (The syntax states them over any path.)
  [p][⁺]Ty : {A : Ty Γ} (B : Ty Γ) (σ : Subst Δ Γ)
           → B [ p {A = A} ]Ty [ σ ⁺ ]Ty ≡ B [ σ ]Ty [ p ]Ty
  [p][⁺]Ty B σ = sym ([][]Ty B (σ ⁺) p) ∙ cong (B [_]Ty) (p∘⁺ σ) ∙ [][]Ty B p σ

  [p][⟨⟩]Ty : {A : Ty Γ} (B : Ty Γ) (a : Tm Γ A) → B [ p ]Ty [ ⟨ a ⟩ ]Ty ≡ B
  [p][⟨⟩]Ty B a = sym ([][]Ty B ⟨ a ⟩ p) ∙ cong (B [_]Ty) (p∘⟨⟩≡id a) ∙ [id]Ty B

  -- | Pairing is weakening followed by instantiation

  p∘⟪⟫ : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty)) → p ∘ ⟪ σ , a ⟫ ≡ σ
  p∘⟪⟫ σ a =
    p ∘ ⟪ σ , a ⟫       ≡⟨ cong (p ∘_) (⟪⟫≡⁺∘⟨⟩ σ a) ⟩
    p ∘ (σ ⁺ ∘ ⟨ a ⟩)   ≡⟨ sym (assoc p (σ ⁺) ⟨ a ⟩) ⟩
    (p ∘ σ ⁺) ∘ ⟨ a ⟩   ≡⟨ cong (_∘ ⟨ a ⟩) (p∘⁺ σ) ⟩
    (σ ∘ p) ∘ ⟨ a ⟩     ≡⟨ assoc σ p ⟨ a ⟩ ⟩
    σ ∘ (p ∘ ⟨ a ⟩)     ≡⟨ cong (σ ∘_) (p∘⟨⟩≡id a) ⟩
    σ ∘ id              ≡⟨ idr σ ⟩
    σ                   ∎

  q[⟪⟫] : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty))
          → Σ[ e ∈ A [ p ]Ty [ ⟪ σ , a ⟫ ]Ty ≡ A [ σ ]Ty ]
              PathP (λ i → Tm Δ (e i)) (q [ ⟪ σ , a ⟫ ]Tm) a
  q[⟪⟫] {Δ = Δ} {A = A} σ a =
    _ , compPathP' {B = Tm Δ} (λ i → q [ ⟪⟫≡⁺∘⟨⟩ σ a i ]Tm)
       (compPathP' {B = Tm Δ} ([][]Tm q ⟨ a ⟩ (σ ⁺))
       (compPathP' {B = Tm Δ} (congP (λ _ t → t [ ⟨ a ⟩ ]Tm) (q[⁺]Tm σ ([p][⁺]Ty A σ)))
                              (q[⟨⟩]Tm a ([p][⟨⟩]Ty (A [ σ ]Ty) a))))

  ⟪⟫∘S : {A : Ty Γ} (σ' : Subst Θ Δ) (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty))
          {a' : Tm Θ (A [ σ ∘ σ' ]Ty)}
        → Σ[ e ∈ A [ σ ∘ σ' ]Ty ≡ A [ σ ]Ty [ σ' ]Ty ] PathP (λ i → Tm Θ (e i)) a' (a [ σ' ]Tm)
        → ⟪ σ , a ⟫ ∘ σ' ≡ ⟪ σ ∘ σ' , a' ⟫
  ⟪⟫∘S {Θ = Θ} {A = A} σ' σ a {a'} (e , pa') =
    ⟪ σ , a ⟫ ∘ σ'                  ≡⟨ cong (_∘ σ') (⟪⟫≡⁺∘⟨⟩ σ a) ⟩
    (σ ⁺ ∘ ⟨ a ⟩) ∘ σ'              ≡⟨ assoc (σ ⁺) ⟨ a ⟩ σ' ⟩
    σ ⁺ ∘ (⟨ a ⟩ ∘ σ')              ≡⟨ cong (σ ⁺ ∘_) (⟨⟩∘ a σ') ⟩
    σ ⁺ ∘ (σ' ⁺ ∘ ⟨ a [ σ' ]Tm ⟩)   ≡⟨ sym (assoc (σ ⁺) (σ' ⁺) ⟨ a [ σ' ]Tm ⟩) ⟩
    (σ ⁺ ∘ σ' ⁺) ∘ ⟨ a [ σ' ]Tm ⟩   ≡⟨ (λ i → ∘⁺ σ' σ (~ i) ∘ ⟨ pa (~ i) ⟩) ⟩
    (σ ∘ σ') ⁺ ∘ ⟨ a' ⟩             ≡⟨ sym (⟪⟫≡⁺∘⟨⟩ (σ ∘ σ') a') ⟩
    ⟪ σ ∘ σ' , a' ⟫                 ∎
    where
      -- types form a set, so `pa'` also lies over the path `∘⁺` does
      pa : PathP (λ i → Tm Θ ([][]Ty A σ' σ i)) a' (a [ σ' ]Tm)
      pa = subst (λ r → PathP (λ i → Tm Θ (r i)) a' (a [ σ' ]Tm)) (isSetTy _ _ e _) pa'

-- The syntactic model
SynCwF : CwF ℓ-zero ℓ-zero
SynCwF .CwF.⟨⟩ .fst           = ε
SynCwF .CwF.⟨⟩ .snd Γ .fst    = !
SynCwF .CwF.⟨⟩ .snd Γ .snd σ  = sym (!η σ)
SynCwF .CwF.Ty                = Ty
SynCwF .CwF.isSetTy Γ         = isSetTy
SynCwF .CwF._[_]Ty            = _[_]Ty
SynCwF .CwF.[id]Ty            = [id]Ty
SynCwF .CwF.[][]Ty            = [][]Ty
SynCwF .CwF.Tm                = Tm
SynCwF .CwF.isSetTm Γ A       = isSetTm
SynCwF .CwF._[_]Tm            = _[_]Tm
SynCwF .CwF.[id]Tm a          = [id]Ty _ , [id]Tm a
SynCwF .CwF.[][]Tm a σ' σ     = [][]Ty _ σ' σ , [][]Tm a σ' σ
SynCwF .CwF._▹_               = _▹_
SynCwF .CwF.p                 = p
SynCwF .CwF.q                 = q
SynCwF .CwF._⁺                = _⁺
SynCwF .CwF.⟨_⟩               = ⟨_⟩
SynCwF .CwF.⟨⟩∘               = ⟨⟩∘
SynCwF .CwF.p⁺∘⟨q⟩≡id         = p⁺∘⟨q⟩≡id
SynCwF .CwF.∘⁺                = ∘⁺
SynCwF .CwF.id⁺               = id⁺
SynCwF .CwF.p∘⁺               = p∘⁺
SynCwF .CwF.q[⁺]Tm σ          = [p][⁺]Ty _ σ , q[⁺]Tm σ ([p][⁺]Ty _ σ)
SynCwF .CwF.p∘⟨⟩≡id           = p∘⟨⟩≡id
SynCwF .CwF.q[⟨⟩]Tm a         = [p][⟨⟩]Ty _ a , q[⟨⟩]Tm a ([p][⟨⟩]Ty _ a)
SynCwF .CwF.⟪_,_⟫             = ⟪_,_⟫
SynCwF .CwF.p⟪⟫               = p∘⟪⟫
SynCwF .CwF.q⟪⟫               = q[⟪⟫]
SynCwF .CwF.⟪⟫∘               = ⟪⟫∘S
SynCwF .CwF.⟪p,q⟫ A           = ⟪⟫≡⁺∘⟨⟩ p q ∙ p⁺∘⟨q⟩≡id

-- The type formers

SynUnit : Unit-Structure SynCwF
SynUnit .Unit-Structure.UnitTy               = UnitTy
SynUnit .Unit-Structure.Unit[]Ty             = Unit[]Ty
SynUnit .Unit-Structure.UnitTmIso .Iso.fun _ = tt
SynUnit .Unit-Structure.UnitTmIso .Iso.inv _ = unit
SynUnit .Unit-Structure.UnitTmIso .Iso.sec _ = refl
SynUnit .Unit-Structure.UnitTmIso .Iso.ret t = sym (Unitη t)
SynUnit .Unit-Structure.unit[]Tm σ           = Unit[]Ty σ , unit[]Tm σ (Unit[]Ty σ)

SynΠ : Π-Structure SynCwF
SynΠ .Π-Structure.ΠTy        = ΠTy
SynΠ .Π-Structure.Π[]Ty      = Π[]Ty
SynΠ .Π-Structure.ΠTmIso A B = iso app lam Πβ Πη
SynΠ .Π-Structure.lam[]Tm {A = A} {B} f σ =
  Π[]Ty A B σ , lam[]Tm f σ (Π[]Ty A B σ)

Syn⊥ : ⊥-Structure SynCwF
Syn⊥ .⊥-Structure.⊥Ty        = ⊥Ty
Syn⊥ .⊥-Structure.⊥[]Ty      = ⊥[]Ty
Syn⊥ .⊥-Structure.q⊥         = q⊥
Syn⊥ .⊥-Structure.q⊥≡q σ     =
  ⊥[]Ty (σ ∘ p) ∙ sym (⊥[]Ty p) , q⊥≡q σ (⊥[]Ty (σ ∘ p) ∙ sym (⊥[]Ty p))
Syn⊥ .⊥-Structure.⊥-elim     = ⊥-elim
Syn⊥ .⊥-Structure.⊥-elim[]Tm = ⊥-elim[]Tm

SynBool : Bool-Structure SynCwF
SynBool .Bool-Structure.BoolTy       = BoolTy
SynBool .Bool-Structure.Bool[]Ty     = Bool[]Ty
SynBool .Bool-Structure.Btrue        = Btrue
SynBool .Bool-Structure.Bfalse       = Bfalse
SynBool .Bool-Structure.Btrue[]Tm σ  = Bool[]Ty σ , Btrue[]Tm σ (Bool[]Ty σ)
SynBool .Bool-Structure.Bfalse[]Tm σ = Bool[]Ty σ , Bfalse[]Tm σ (Bool[]Ty σ)
SynBool .Bool-Structure.qBool        = qBool
SynBool .Bool-Structure.qBool≡q σ    =
  Bool[]Ty (σ ∘ p) ∙ sym (Bool[]Ty p) , qBool≡q σ (Bool[]Ty (σ ∘ p) ∙ sym (Bool[]Ty p))
SynBool .Bool-Structure.Bool-elim A tf  = Bool-elim A (tf .fst) (tf .snd)
SynBool .Bool-Structure.Bool-elimβ A tf =
  ΣPathP (Bool-elimβ-t A (tf .fst) (tf .snd) , Bool-elimβ-f A (tf .fst) (tf .snd))
SynBool .Bool-Structure.Bool-elim[]Tm A tf σ (et , pt) (ef , pf) =
  Bool-elim[]Tm A (tf .fst) (tf .snd) σ et pt ef pf

SynNat : Nat-Structure SynCwF
SynNat .Nat-Structure.NatTy       = NatTy
SynNat .Nat-Structure.Nat[]Ty     = Nat[]Ty
SynNat .Nat-Structure.Nzero       = Nzero
SynNat .Nat-Structure.Nzero[]Tm σ = Nat[]Ty σ , Nzero[]Tm σ (Nat[]Ty σ)
SynNat .Nat-Structure.qNat        = qNat
SynNat .Nat-Structure.qNat≡q σ    =
  Nat[]Ty (σ ∘ p) ∙ sym (Nat[]Ty p) , qNat≡q σ (Nat[]Ty (σ ∘ p) ∙ sym (Nat[]Ty p))
SynNat .Nat-Structure.Nsuc        = Nsuc
SynNat .Nat-Structure.Nsuc[]Tm σ  = e , Nsuc[]Tm σ e
  where
    e : NatTy [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy [ p ]Ty
    e = cong (_[ σ ⁺Nat ]Ty) (Nat[]Ty p) ∙ Nat[]Ty _ ∙ sym (Nat[]Ty p)
SynNat .Nat-Structure.Nat-elim    = Nat-elim
SynNat .Nat-Structure.Nat-elimβ-z = Nat-elimβ-z
SynNat .Nat-Structure.Nat-elimβ-s A Az As n = e , Nat-elimβ-s A Az As n e
  where
    -- the pairing of `n` with the result of the recursive call
    pr = ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫

    e : A [ sucσ ]Ty [ pr ]Ty ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty
    e = sym ([][]Ty A pr (sucσ))
      ∙ cong (A [_]Ty) (assoc suc⁺ p pr ∙ cong (suc⁺ ∘_) (p∘⟪⟫ ⟨ n ⟩ _))
SynNat .Nat-Structure.Nat-elim[]Tm A Az As σ (ez , pz) (es , ps) =
  Nat-elim[]Tm A Az As σ ez pz es ps

SynΣ : Σ-Structure SynCwF
SynΣ .Σ-Structure.ΣTy        = ΣTy
SynΣ .Σ-Structure.Σ[]Ty      = Σ[]Ty
SynΣ .Σ-Structure.ΣTmIso A B =
  iso (λ t → π₁ t , π₂ t) (λ ab → pair (ab .fst) (ab .snd))
      (λ ab → ΣPathP (Σβ₁ (ab .fst) (ab .snd) , Σβ₂ (ab .fst) (ab .snd))) Ση
SynΣ .Σ-Structure.pair[]Tm {A = A} {B} a b σ (eb , pb) =
  Σ[]Ty A B σ , pair[]Tm a b σ eb pb (Σ[]Ty A B σ)

-- Equality types

private
  module S = CwF SynCwF

-- The proof of an equality type from an equality is reflexivity,
-- transported. It is opaque, with the equation that says so: the transport
-- is in a family of terms of the syntax, and nothing should compute with it.
opaque
  eqIntroS : (w : HasEq t) {A : Ty Γ} {a b : Tm Γ A} → a ≡ b → Tm Γ (EqTy w A a b)
  eqIntroS {Γ = Γ} w {A} {a} e = subst (λ b → Tm Γ (EqTy w A a b)) e (reflEq a)

  eqIntroS≡ : (w : HasEq t) {A : Ty Γ} {a b : Tm Γ A} (e : a ≡ b)
            → eqIntroS w e S.≡Tm reflEq {w = w} a
  eqIntroS≡ w {A = A} {a} e = S.subst≡Tm (cong (EqTy w A a) e) (reflEq a)

  eqIntroS-reflect : (w : HasEq t) {A : Ty Γ} {a b : Tm Γ A} (x : Tm Γ (EqTy w A a b))
                   → eqIntroS w (reflect x) ≡ x
  eqIntroS-reflect w x = fromPathP (Eqη x)

SynEq : HasEq t → Eq-Structure SynCwF
SynEq w .Eq-Structure.EqTy   = EqTy w
SynEq w .Eq-Structure.Eq[]Ty = Eq[]Ty w
SynEq w .Eq-Structure.EqTmIso A a b =
  iso reflect (eqIntroS w) (λ e → isSetTm _ _ _ _) (eqIntroS-reflect w)
SynEq w .Eq-Structure.eqIntro[]Tm {A = A} {a} {b} e σ =
        S.cong[]Tm (eqIntroS≡ w e) refl
  S.∙Tm (Eq[]Ty w A a a σ , reflEq[]Tm a σ (Eq[]Ty w A a a σ))
  S.∙Tm S.symTm (eqIntroS≡ w (cong (_[ σ ]Tm) e))

-- Identity types

private
  -- identity types of equal things
  Id≡ : (w : HasId t) {A A' : Ty Γ} {a b : Tm Γ A} {a' b' : Tm Γ A'}
        (T : A ≡ A') → a S.≡Tm a' → b S.≡Tm b' → IdTy w A a b ≡ IdTy w A' a' b'
  Id≡ w T x y i = IdTy w (T i) (S.≡Tm→PathP x T i) (S.≡Tm→PathP y T i)

SynId : HasId t → Id-Structure SynCwF
SynId w .Id-Structure.IdTy   = IdTy w
SynId w .Id-Structure.Id[]Ty = Id[]Ty w
SynId w .Id-Structure.reflId = reflId
SynId w .Id-Structure.reflId[]Tm {A = A} a σ = Id[]Ty w A a a σ , reflId[]Tm a σ (Id[]Ty w A a a σ)
SynId w .Id-Structure.reflId' = reflId'
SynId w .Id-Structure.reflId≡reflId' {A = A} a = e , reflId≡reflId' a e
  where
    e : IdTy w A a a ≡ IdFrom w a [ ⟨ a ⟩ ]Ty
    e = sym ( Id[]Ty w (A [ p ]Ty) (a [ p ]Tm) q ⟨ a ⟩
            ∙ Id≡ w ([p][⟨⟩]Ty A a) (S.[p][⟨⟩]Tm a a) (S.q[⟨⟩]Tm a))
SynId w .Id-Structure.qId = qId
SynId w .Id-Structure.qId≡q {A = A} a σ = e , qId≡q a σ e
  where
    T : A [ p ]Ty [ σ ⁺ ∘ p ]Ty ≡ A [ σ ]Ty [ p ]Ty [ p ]Ty
    T = [][]Ty (A [ p ]Ty) p (σ ⁺)
      ∙ cong (_[ p {A = IdFrom w (a [ σ ]Tm)} ]Ty) ([p][⁺]Ty A σ)

    e : IdFrom w a [ σ ⁺ ∘ p ]Ty
      ≡ IdFrom w (a [ σ ]Tm) [ p ]Ty
    e = Id[]Ty w (A [ p ]Ty) (a [ p ]Tm) q (σ ⁺ ∘ p)
      ∙ Id≡ w T (S.[][]Tm (a [ p ]Tm) p (σ ⁺) S.∙Tm S.cong[]Tm (S.[p][⁺]Tm a σ) refl)
                (S.[][]Tm q p (σ ⁺) S.∙Tm S.cong[]Tm (S.q[⁺]Tm σ) refl)
      ∙ sym (Id[]Ty w (A [ σ ]Ty [ p ]Ty) (a [ σ ]Tm [ p ]Tm) q p)
SynId w .Id-Structure.Id-elim  = Id-elim
SynId w .Id-Structure.Id-elimβ = Id-elimβ
SynId w .Id-Structure.Id-elim[]Tm a P d σ (ed , pd) = Id-elim[]Tm a P d σ ed pd

-- The syntactic model

Syn : Model SynCat t ℓ-zero ℓ-zero
Syn .Model.cwf   = SynCwF
Syn .Model.Units = SynUnit
Syn .Model.Πs    = SynΠ
Syn .Model.⊥s    = Syn⊥
Syn .Model.Bools = SynBool
Syn .Model.Nats  = SynNat
Syn .Model.Σs    = SynΣ
Syn .Model.Eqs   = SynEq
Syn .Model.Ids   = SynId
