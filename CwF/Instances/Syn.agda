-- | The syntactic model
--
-- This import has to come first as the module is parameterized by some TypeFormers
open import CwF.Models using (TypeFormers)

module CwF.Instances.Syn (fs : TypeFormers) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category

open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)

open import CwF.Base
open import CwF.Pi
open import CwF.PiWithoutEta
open import CwF.Sigma
open import CwF.Empty
open import CwF.Unit
open import CwF.Bool
open import CwF.Nat
open import CwF.Eq
open import CwF.Id
open import CwF.Models

open import Syntax.Base fs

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

  -- In the model some laws have "a ≡Tm b" as conclusion. In the
  -- syntax this is just path constructor equating the terms stated
  -- over a type path "e" (which ≡Tm hides). So when constructing the
  -- syntactic model we have to prove "e" and give the pair "e , law e".
  -- The two lemmas below give the "e" for q[⁺]Tm and q[⟨⟩]Tm. More
  -- small lemmas like this occur for the structures.
  [p][⁺]Ty : {A : Ty Γ} (B : Ty Γ) (σ : Subst Δ Γ)
           → B [ p {A = A} ]Ty [ σ ⁺ ]Ty ≡ B [ σ ]Ty [ p ]Ty
  [p][⁺]Ty B σ = sym ([][]Ty B (σ ⁺) p) ∙ cong (B [_]Ty) (p∘⁺ σ) ∙ [][]Ty B p σ

  [p][⟨⟩]Ty : {A : Ty Γ} (B : Ty Γ) (a : Tm Γ A) → B [ p ]Ty [ ⟨ a ⟩ ]Ty ≡ B
  [p][⟨⟩]Ty B a = sym ([][]Ty B ⟨ a ⟩ p) ∙ cong (B [_]Ty) (p∘⟨⟩≡id a) ∙ [id]Ty B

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
SynCwF .CwF.⟪⟫≡⁺∘⟨⟩           = ⟪⟫≡⁺∘⟨⟩

-- The type formers

SynΠ : has Π-types → Π-Structure SynCwF
SynΠ w .Π-Structure.ΠTy        = ΠTy w
SynΠ w .Π-Structure.Π[]Ty      = Π[]Ty w
SynΠ w .Π-Structure.ΠTmIso A B = iso app lam Πβ Πη
SynΠ w .Π-Structure.lam[]Tm {A = A} {B} f σ =
  Π[]Ty w A B σ , lam[]Tm f σ (Π[]Ty w A B σ)

SynΠ⁻ : has Π-types-without-η → ΠWithoutEta-Structure SynCwF
SynΠ⁻ w .ΠWithoutEta-Structure.ΠTy   = Π⁻Ty w
SynΠ⁻ w .ΠWithoutEta-Structure.Π[]Ty = Π⁻[]Ty w
SynΠ⁻ w .ΠWithoutEta-Structure.lam   = lam⁻
SynΠ⁻ w .ΠWithoutEta-Structure.app   = app⁻
SynΠ⁻ w .ΠWithoutEta-Structure.Πβ    = Π⁻β
SynΠ⁻ w .ΠWithoutEta-Structure.lam[]Tm {A = A} {B} f σ =
  Π⁻[]Ty w A B σ , lam⁻[]Tm f σ (Π⁻[]Ty w A B σ)
SynΠ⁻ w .ΠWithoutEta-Structure.app[]Tm F σ (e , pF) = app⁻[]Tm F σ e pF

SynΣ : has Σ-types → Σ-Structure SynCwF
SynΣ w .Σ-Structure.ΣTy        = ΣTy w
SynΣ w .Σ-Structure.Σ[]Ty      = Σ[]Ty w
SynΣ w .Σ-Structure.ΣTmIso A B =
  iso (λ t → π₁ t , π₂ t) (λ ab → pair (ab .fst) (ab .snd))
      (λ ab → ΣPathP (Σβ₁ (ab .fst) (ab .snd) , Σβ₂ (ab .fst) (ab .snd))) Ση
SynΣ w .Σ-Structure.pair[]Tm {A = A} {B} a b σ (eb , pb) =
  Σ[]Ty w A B σ , pair[]Tm a b σ eb pb (Σ[]Ty w A B σ)

Syn⊥ : has ⊥-type → ⊥-Structure SynCwF
Syn⊥ w .⊥-Structure.⊥Ty        = ⊥Ty w
Syn⊥ w .⊥-Structure.⊥[]Ty      = ⊥[]Ty w
Syn⊥ w .⊥-Structure.q⊥         = q⊥
Syn⊥ w .⊥-Structure.q⊥≡q σ     =
  ⊥[]Ty w (σ ∘ p) ∙ sym (⊥[]Ty w p) , q⊥≡q σ (⊥[]Ty w (σ ∘ p) ∙ sym (⊥[]Ty w p))
Syn⊥ w .⊥-Structure.⊥-elim     = ⊥-elim
Syn⊥ w .⊥-Structure.⊥-elim[]Tm = ⊥-elim[]Tm

SynUnit : has Unit-type → Unit-Structure SynCwF
SynUnit w .Unit-Structure.UnitTy               = UnitTy w
SynUnit w .Unit-Structure.Unit[]Ty             = Unit[]Ty w
SynUnit w .Unit-Structure.UnitTmIso .Iso.fun _ = tt
SynUnit w .Unit-Structure.UnitTmIso .Iso.inv _ = unit
SynUnit w .Unit-Structure.UnitTmIso .Iso.sec _ = refl
SynUnit w .Unit-Structure.UnitTmIso .Iso.ret t = sym (Unitη t)
SynUnit w .Unit-Structure.unit[]Tm σ           = Unit[]Ty w σ , unit[]Tm σ (Unit[]Ty w σ)

SynBool : has Bool-type → Bool-Structure SynCwF
SynBool w .Bool-Structure.BoolTy       = BoolTy w
SynBool w .Bool-Structure.Bool[]Ty     = Bool[]Ty w
SynBool w .Bool-Structure.Btrue        = Btrue
SynBool w .Bool-Structure.Bfalse       = Bfalse
SynBool w .Bool-Structure.Btrue[]Tm σ  = Bool[]Ty w σ , Btrue[]Tm σ (Bool[]Ty w σ)
SynBool w .Bool-Structure.Bfalse[]Tm σ = Bool[]Ty w σ , Bfalse[]Tm σ (Bool[]Ty w σ)
SynBool w .Bool-Structure.qBool        = qBool
SynBool w .Bool-Structure.qBool≡q σ    =
  Bool[]Ty w (σ ∘ p) ∙ sym (Bool[]Ty w p) , qBool≡q σ (Bool[]Ty w (σ ∘ p) ∙ sym (Bool[]Ty w p))
SynBool w .Bool-Structure.Bool-elim A tf  = Bool-elim A (tf .fst) (tf .snd)
SynBool w .Bool-Structure.Bool-elimβ A tf =
  ΣPathP (Bool-elimβ-t A (tf .fst) (tf .snd) , Bool-elimβ-f A (tf .fst) (tf .snd))
SynBool w .Bool-Structure.Bool-elim[]Tm A tf σ (et , pt) (ef , pf) =
  Bool-elim[]Tm A (tf .fst) (tf .snd) σ et pt ef pf

SynNat : has Nat-type → Nat-Structure SynCwF
SynNat w .Nat-Structure.NatTy       = NatTy w
SynNat w .Nat-Structure.Nat[]Ty     = Nat[]Ty w
SynNat w .Nat-Structure.Nzero       = Nzero
SynNat w .Nat-Structure.Nzero[]Tm σ = Nat[]Ty w σ , Nzero[]Tm σ (Nat[]Ty w σ)
SynNat w .Nat-Structure.qNat        = qNat
SynNat w .Nat-Structure.qNat≡q σ    =
  Nat[]Ty w (σ ∘ p) ∙ sym (Nat[]Ty w p) , qNat≡q σ (Nat[]Ty w (σ ∘ p) ∙ sym (Nat[]Ty w p))
SynNat w .Nat-Structure.Nsuc        = Nsuc
SynNat w .Nat-Structure.Nsuc[]Tm σ  = e , Nsuc[]Tm σ e
  where
    e : NatTy w [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy w [ p ]Ty
    e = cong (_[ σ ⁺Nat ]Ty) (Nat[]Ty w p) ∙ Nat[]Ty w _ ∙ sym (Nat[]Ty w p)
SynNat w .Nat-Structure.Nat-elim    = Nat-elim
SynNat w .Nat-Structure.Nat-elimβ-z = Nat-elimβ-z
SynNat w .Nat-Structure.Nat-elimβ-s A Az As n = e , Nat-elimβ-s A Az As n e
  where
    -- the pairing of `n` with the result of the recursive call
    pr = ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫

    e : A [ sucσ ]Ty [ pr ]Ty ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty
    e = sym ([][]Ty A pr (sucσ))
      ∙ cong (A [_]Ty) (assoc suc⁺ p pr ∙ cong (suc⁺ ∘_) (CwF.p⟪⟫ SynCwF ⟨ n ⟩ _))
SynNat w .Nat-Structure.Nat-elim[]Tm A Az As σ (ez , pz) (es , ps) =
  Nat-elim[]Tm A Az As σ ez pz es ps

-- Equality types

private
  module S = CwF SynCwF

-- The proof of an equality type from an equality is reflexivity, transported.
-- It is opaque, with the equation that says so: the transport is in a
-- family of terms of the syntax, and nothing should compute with it.
opaque
  eqIntroS : (w : has Eq-types) {A : Ty Γ} {a b : Tm Γ A} → a ≡ b → Tm Γ (EqTy w A a b)
  eqIntroS {Γ = Γ} w {A} {a} e = subst (λ b → Tm Γ (EqTy w A a b)) e (reflEq a)

  eqIntroS≡ : (w : has Eq-types) {A : Ty Γ} {a b : Tm Γ A} (e : a ≡ b)
            → eqIntroS w e S.≡Tm reflEq {w = w} a
  eqIntroS≡ w {A = A} {a} e = S.subst≡Tm (cong (EqTy w A a) e) (reflEq a)

  eqIntroS-reflect : (w : has Eq-types) {A : Ty Γ} {a b : Tm Γ A} (x : Tm Γ (EqTy w A a b))
                   → eqIntroS w (reflect x) ≡ x
  eqIntroS-reflect w x = fromPathP (Eqη x)

SynEq : has Eq-types → Eq-Structure SynCwF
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
  Id≡ : (w : has Id-types) {A A' : Ty Γ} {a b : Tm Γ A} {a' b' : Tm Γ A'}
        (T : A ≡ A') → a S.≡Tm a' → b S.≡Tm b' → IdTy w A a b ≡ IdTy w A' a' b'
  Id≡ w T x y i = IdTy w (T i) (S.≡Tm→PathP x T i) (S.≡Tm→PathP y T i)

SynId : has Id-types → Id-Structure SynCwF
SynId w .Id-Structure.IdTy   = IdTy w
SynId w .Id-Structure.Id[]Ty = Id[]Ty w
SynId w .Id-Structure.reflId = reflId
SynId w .Id-Structure.reflId[]Tm {A = A} a σ =
  Id[]Ty w A a a σ , reflId[]Tm a σ (Id[]Ty w A a a σ)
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

Syn : Model SynCat fs ℓ-zero ℓ-zero
Syn .Model.cwf           = SynCwF
Syn .Model.str Π-types   = SynΠ
Syn .Model.str Σ-types   = SynΣ
Syn .Model.str ⊥-type    = Syn⊥
Syn .Model.str Unit-type = SynUnit
Syn .Model.str Bool-type = SynBool
Syn .Model.str Nat-type  = SynNat
Syn .Model.str Eq-types  = SynEq
Syn .Model.str Id-types  = SynId
Syn .Model.str Π-types-without-η = SynΠ⁻
