-- Equality types (with reflection) give identity types
module ACwF.EqToId where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Eq
open import ACwF.Id

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} {cwf : Algebraic.CwF C ℓTy ℓTm}
         (E : Eq-Structure cwf) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_ ; id ; ⋆Assoc ; ⋆IdL ; ⋆IdR)
  open Eq-Structure E

  -- Everything is defined before the record, as its fields may not refer to
  -- each other while it is being defined.
  private
    variable
      Δ Γ : Ctx

    -- | Generalities on equality types

    isPropTmEq : {A : Ty Γ} {a b : Tm Γ A} → isProp (Tm Γ (EqTy A a b))
    isPropTmEq {Γ = Γ} {A} {a} {b} =
      isOfHLevelRetractFromIso 1 (EqTmIso A a b) (isSetTm Γ A a b)

    -- any two terms whose types are equality types of the same things are equal
    EqTm-irr : {T T' A : Ty Γ} {a b : Tm Γ A}
               (e : T ≡ EqTy A a b) (e' : T' ≡ EqTy A a b) (t : Tm Γ T) (t' : Tm Γ T')
             → t ≡Tm t'
    EqTm-irr e e' t t' =
      symTm (subst≡Tm e t) ∙Tm ≡→≡Tm (isPropTmEq _ _) ∙Tm subst≡Tm e' t'

    EqTy-cong : {A A' : Ty Γ} {a b : Tm Γ A} {a' b' : Tm Γ A'}
              → a ≡Tm a' → b ≡Tm b' → EqTy A a b ≡ EqTy A' a' b'
    EqTy-cong (e , h) k i = EqTy (e i) (h i) (≡Tm→PathP k e i)

    -- | The data of the identity types

    -- the type of equalities with a free endpoint
    EqFrom : {A : Ty Γ} (a : Tm Γ A) → Ty (Γ ▹ A)
    EqFrom {A = A} a = EqTy (A [ p ]Ty) (a [ p ]Tm) q

    -- the context of the motive
    IdCtx' : (A : Ty Γ) (a : Tm Γ A) → Ctx
    IdCtx' {Γ} A a = Γ ▹ A ▹ EqFrom a

    rfl : {A : Ty Γ} (a : Tm Γ A) → Tm Γ (EqTy A a a)
    rfl a = eqIntro refl

    -- There is no strict choice for the Forded fields in an arbitrary CwF, so
    -- they are transported.  The transports are opaque, and only used through
    -- their equations: unfolding them makes type checking very slow.

    rfl'Ty : {A : Ty Γ} (a : Tm Γ A)
           → EqFrom a [ ⟨ a ⟩ ]Ty ≡ EqTy A a a
    rfl'Ty a = Eq[]Ty _ _ _ ⟨ a ⟩ ∙ EqTy-cong ([p][⟨⟩]Tm a a) (q[⟨⟩]Tm a)

    opaque
      rfl' : {A : Ty Γ} (a : Tm Γ A) → Tm Γ (EqFrom a [ ⟨ a ⟩ ]Ty)
      rfl' {Γ = Γ} a = subst (Tm Γ) (sym (rfl'Ty a)) (rfl a)

      rfl≡rfl' : {A : Ty Γ} (a : Tm Γ A) → rfl a ≡Tm rfl' a
      rfl≡rfl' a = symTm (subst≡Tm (sym (rfl'Ty a)) (rfl a))

    rflSub : {A : Ty Γ} (a : Tm Γ A) → Γ ⟶ IdCtx' A a
    rflSub a = ⟪ ⟨ a ⟩ , rfl' a ⟫

    qIdTy : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
          → EqFrom (a [ σ ]Tm) [ p ]Ty ≡ EqFrom a [ σ ⁺ ∘ p {A = EqFrom (a [ σ ]Tm)} ]Ty
    qIdTy a σ =
      cong (_[ p {A = EqFrom (a [ σ ]Tm)} ]Ty)
           (sym (Eq[]Ty _ _ _ (σ ⁺) ∙ EqTy-cong ([p][⁺]Tm a σ) (q[⁺]Tm σ)))
      ∙ sym ([][]Ty (EqFrom a) p (σ ⁺))

    opaque
      qId' : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
           → Tm (IdCtx' (A [ σ ]Ty) (a [ σ ]Tm)) (EqFrom a [ σ ⁺ ∘ p ]Ty)
      qId' a σ = subst (Tm _) (qIdTy a σ) q

      qId'≡q : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ) → qId' a σ ≡Tm q
      qId'≡q a σ = subst≡Tm (qIdTy a σ) q

    wkId : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ) → IdCtx' (A [ σ ]Ty) (a [ σ ]Tm) ⟶ IdCtx' A a
    wkId a σ = ⟪ σ ⁺ ∘ p , qId' a σ ⟫

    -- | The eliminator

    module _ {A : Ty Γ} (a : Tm Γ A) where

      private
        E' : Ty (Γ ▹ A)
        E' = EqFrom a

      -- reflection on the last variable: the two endpoints agree
      endpoints : a [ p ]Tm [ p {A = E'} ]Tm ≡ q [ p {A = E'} ]Tm
      endpoints = eqElim (subst (Tm _) (Eq[]Ty _ _ _ p) q)

      ⟨⟩∘pp : ⟨ a ⟩ ∘ (p ∘ p) ≡ p {A = E'}
      ⟨⟩∘pp =
        ⟪⟫-ext (⋆Assoc (p ∘ p) ⟨ a ⟩ p ∙ cong (_∘ (p ∘ p)) (p∘⟨⟩≡id a) ∙ ⋆IdR (p ∘ p))
               ( [][]Tm q (p ∘ p) ⟨ a ⟩
               ∙Tm cong[]Tm (q[⟨⟩]Tm a) refl
               ∙Tm [][]Tm a p p
               ∙Tm ≡→≡Tm endpoints)

      -- ... so the whole context is determined by its first part
      rflSub∘pp : rflSub a ∘ (p ∘ p) ≡ id
      rflSub∘pp = ⟪⟫-ext (e ∙ sym (⋆IdL p)) (EqTm-irr T T' _ _)
        where
          e : p ∘ (rflSub a ∘ (p ∘ p)) ≡ p
          e = ⋆Assoc (p ∘ p) (rflSub a) p ∙ cong (_∘ (p ∘ p)) (p⟪⟫ ⟨ a ⟩ (rfl' a)) ∙ ⟨⟩∘pp

          T : E' [ p ]Ty [ rflSub a ∘ (p ∘ p) ]Ty
            ≡ EqTy (A [ p ]Ty [ p ]Ty) (a [ p ]Tm [ p ]Tm) (q [ p ]Tm)
          T = sym ([][]Ty E' _ p) ∙ cong (E' [_]Ty) e ∙ Eq[]Ty _ _ _ p

          T' : E' [ p ]Ty [ id ]Ty
             ≡ EqTy (A [ p ]Ty [ p ]Ty) (a [ p ]Tm [ p ]Tm) (q [ p ]Tm)
          T' = [id]Ty _ ∙ Eq[]Ty _ _ _ p

      pp∘rflSub : (p ∘ p) ∘ rflSub a ≡ id
      pp∘rflSub = sym (⋆Assoc (rflSub a) p p) ∙ cong (p ∘_) (p⟪⟫ ⟨ a ⟩ (rfl' a)) ∙ p∘⟨⟩≡id a

      module _ (P : Ty (IdCtx' A a)) (d : Tm Γ (P [ rflSub a ]Ty)) where

        elimTy : P [ rflSub a ]Ty [ p ∘ p ]Ty ≡ P
        elimTy = sym ([][]Ty P (p ∘ p) (rflSub a)) ∙ cong (P [_]Ty) rflSub∘pp ∙ [id]Ty P

        opaque
          -- the method, weakened and retyped
          elim : Tm (IdCtx' A a) P
          elim = subst (Tm _) elimTy (d [ p ∘ p ]Tm)

          elim≡ : elim ≡Tm d [ p ∘ p ]Tm
          elim≡ = subst≡Tm elimTy (d [ p ∘ p ]Tm)

        elimβ : elim [ rflSub a ]Tm ≡ d
        elimβ = ≡Tm→≡ ( cong[]Tm elim≡ refl
                      ∙Tm symTm ([][]Tm d (rflSub a) (p ∘ p))
                      ∙Tm cong[]Tm reflTm pp∘rflSub
                      ∙Tm [id]Tm d)

    elim[] : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx' A a)) (d : Tm Γ (P [ rflSub a ]Ty))
             (σ : Δ ⟶ Γ)
             {d' : Tm Δ (P [ wkId a σ ]Ty [ rflSub (a [ σ ]Tm) ]Ty)}
           → d [ σ ]Tm ≡Tm d'
           → elim a P d [ wkId a σ ]Tm ≡ elim (a [ σ ]Tm) (P [ wkId a σ ]Ty) d'
    elim[] a P d σ {d'} pd =
      ≡Tm→≡ ( cong[]Tm (elim≡ a P d) refl
            ∙Tm symTm ([][]Tm d (wkId a σ) (p ∘ p))
            ∙Tm cong[]Tm reflTm sq
            ∙Tm [][]Tm d (p ∘ p) σ
            ∙Tm cong[]Tm pd refl
            ∙Tm symTm (elim≡ (a [ σ ]Tm) (P [ wkId a σ ]Ty) d'))
      where
        p' = p {A = EqFrom (a [ σ ]Tm)}

        sq : (p ∘ p) ∘ wkId a σ ≡ σ ∘ (p ∘ p)
        sq = sym (⋆Assoc (wkId a σ) p p)
           ∙ cong (p ∘_) (p⟪⟫ (σ ⁺ ∘ p) (qId' a σ))
           ∙ ⋆Assoc p' (σ ⁺) p
           ∙ cong (_∘ p') (p∘⁺ σ)
           ∙ sym (⋆Assoc p' p σ)

  open Id-Structure

  Eq→Id : Id-Structure cwf
  Eq→Id .IdTy               = EqTy
  Eq→Id .Id[]Ty             = Eq[]Ty
  Eq→Id .reflId             = rfl
  Eq→Id .reflId[]Tm a σ     = eqIntro[]Tm refl σ
  Eq→Id .reflId'            = rfl'
  Eq→Id .reflId≡reflId'     = rfl≡rfl'
  Eq→Id .qId                = qId'
  Eq→Id .qId≡q              = qId'≡q
  Eq→Id .Id-elim            = elim
  Eq→Id .Id-elimβ           = elimβ
  Eq→Id .Id-elim[]Tm        = elim[]
