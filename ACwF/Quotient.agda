module ACwF.Quotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Eq

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_ ; ⋆Assoc)

  private variable
    Δ Γ : Ctx

  -- Quotient types.  A relation on `A : Ty Γ` is a type `R` over two
  -- variables of type `A`.
  record Quot-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      QTy : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
          → -----------------------------------------
            Ty Γ

    -- The second variable, retyped for weakening past two variables of type A (Forded)
    field
      q² : {A : Ty Γ} (σ : Δ ⟶ Γ)
         → ------------------------------------------------------------------
           Tm (Δ ▹ A [ σ ]Ty ▹ A [ σ ]Ty [ p ]Ty) (A [ p ]Ty [ σ ⁺ ∘ p ]Ty)

      q²≡q : {A : Ty Γ} (σ : Δ ⟶ Γ)
           → ------------------------
             q² {A = A} σ ≡Tm q

    -- Weakening past two variables of type A
    _⁺² : {A : Ty Γ} (σ : Δ ⟶ Γ)
        → ---------------------------------------------------------
          Δ ▹ A [ σ ]Ty ▹ A [ σ ]Ty [ p ]Ty ⟶ Γ ▹ A ▹ A [ p ]Ty
    σ ⁺² = ⟪ σ ⁺ ∘ p , q² σ ⟫

    field
      Q[]Ty : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (σ : Δ ⟶ Γ)
            → ------------------------------------------------------
              QTy A R [ σ ]Ty ≡ QTy (A [ σ ]Ty) (R [ σ ⁺² ]Ty)

      -- The class of a term
      Qclass : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (a : Tm Γ A)
             → ------------------------------------------------------
               Tm Γ (QTy A R)

      Qclass[]Tm : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                 → -----------------------------------------------------------------
                   Qclass {R = R} a [ σ ]Tm ≡Tm Qclass {R = R [ σ ⁺² ]Ty} (a [ σ ]Tm)

    -- The variable, retyped for weakening into Δ ▹ QTy … (Forded)
    field
      qQ : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (σ : Δ ⟶ Γ)
         → ---------------------------------------------------------------------
           Tm (Δ ▹ QTy (A [ σ ]Ty) (R [ σ ⁺² ]Ty)) (QTy A R [ σ ∘ p ]Ty)

      qQ≡q : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (σ : Δ ⟶ Γ)
           → ----------------------------------------------------
             qQ {R = R} σ ≡Tm q

    -- Weakening into Δ ▹ QTy …
    _⁺Q : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (σ : Δ ⟶ Γ)
        → ------------------------------------------------------------
          Δ ▹ QTy (A [ σ ]Ty) (R [ σ ⁺² ]Ty) ⟶ Γ ▹ QTy A R
    σ ⁺Q = ⟪ σ ∘ p , qQ σ ⟫

    -- The class of the variable, retyped for the substitution `classSub` (Forded)
    field
      qClass : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
             → ---------------------------------------
               Tm (Γ ▹ A) (QTy A R [ p ]Ty)

      qClass≡ : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
              → ----------------------------------------------------------
                qClass A R ≡Tm Qclass {R = R [ p ⁺² ]Ty} q

    -- The class of the variable as a substitution, (γ , a) ↦ (γ , [ a ])
    classSub : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
             → ---------------------------------------
               Γ ▹ A ⟶ Γ ▹ QTy A R
    classSub A R = ⟪ p , qClass A R ⟫

    -- Two variables of type A related by R, and the projections to the first
    -- and to the second
    RelCtx : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) → Ctx
    RelCtx A R = _ ▹ A ▹ A [ p ]Ty ▹ R

    fstVar : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) → RelCtx A R ⟶ Γ ▹ A
    fstVar A R = p {A = A [ p ]Ty} ∘ p {A = R}

    sndVar : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) → RelCtx A R ⟶ Γ ▹ A
    sndVar A R = p {A = A} ⁺ ∘ p {A = R}

    field
      -- Related variables have equal classes
      Qsound : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
             → ----------------------------------------------------
               qClass A R [ fstVar A R ]Tm ≡Tm qClass A R [ sndVar A R ]Tm

    -- `m` respects `R`: its instances at two related variables agree
    respects : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (P : Ty (Γ ▹ QTy A R))
               (m : Tm (Γ ▹ A) (P [ classSub A R ]Ty))
             → --------------------------------------------------------------
               Type (ℓ-max ℓTy ℓTm)
    respects A R P m = m [ fstVar A R ]Tm ≡Tm m [ sndVar A R ]Tm

    field
      Quot-elim : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (P : Ty (Γ ▹ QTy A R))
                  (m : Tm (Γ ▹ A) (P [ classSub A R ]Ty))
                → respects A R P m
                → -------------------------------------------------------------
                  Tm (Γ ▹ QTy A R) P

      Quot-elimβ : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (P : Ty (Γ ▹ QTy A R))
                   (m : Tm (Γ ▹ A) (P [ classSub A R ]Ty)) (r : respects A R P m)
                 → -------------------------------------------------------------
                   Quot-elim A R P m r [ classSub A R ]Tm ≡ m

      Quot-elim[]Tm : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (P : Ty (Γ ▹ QTy A R))
                      (m : Tm (Γ ▹ A) (P [ classSub A R ]Ty)) (r : respects A R P m)
                      (σ : Δ ⟶ Γ)
                      -- the case
                      {m' : Tm (Δ ▹ A [ σ ]Ty)
                               (P [ σ ⁺Q ]Ty [ classSub (A [ σ ]Ty) (R [ σ ⁺² ]Ty) ]Ty)}
                      (pm : m [ σ ⁺ ]Tm ≡Tm m')
                      (r' : respects (A [ σ ]Ty) (R [ σ ⁺² ]Ty) (P [ σ ⁺Q ]Ty) m')
                    → -----------------------------------------------------------------------
                      Quot-elim A R P m r [ σ ⁺Q ]Tm
                      ≡ Quot-elim (A [ σ ]Ty) (R [ σ ⁺² ]Ty) (P [ σ ⁺Q ]Ty) m' r'

    -- | Consequences of the fields

    p∘classSub : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
               → ----------------------------------------
                 p ∘ classSub A R ≡ p
    p∘classSub A R = p⟪⟫ p (qClass A R)

    q[classSub] : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
                → -----------------------------------------------
                  q [ classSub A R ]Tm ≡Tm qClass A R
    q[classSub] A R = q⟪⟫ p (qClass A R)

    -- the two projections of a related pair have the same base
    p∘fstVar≡p∘sndVar : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
                      → ------------------------------------------
                        p ∘ fstVar A R ≡ p ∘ sndVar A R
    p∘fstVar≡p∘sndVar A R =
        ⋆Assoc (p {A = R}) (p {A = A [ p ]Ty}) (p {A = A})
      ∙ cong (_∘ p {A = R}) (sym (p∘⁺ (p {A = A})))
      ∙ sym (⋆Assoc (p {A = R}) (p {A = A} ⁺) (p {A = A}))

    -- the classes of related variables agree, as substitutions
    classSubSound : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
                  → ----------------------------------------------------
                    classSub A R ∘ fstVar A R ≡ classSub A R ∘ sndVar A R
    classSubSound A R = ⟪⟫-ext
      (   ⋆Assoc (fstVar A R) (classSub A R) p
        ∙ cong (_∘ fstVar A R) (p∘classSub A R)
        ∙ p∘fstVar≡p∘sndVar A R
        ∙ cong (_∘ sndVar A R) (sym (p∘classSub A R))
        ∙ sym (⋆Assoc (sndVar A R) (classSub A R) p))
      (   [][]Tm q (fstVar A R) (classSub A R)
      ∙Tm cong[]Tm (q[classSub] A R) refl
      ∙Tm Qsound A R
      ∙Tm symTm (cong[]Tm (q[classSub] A R) refl)
      ∙Tm symTm ([][]Tm q (sndVar A R) (classSub A R)))

    -- the instance of `t` at a class respects `R`
    respects-class : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (P : Ty (Γ ▹ QTy A R))
                     (t : Tm (Γ ▹ QTy A R) P)
                   → -----------------------------------------------------------------
                     respects A R P (t [ classSub A R ]Tm)
    respects-class A R P t =
        symTm ([][]Tm t (fstVar A R) (classSub A R))
      ∙Tm cong[]Tm reflTm (classSubSound A R)
      ∙Tm [][]Tm t (sndVar A R) (classSub A R)

  -- Eta for the eliminator
  record Quot-Strong (Q : Quot-Structure) : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    open Quot-Structure Q

    field
      Quot-elimη : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (P : Ty (Γ ▹ QTy A R))
                   (t : Tm (Γ ▹ QTy A R) P)
                 → -----------------------------------------------------------------
                   Quot-elim A R P (t [ classSub A R ]Tm) (respects-class A R P t) ≡ t

  Quot-Eq+Weak→Strong : Eq-Structure cwf → (Q : Quot-Structure) → Quot-Strong Q
  Quot-Eq+Weak→Strong E Q .Quot-Strong.Quot-elimη A R P t =
    eqElim (Quot-elim A R (EqTy P a' t) m'' r'')
    where
      open Quot-Structure Q
      open Eq-Structure E

      a' : Tm (_ ▹ QTy A R) P
      a' = Quot-elim A R P (t [ classSub A R ]Tm) (respects-class A R P t)

      -- the elimination of the motive "a' equals t" is by reflection on the β-law
      m'' : Tm (_ ▹ A) (EqTy P a' t [ classSub A R ]Ty)
      m'' = subst⁻ (Tm _) (Eq[]Ty P a' t (classSub A R))
                   (eqIntro (Quot-elimβ A R P (t [ classSub A R ]Tm) (respects-class A R P t)))

      -- all terms of an equality type are equal
      isPropTmEq : {B : Ty Γ} {a b : Tm Γ B} → isProp (Tm Γ (EqTy B a b))
      isPropTmEq {Γ = Γ} {B} {a} {b} =
        isOfHLevelRetractFromIso 1 (EqTmIso B a b) (isSetTm Γ B a b)

      isPropTm-EqTy : {T B : Ty Γ} {a b : Tm Γ B} → T ≡ EqTy B a b → isProp (Tm Γ T)
      isPropTm-EqTy {Γ = Γ} e = subst (λ T → isProp (Tm Γ T)) (sym e) isPropTmEq

      isPropTm[][]-EqTy : {B : Ty Γ} {a b : Tm Γ B} {Θ Δ' : Ctx} (σ : Δ' ⟶ Γ) (τ : Θ ⟶ Δ')
                        → isProp (Tm Θ (EqTy B a b [ σ ]Ty [ τ ]Ty))
      isPropTm[][]-EqTy σ τ =
        isPropTm-EqTy (cong (_[ τ ]Ty) (Eq[]Ty _ _ _ σ) ∙ Eq[]Ty _ _ _ τ)

      -- the motive's instances at related variables lie in equal types
      T≡ : EqTy P a' t [ classSub A R ]Ty [ fstVar A R ]Ty
         ≡ EqTy P a' t [ classSub A R ]Ty [ sndVar A R ]Ty
      T≡ = sym ([][]Ty _ (fstVar A R) (classSub A R))
         ∙ cong (EqTy P a' t [_]Ty) (classSubSound A R)
         ∙ [][]Ty _ (sndVar A R) (classSub A R)

      r'' : respects A R (EqTy P a' t) m''
      r'' = T≡ , toPathP (isPropTm[][]-EqTy (classSub A R) (sndVar A R) _ _)
