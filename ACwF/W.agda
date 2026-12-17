module ACwF.W where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Pi

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_)

  private variable
    Δ Γ : Ctx

  -- W-types over a CwF with Π.  For labels `A : Ty Γ` and branching
  -- `B : Ty (Γ ▹ A)`, a node is a label together with its subtree function:
  -- the last two variables of `NodeCtx A B`.
  module _ (Πs : Π-Structure cwf) where

    open Π-Structure Πs

    record W-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

      no-eta-equality

      field
        WTy : (A : Ty Γ) (B : Ty (Γ ▹ A))
            → -----------------------------
              Ty Γ

        W[]Ty : (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Δ ⟶ Γ)
              → -------------------------------------------------
                WTy A B [ σ ]Ty ≡ WTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)

      -- The variable, retyped for weakening into Δ ▹ WTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty) (Forded)
      field
        qW : {A : Ty Γ} {B : Ty (Γ ▹ A)} (σ : Δ ⟶ Γ)
           → -----------------------------------------------------------------
             Tm (Δ ▹ WTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)) (WTy A B [ σ ∘ p ]Ty)

        qW≡q : {A : Ty Γ} {B : Ty (Γ ▹ A)} (σ : Δ ⟶ Γ)
             → ---------------------------------------
               qW {A = A} {B = B} σ ≡Tm q

      -- Weakening into Δ ▹ WTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)
      _⁺W : {A : Ty Γ} {B : Ty (Γ ▹ A)} (σ : Δ ⟶ Γ)
          → ----------------------------------------------------
            Δ ▹ WTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty) ⟶ Γ ▹ WTy A B
      σ ⁺W = ⟪ σ ∘ p , qW σ ⟫

      -- The subtree functions of a node whose label is the last variable
      SubtreesTy : (A : Ty Γ) (B : Ty (Γ ▹ A))
                 → -----------------------------
                   Ty (Γ ▹ A)
      SubtreesTy A B = ΠTy B (WTy A B [ p ∘ p ]Ty)

      -- The context of a node: a label and a subtree function
      NodeCtx : (A : Ty Γ) (B : Ty (Γ ▹ A))
              → -----------------------------
                Ctx
      NodeCtx A B = _ ▹ A ▹ SubtreesTy A B

      -- The subtrees variable, retyped for weakening into NodeCtx (Forded)
      field
        qNode : {A : Ty Γ} {B : Ty (Γ ▹ A)} (σ : Δ ⟶ Γ)
              → ---------------------------------------------------------------------
                Tm (NodeCtx (A [ σ ]Ty) (B [ σ ⁺ ]Ty)) (SubtreesTy A B [ σ ⁺ ∘ p ]Ty)

        qNode≡q : {A : Ty Γ} {B : Ty (Γ ▹ A)} (σ : Δ ⟶ Γ)
                → ------------------------------------------
                  qNode {A = A} {B = B} σ ≡Tm q

      -- Weakening into NodeCtx (A [ σ ]Ty) (B [ σ ⁺ ]Ty)
      _⁺Node : {A : Ty Γ} {B : Ty (Γ ▹ A)} (σ : Δ ⟶ Γ)
             → ---------------------------------------------------
               NodeCtx (A [ σ ]Ty) (B [ σ ⁺ ]Ty) ⟶ NodeCtx A B
      σ ⁺Node = ⟪ σ ⁺ ∘ p , qNode σ ⟫

      field
        -- The constructor, at the node of the last two variables
        Wsup : {A : Ty Γ} {B : Ty (Γ ▹ A)}
             → ------------------------------------------
               Tm (NodeCtx A B) (WTy A B [ p ∘ p ]Ty)

        Wsup[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (σ : Δ ⟶ Γ)
                 → ---------------------------------------------
                   Wsup {A = A} {B = B} [ σ ⁺Node ]Tm ≡Tm Wsup

      -- the substitution (γ , a , f) ↦ (γ , sup a f)
      supSub : {A : Ty Γ} {B : Ty (Γ ▹ A)}
             → ----------------------------
               NodeCtx A B ⟶ Γ ▹ WTy A B
      supSub = ⟪ p ∘ p , Wsup ⟫

      -- The subtrees variable, retyped for application (Forded)
      field
        qSubtrees : {A : Ty Γ} {B : Ty (Γ ▹ A)}
                  → ----------------------------------------------------------------
                    Tm (NodeCtx A B) (ΠTy (B [ p ]Ty) (WTy A B [ p ∘ (p ∘ p) ]Ty))

        qSubtrees≡q : {A : Ty Γ} {B : Ty (Γ ▹ A)}
                    → ------------------------------
                      qSubtrees {A = A} {B = B} ≡Tm q

      -- the substitution (γ , a , f , b) ↦ (γ , f b)
      branchSub : {A : Ty Γ} {B : Ty (Γ ▹ A)}
                → ---------------------------------------
                  NodeCtx A B ▹ B [ p ]Ty ⟶ Γ ▹ WTy A B
      branchSub = ⟪ p ∘ (p ∘ p) , app qSubtrees ⟫

      -- the induction hypotheses at a node: the motive at each branch
      IHTy : {A : Ty Γ} {B : Ty (Γ ▹ A)} (P : Ty (Γ ▹ WTy A B))
           → ---------------------------------------------------
             Ty (NodeCtx A B)
      IHTy {B = B} P = ΠTy (B [ p ]Ty) (P [ branchSub ]Ty)

      -- the induction hypotheses provided by a term of the motive
      ih : {A : Ty Γ} {B : Ty (Γ ▹ A)} {P : Ty (Γ ▹ WTy A B)}
           (s : Tm (Γ ▹ WTy A B) P)
         → -----------------------------------------------------
           Tm (NodeCtx A B) (IHTy P)
      ih s = lam (s [ branchSub ]Tm)

      -- the type of the methods: the motive at a node, given the induction hypotheses
      MethodTy : {A : Ty Γ} {B : Ty (Γ ▹ A)} (P : Ty (Γ ▹ WTy A B))
               → ---------------------------------------------------
                 Ty (NodeCtx A B)
      MethodTy P = ΠTy (IHTy P) (P [ supSub ]Ty [ p ]Ty)

      field
        W-elim : {A : Ty Γ} {B : Ty (Γ ▹ A)} (P : Ty (Γ ▹ WTy A B))
                 (m : Tm (NodeCtx A B) (MethodTy P))
               → -----------------------------------------------------
                 Tm (Γ ▹ WTy A B) P

        W-elimβ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (P : Ty (Γ ▹ WTy A B))
                  (m : Tm (NodeCtx A B) (MethodTy P))
                → ------------------------------------------------------
                  app m [ ⟨ ih (W-elim P m) ⟩ ]Tm ≡Tm W-elim P m [ supSub ]Tm

        W-elim[]Tm : {A : Ty Γ} {B : Ty (Γ ▹ A)} (P : Ty (Γ ▹ WTy A B))
                     (m : Tm (NodeCtx A B) (MethodTy P))
                     (σ : Δ ⟶ Γ)
                     {m' : Tm (NodeCtx (A [ σ ]Ty) (B [ σ ⁺ ]Ty)) (MethodTy (P [ σ ⁺W ]Ty))}
                     (pm : m [ σ ⁺Node ]Tm ≡Tm m')
                   → -----------------------------------------------------------------------
                     W-elim P m [ σ ⁺W ]Tm ≡ W-elim (P [ σ ⁺W ]Ty) m'

    record W-Strong (W : W-Structure) : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

      no-eta-equality

      open W-Structure W

      field
        W-elimη : {A : Ty Γ} {B : Ty (Γ ▹ A)} (P : Ty (Γ ▹ WTy A B))
                  (m : Tm (NodeCtx A B) (MethodTy P))
                  (s : Tm (Γ ▹ WTy A B) P)
                → app m [ ⟨ ih s ⟩ ]Tm ≡Tm s [ supSub ]Tm
                → -------------------------------------------
                  W-elim P m ≡ s
