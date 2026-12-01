module ACwF.Id where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Properties using (hasSection)

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_)

  private variable
    Δ Γ : Ctx

  -- weakening a term and instantiating the new variable gives the term back
  [p][⟨⟩]Tm : {A B : Ty Γ} (b : Tm Γ B) (a : Tm Γ A)
            → ---------------------------------------------------------------------
              PathP (λ i → Tm Γ ([p][⟨⟩]Ty B a i)) (b [ p {A = A} ]Tm [ ⟨ a ⟩ ]Tm) b
  [p][⟨⟩]Tm b a =
    reindex (symP ([][]Tm b ⟨ a ⟩ p) ∙Tm (λ i → b [ p∘⟨⟩≡id a i ]Tm) ∙Tm [id]Tm b)

  -- weakening a term commutes with weakening a substitution
  [p][⁺]Tm : {A B : Ty Γ} (b : Tm Γ B) (σ : Δ ⟶ Γ)
           → ---------------------------------------------------------
             PathP (λ i → Tm (Δ ▹ A [ σ ]Ty) ([p][⁺]Ty B σ i))
                   (b [ p {A = A} ]Tm [ σ ⁺ ]Tm) (b [ σ ]Tm [ p ]Tm)
  [p][⁺]Tm b σ =
    reindex (symP ([][]Tm b (σ ⁺) p) ∙Tm (λ i → b [ p∘⁺ σ i ]Tm) ∙Tm [][]Tm b p σ)

  -- | Intensional identity types with based path induction.  For `a : Tm Γ A`:
  --
  --   * `PathCtx A a = Γ ▹ A ▹ IdTy (A [ p ]Ty) (a [ p ]Tm) q` is the context of
  --     a free endpoint and a path to it from `a`;
  --   * `reflSub a : Γ ⟶ PathCtx A a` is its instance at `a` and `reflTm a`;
  --   * elimination (J): precomposition with `reflSub a` has a section
  --     (`hasSectionIdCases`), natural in Γ (`idElimNat`).
  --
  -- A section and not an equivalence: with an η-law the variable `x` and the
  -- weakening of `a`, both terms of `A` over `PathCtx A a` with case `a`,
  -- would be equal, and so would the endpoints of every path (equality
  -- reflection, as in `Eq-Structure`).
  --
  -- Redundant on purpose (Fording): `reflSub` is determined by `p∘reflSub` and
  -- `q[reflSub]`, and `wkPath` by `wkPath≡`.  A model can then supply
  -- substitutions that compute, and no law has a transport in its type.
  record Id-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where
    field
      IdTy : (A : Ty Γ) (a b : Tm Γ A)
           → --------------------------
             Ty Γ

      IdTyNat : (A : Ty Γ) (a b : Tm Γ A) (σ : Δ ⟶ Γ)
              → -------------------------------------------------------------
                IdTy A a b [ σ ]Ty ≡ IdTy (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)

      reflTm : {A : Ty Γ} (a : Tm Γ A)
             → ------------------------
               Tm Γ (IdTy A a a)

      reflTmNat : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                → -----------------------------------------------------
                  PathP (λ i → Tm Δ (IdTyNat A a a σ i))
                        (reflTm a [ σ ]Tm) (reflTm (a [ σ ]Tm))

    -- `IdTy` along a path of types and paths of the endpoints over it
    IdTy≡ : {A A' : Ty Γ} (e : A ≡ A') {a b : Tm Γ A} {a' b' : Tm Γ A'}
          → PathP (λ i → Tm Γ (e i)) a a'
          → PathP (λ i → Tm Γ (e i)) b b'
          → ----------------------------
            IdTy A a b ≡ IdTy A' a' b'
    IdTy≡ e r s i = IdTy (e i) (r i) (s i)

    -- the type of paths from `a` to the variable
    PathTy : (A : Ty Γ) (a : Tm Γ A) → Ty (Γ ▹ A)
    PathTy A a = IdTy (A [ p ]Ty) (a [ p ]Tm) q

    PathCtx : (A : Ty Γ) (a : Tm Γ A) → Ctx
    PathCtx A a = _ ▹ A ▹ PathTy A a

    -- substituting in the type of paths from `a` substitutes in `a`
    PathTyNat : (A : Ty Γ) (a : Tm Γ A) (σ : Δ ⟶ Γ)
              → -----------------------------------------------------
                PathTy A a [ σ ⁺ ]Ty ≡ PathTy (A [ σ ]Ty) (a [ σ ]Tm)
    PathTyNat A a σ =
        IdTyNat (A [ p ]Ty) (a [ p ]Tm) q (σ ⁺)
      ∙ IdTy≡ ([p][⁺]Ty A σ) ([p][⁺]Tm a σ) (q[⁺]Tm σ)

    field
      -- the endpoint `a` and the path `reflTm a`
      reflSub : {A : Ty Γ} (a : Tm Γ A)
              → -----------------------
                Γ ⟶ PathCtx A a

      p∘reflSub : {A : Ty Γ} (a : Tm Γ A)
                → -----------------------
                  p ∘ reflSub a ≡ ⟨ a ⟩

    -- the type of `q [ reflSub a ]Tm` is that of `reflTm a`; `q[reflSub]` lies
    -- over this path
    reflSubTy : (A : Ty Γ) (a : Tm Γ A)
              → -----------------------------------------------
                PathTy A a [ p ]Ty [ reflSub a ]Ty ≡ IdTy A a a
    reflSubTy A a =
        sym ([][]Ty (PathTy A a) (reflSub a) p)
      ∙ cong (PathTy A a [_]Ty) (p∘reflSub a)
      ∙ IdTyNat (A [ p ]Ty) (a [ p ]Tm) q ⟨ a ⟩
      ∙ IdTy≡ ([p][⟨⟩]Ty A a) ([p][⟨⟩]Tm a a) (q[⟨⟩]Tm a)

    field
      q[reflSub] : {A : Ty Γ} (a : Tm Γ A)
                 → -------------------------------------------------------------------
                   PathP (λ i → Tm Γ (reflSubTy A a i)) (q [ reflSub a ]Tm) (reflTm a)

      -- the weakening of σ past the endpoint and the path, retyped along `PathTyNat`
      wkPath : {A : Ty Γ} {a : Tm Γ A} (σ : Δ ⟶ Γ)
             → -------------------------------------------
               PathCtx (A [ σ ]Ty) (a [ σ ]Tm) ⟶ PathCtx A a

      wkPath≡ : {A : Ty Γ} {a : Tm Γ A} (σ : Δ ⟶ Γ)
              → ---------------------------------------------------------------------
                PathP (λ i → Δ ▹ A [ σ ]Ty ▹ PathTyNat A a σ i ⟶ PathCtx A a)
                      ((σ ⁺) ⁺) (wkPath σ)

      reflSubNat : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                 → ----------------------------------------------------
                   reflSub a ∘ σ ≡ wkPath σ ∘ reflSub (a [ σ ]Tm)

    -- | Elimination

    -- the case of a term over a path from `a`: its instance at `reflTm a`
    IdCases : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtx A a))
            → Tm (PathCtx A a) P
            → ------------------------
              Tm Γ (P [ reflSub a ]Ty)
    IdCases A a P t = t [ reflSub a ]Tm

    field
      hasSectionIdCases : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtx A a))
                        → -----------------------------------------------
                          hasSection (IdCases A a P)

    -- | The eliminator (J) with its β-law

    idElim : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtx A a))
           → Tm Γ (P [ reflSub a ]Ty)
           → ------------------------
             Tm (PathCtx A a) P
    idElim A a P = hasSectionIdCases A a P .fst

    idElim-β : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtx A a)) (d : Tm Γ (P [ reflSub a ]Ty))
             → ----------------------------------------------------------------------------
               idElim A a P d [ reflSub a ]Tm ≡ d
    idElim-β A a P = hasSectionIdCases A a P .snd

    -- substituting in the type of a case, by `reflSubNat`
    caseTyNat : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtx A a)) (σ : Δ ⟶ Γ)
              → ---------------------------------------------------------------------
                P [ reflSub a ]Ty [ σ ]Ty ≡ P [ wkPath σ ]Ty [ reflSub (a [ σ ]Tm) ]Ty
    caseTyNat A a P σ =
        sym ([][]Ty P σ (reflSub a))
      ∙ cong (P [_]Ty) (reflSubNat a σ)
      ∙ [][]Ty P (reflSub (a [ σ ]Tm)) (wkPath σ)

    field
      -- Naturality of the eliminator, stated relationally: whenever `d'` is
      -- `d [ σ ]Tm` along `caseTyNat`, eliminating at `d'` is substituting the
      -- eliminator at `d`.  It does not follow from `hasSectionIdCases`, as
      -- sections are not unique.
      idElimNat : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtx A a)) (σ : Δ ⟶ Γ)
                  {d : Tm Γ (P [ reflSub a ]Ty)}
                  {d' : Tm Δ (P [ wkPath σ ]Ty [ reflSub (a [ σ ]Tm) ]Ty)}
                → PathP (λ i → Tm Δ (caseTyNat A a P σ i)) (d [ σ ]Tm) d'
                → ----------------------------------------------------------------
                  idElim A a P d [ wkPath σ ]Tm
                ≡ idElim (A [ σ ]Ty) (a [ σ ]Tm) (P [ wkPath σ ]Ty) d'
