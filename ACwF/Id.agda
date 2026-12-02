module ACwF.Id where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_)

  private variable
    Δ Γ : Ctx

  -- | Intensional identity types with based path induction.  For `a : Tm Γ A`:
  --
  --   * `IdCtx A a = Γ ▹ A ▹ IdTy (A [ p ]Ty) (a [ p ]Tm) q` is the context of
  --     a free endpoint and a path to it from `a`;
  --   * `reflSub a : Γ ⟶ IdCtx A a` is its instance at `a` and `reflTm a`;
  --   * elimination (J): precomposition with `reflSub a` has a section
  --     (`hasSectionIdCases`), natural in Γ (`idElimNat`).
  --
  -- A section and not an equivalence: with an η-law the variable `x` and the
  -- weakening of `a`, both terms of `A` over `IdCtx A a` with case `a`,
  -- would be equal, and so would the endpoints of every path (equality
  -- reflection, as in `Eq-Structure`).
  --
  -- Redundant on purpose (Fording): `reflSub` is determined by `p∘reflSub` and
  -- `q[reflSub]`, and `wkPath` by `wkPath≡`.  A model can then supply
  -- substitutions that compute, and no law has a transport in its type.
  record Id-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      IdTy : (A : Ty Γ) (a b : Tm Γ A)
           → --------------------------
             Ty Γ

      Id[]Ty : (A : Ty Γ) (a b : Tm Γ A) (σ : Δ ⟶ Γ)
              → -------------------------------------------------------------
                IdTy A a b [ σ ]Ty ≡ IdTy (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)

      reflId : {A : Ty Γ} (a : Tm Γ A)
             → ------------------------
               Tm Γ (IdTy A a a)

      reflId[]Tm : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                 → -----------------------------------------------------
                    PathP (λ i → Tm Δ (Id[]Ty A a a σ i))
                          (reflId a [ σ ]Tm) (reflId (a [ σ ]Tm))

    -- `IdTy` along a path of types and paths of the endpoints over it
    IdTy≡ : {A A' : Ty Γ} (e : A ≡ A') {a b : Tm Γ A} {a' b' : Tm Γ A'}
          → PathP (λ i → Tm Γ (e i)) a a'
          → PathP (λ i → Tm Γ (e i)) b b'
          → ----------------------------
            IdTy A a b ≡ IdTy A' a' b'
    IdTy≡ e r s i = IdTy (e i) (r i) (s i)

    IdCtx : (A : Ty Γ) (a : Tm Γ A) → Ctx
    IdCtx {Γ} A a = Γ ▹ A ▹ IdTy (A [ p ]Ty) (a [ p ]Tm) q

    -- forded fields
    field
      reflSub : {A : Ty Γ} (a : Tm Γ A) → Γ ⟶ IdCtx A a

      p∘reflSub : {A : Ty Γ} (a : Tm Γ A) → p ∘ reflSub a ≡ ⟨ a ⟩

    -- The weakening of a substitution to the path contexts
    idSubPath : {A : Ty Δ} (σ : Γ ⟶ Δ) (a : Tm Δ A)
              → IdTy (A [ p ]Ty) (a [ p ]Tm) q [ σ ⁺ ]Ty ≡ IdTy (A [ σ ]Ty [ p ]Ty) (a [ σ ]Tm [ p ]Tm) q
    idSubPath {A = A} σ a = {!!} -- Id[] _ _ _ (σ ⁺) ∙ Id≈ ([p][⁺]T σ A) ([p][⁺]≈ σ a) (q[⁺] σ)

    idSub : {A : Ty Δ} (σ : Γ ⟶ Δ) (a : Tm Δ A)
          → (IdCtx (A [ σ ]Ty) (a [ σ ]Tm)) ⟶ (IdCtx A a)
    idSub σ a = {!!} -- σ ⁺ ⁺[ idSubPath σ a ]

    field
      elimId : {A : Ty Γ} (a : Tm Γ A) (C : Ty (IdCtx A a)) (d : Tm Γ (C [ reflSub a ]Ty))
             → Tm (IdCtx A a) C

      elimIdβ : {A : Ty Γ} (a : Tm Γ A) (C : Ty (IdCtx A a)) (d : Tm Γ (C [ reflSub a ]Ty))
              → elimId a C d [ reflSub a ]Tm ≡ d

      elimId[]Tm : {A : Ty Δ} (a : Tm Δ A) (C : Ty (IdCtx A a)) (d : Tm Δ (C [ reflSub a ]Ty))
                   (σ : Γ ⟶ Δ) {d' : Tm Γ (C [ idSub σ a ]Ty [ reflSub (a [ σ ]Tm) ]Ty)}
                 → {!!} -- d [ σ ]t ≈ d'
                 → elimId a C d [ idSub σ a ]Tm ≡ elimId (a [ σ ]Tm) (C [ idSub σ a ]Ty) d'




{-
    -- the type of paths from `a` to the variable
    PathTy : (A : Ty Γ) (a : Tm Γ A) → Ty (Γ ▹ A)
    PathTy A a = IdTy (A [ p ]Ty) (a [ p ]Tm) q

    -- substituting in the type of paths from `a` substitutes in `a`
    PathTyNat : (A : Ty Γ) (a : Tm Γ A) (σ : Δ ⟶ Γ)
              → -----------------------------------------------------
                PathTy A a [ σ ⁺ ]Ty ≡ PathTy (A [ σ ]Ty) (a [ σ ]Tm)
    PathTyNat A a σ =
        Id[]Ty (A [ p ]Ty) (a [ p ]Tm) q (σ ⁺)
      ∙ IdTy≡ ([p][⁺]Ty A σ) ([p][⁺]Tm a σ) (q[⁺]Tm σ)

    field
      -- the endpoint `a` and the path `reflTm a`
      reflSub : {A : Ty Γ} (a : Tm Γ A)
              → -----------------------
                Γ ⟶ IdCtx A a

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
      ∙ Id[]Ty (A [ p ]Ty) (a [ p ]Tm) q ⟨ a ⟩
      ∙ IdTy≡ ([p][⟨⟩]Ty A a) ([p][⟨⟩]Tm a a) (q[⟨⟩]Tm a)

    field
      q[reflSub] : {A : Ty Γ} (a : Tm Γ A)
                 → -------------------------------------------------------------------
                   PathP (λ i → Tm Γ (reflSubTy A a i)) (q [ reflSub a ]Tm) (reflTm a)

      -- the weakening of σ past the endpoint and the path, retyped along `PathTyNat`
      wkPath : {A : Ty Γ} {a : Tm Γ A} (σ : Δ ⟶ Γ)
             → -------------------------------------------
               IdCtx (A [ σ ]Ty) (a [ σ ]Tm) ⟶ IdCtx A a

      wkPath≡ : {A : Ty Γ} {a : Tm Γ A} (σ : Δ ⟶ Γ)
              → ---------------------------------------------------------------------
                PathP (λ i → Δ ▹ A [ σ ]Ty ▹ PathTyNat A a σ i ⟶ IdCtx A a)
                      ((σ ⁺) ⁺) (wkPath σ)

      reflSubNat : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                 → ----------------------------------------------------
                   reflSub a ∘ σ ≡ wkPath σ ∘ reflSub (a [ σ ]Tm)

    -- | Elimination

    -- the case of a term over a path from `a`: its instance at `reflTm a`
    IdCases : (A : Ty Γ) (a : Tm Γ A) (P : Ty (IdCtx A a))
            → Tm (IdCtx A a) P
            → ------------------------
              Tm Γ (P [ reflSub a ]Ty)
    IdCases A a P t = t [ reflSub a ]Tm

    field
      hasSectionIdCases : (A : Ty Γ) (a : Tm Γ A) (P : Ty (IdCtx A a))
                        → -----------------------------------------------
                          hasSection (IdCases A a P)

    -- | The eliminator (J) with its β-law

    idElim : (A : Ty Γ) (a : Tm Γ A) (P : Ty (IdCtx A a))
           → Tm Γ (P [ reflSub a ]Ty)
           → ------------------------
             Tm (IdCtx A a) P
    idElim A a P = hasSectionIdCases A a P .fst

    idElim-β : (A : Ty Γ) (a : Tm Γ A) (P : Ty (IdCtx A a)) (d : Tm Γ (P [ reflSub a ]Ty))
             → ----------------------------------------------------------------------------
               idElim A a P d [ reflSub a ]Tm ≡ d
    idElim-β A a P = hasSectionIdCases A a P .snd

    -- substituting in the type of a case, by `reflSubNat`
    caseTyNat : (A : Ty Γ) (a : Tm Γ A) (P : Ty (IdCtx A a)) (σ : Δ ⟶ Γ)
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
      idElimNat : (A : Ty Γ) (a : Tm Γ A) (P : Ty (IdCtx A a)) (σ : Δ ⟶ Γ)
                  {d : Tm Γ (P [ reflSub a ]Ty)}
                  {d' : Tm Δ (P [ wkPath σ ]Ty [ reflSub (a [ σ ]Tm) ]Ty)}
                → PathP (λ i → Tm Δ (caseTyNat A a P σ i)) (d [ σ ]Tm) d'
                → ----------------------------------------------------------------
                  idElim A a P d [ wkPath σ ]Tm
                ≡ idElim (A [ σ ]Ty) (a [ σ ]Tm) (P [ wkPath σ ]Ty) d'
-}
