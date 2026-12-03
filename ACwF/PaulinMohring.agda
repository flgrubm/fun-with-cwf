module ACwF.PaulinMohring where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf

  private variable
    Δ Γ : Ctx

  -- | Intensional identity types with Paulin-Mohring (based) J, taking the
  -- endpoint and the path as explicit arguments.  Only `⟨_⟩` and `_⁺` are
  -- used, not pairing:
  --
  --   * paths from `a` to `b` are terms of `IdP A a b = PathTy A a [ ⟨ b ⟩ ]Ty`,
  --     the fibre over `b` of the type of paths from `a` to the variable, so
  --     the instance of a motive at `(b , e)` is `P [ ⟨ b ⟩ ⁺ ]Ty [ ⟨ e ⟩ ]Ty`
  --     with no retyping.  `IdP A a b ≡ IdTy A a b` is derived (`IdP≡IdTy`).
  --   * β is homogeneous: `elimId a P d a (reflId a)` has the type of `d`.
  --   * the eliminator returns a term in `Γ`, so stability only substitutes
  --     along `σ`; no substitution between path contexts is needed.  The
  --     motive changes along a path of types over the path of contexts.
  --   * every path of types in the laws is an argument, quantified over all
  --     such paths.  As `Ty` is a set this loses nothing: users pass whatever
  --     path is convenient, and models prove the law for an arbitrary path
  --     (with `reindex`).
  record Id-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      IdTy : (A : Ty Γ) (a b : Tm Γ A)
           → --------------------------
             Ty Γ

      Id[]Ty : (A : Ty Γ) (a b : Tm Γ A) (σ : Δ ⟶ Γ)
             → -------------------------------------------------------------
               IdTy A a b [ σ ]Ty ≡ IdTy (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm)

    -- the type of paths from `a` to the variable
    PathTy : (A : Ty Γ) (a : Tm Γ A) → Ty (Γ ▹ A)
    PathTy A a = IdTy (A [ p ]Ty) (a [ p ]Tm) q

    -- paths from `a` to `b`, in the form `⟨_⟩` needs
    IdP : (A : Ty Γ) (a b : Tm Γ A) → Ty Γ
    IdP A a b = PathTy A a [ ⟨ b ⟩ ]Ty

    field
      reflId : {A : Ty Γ} (a : Tm Γ A)
             → -----------------------
               Tm Γ (IdP A a a)

      reflId[]Tm : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                   (e : IdP A a a [ σ ]Ty ≡ IdP (A [ σ ]Ty) (a [ σ ]Tm) (a [ σ ]Tm))
                 → -------------------------------------------------------------
                   PathP (λ i → Tm Δ (e i)) (reflId a [ σ ]Tm) (reflId (a [ σ ]Tm))

      -- | Elimination (J)

      elimId : {A : Ty Γ} (a : Tm Γ A) (P : Ty (Γ ▹ A ▹ PathTy A a))
               (d : Tm Γ (P [ ⟨ a ⟩ ⁺ ]Ty [ ⟨ reflId a ⟩ ]Ty))
               (b : Tm Γ A) (e : Tm Γ (IdP A a b))
             → --------------------------------------------
               Tm Γ (P [ ⟨ b ⟩ ⁺ ]Ty [ ⟨ e ⟩ ]Ty)

      elimIdβ : {A : Ty Γ} (a : Tm Γ A) (P : Ty (Γ ▹ A ▹ PathTy A a))
                (d : Tm Γ (P [ ⟨ a ⟩ ⁺ ]Ty [ ⟨ reflId a ⟩ ]Ty))
              → ----------------------------------------------
                elimId a P d a (reflId a) ≡ d

      -- Stability, stated relationally: `P'`, `d'` and `e'` are the
      -- substituted motive, method and path, related to `P [ (σ ⁺) ⁺ ]Ty`,
      -- `d [ σ ]Tm` and `e [ σ ]Tm` along arbitrary paths.
      elimId[]Tm : {A : Ty Γ} (a : Tm Γ A) (P : Ty (Γ ▹ A ▹ PathTy A a))
                   (d : Tm Γ (P [ ⟨ a ⟩ ⁺ ]Ty [ ⟨ reflId a ⟩ ]Ty))
                   (b : Tm Γ A) (e : Tm Γ (IdP A a b))
                   (σ : Δ ⟶ Γ)
                   -- the motive
                   (eP : PathTy A a [ σ ⁺ ]Ty ≡ PathTy (A [ σ ]Ty) (a [ σ ]Tm))
                   {P' : Ty (Δ ▹ A [ σ ]Ty ▹ PathTy (A [ σ ]Ty) (a [ σ ]Tm))}
                   (pP : PathP (λ i → Ty (Δ ▹ A [ σ ]Ty ▹ eP i)) (P [ (σ ⁺) ⁺ ]Ty) P')
                   -- the method
                   {d' : Tm Δ (P' [ ⟨ a [ σ ]Tm ⟩ ⁺ ]Ty [ ⟨ reflId (a [ σ ]Tm) ⟩ ]Ty)}
                   (ed : P [ ⟨ a ⟩ ⁺ ]Ty [ ⟨ reflId a ⟩ ]Ty [ σ ]Ty
                       ≡ P' [ ⟨ a [ σ ]Tm ⟩ ⁺ ]Ty [ ⟨ reflId (a [ σ ]Tm) ⟩ ]Ty)
                   (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
                   -- the path
                   {e' : Tm Δ (IdP (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm))}
                   (ee : IdP A a b [ σ ]Ty ≡ IdP (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm))
                   (pe : PathP (λ i → Tm Δ (ee i)) (e [ σ ]Tm) e')
                   -- the result
                   (eR : P [ ⟨ b ⟩ ⁺ ]Ty [ ⟨ e ⟩ ]Ty [ σ ]Ty
                       ≡ P' [ ⟨ b [ σ ]Tm ⟩ ⁺ ]Ty [ ⟨ e' ⟩ ]Ty)
                 → -------------------------------------------------------------------
                   PathP (λ i → Tm Δ (eR i))
                         (elimId a P d b e [ σ ]Tm)
                         (elimId (a [ σ ]Tm) P' d' (b [ σ ]Tm) e')

    -- | The usual formulation, derived

    IdTy≡ : {A A' : Ty Γ} (e : A ≡ A') {a b : Tm Γ A} {a' b' : Tm Γ A'}
          → PathP (λ i → Tm Γ (e i)) a a'
          → PathP (λ i → Tm Γ (e i)) b b'
          → ----------------------------
            IdTy A a b ≡ IdTy A' a' b'
    IdTy≡ e r s i = IdTy (e i) (r i) (s i)

    IdP≡IdTy : (A : Ty Γ) (a b : Tm Γ A) → IdP A a b ≡ IdTy A a b
    IdP≡IdTy A a b =
        Id[]Ty (A [ p ]Ty) (a [ p ]Tm) q ⟨ b ⟩
      ∙ IdTy≡ ([p][⟨⟩]Ty A b) ([p][⟨⟩]Tm a b) (q[⟨⟩]Tm b)

    refl' : {A : Ty Γ} (a : Tm Γ A) → Tm Γ (IdTy A a a)
    refl' {A = A} a = subst (Tm _) (IdP≡IdTy A a a) (reflId a)
