module ACwF.NewId where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_)

  private variable
    Δ Γ : Ctx

  -- | Intensional identity types with based J in the generic context: the
  -- motive lives over `IdCtx A a = Γ ▹ A ▹ PathTy A a` and so does the
  -- result.  This is the formulation of `ACwF.Id`, written in the style of
  -- `ACwF.PaulinMohring`:
  --
  --   * refl is a term of `IdP A a a = PathTy A a [ ⟨ a ⟩ ]Ty`, so the
  --     substitution ⟨ a , refl ⟩ is the pairing `⟪ ⟨ a ⟩ , reflId a ⟫`, with
  --     no retyping.  `IdP A a b ≡ IdTy A a b` is derived (`IdP≡IdTy`).
  --   * β is homogeneous: `elimId a P d [ reflSub a ]Tm` has the type of `d`.
  --   * stability substitutes along `(σ ⁺) ⁺`, whose source is
  --     `Δ ▹ A [ σ ]Ty ▹ PathTy A a [ σ ⁺ ]Ty`: no substitution between path
  --     contexts is needed.  The motive and the result change along paths
  --     over the path of contexts.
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

    -- the context of a free endpoint and a path to it from `a`
    IdCtx : (A : Ty Γ) (a : Tm Γ A) → Ctx
    IdCtx A a = _ ▹ A ▹ PathTy A a

    -- paths from `a` to `b`, in the form `⟨_⟩` and `⟪_,_⟫` need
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

    -- ⟨ a , refl ⟩
    reflSub : {A : Ty Γ} (a : Tm Γ A) → Γ ⟶ IdCtx A a
    reflSub {A = A} a = ⟪_,_⟫ {A = PathTy A a} ⟨ a ⟩ (reflId a)

    field
      -- | Elimination (J)

      elimId : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx A a))
               (d : Tm Γ (P [ reflSub a ]Ty))
             → ----------------------------------
               Tm (IdCtx A a) P

      elimIdβ : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx A a))
                (d : Tm Γ (P [ reflSub a ]Ty))
              → ----------------------------------
                elimId a P d [ reflSub a ]Tm ≡ d

      -- Stability, stated relationally: `P'` and `d'` are the substituted
      -- motive and method, related to `P [ (σ ⁺) ⁺ ]Ty` and `d [ σ ]Tm`
      -- along arbitrary paths.
      elimId[]Tm : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx A a))
                   (d : Tm Γ (P [ reflSub a ]Ty))
                   (σ : Δ ⟶ Γ)
                   -- the motive
                   (eP : PathTy A a [ σ ⁺ ]Ty ≡ PathTy (A [ σ ]Ty) (a [ σ ]Tm))
                   {P' : Ty (IdCtx (A [ σ ]Ty) (a [ σ ]Tm))}
                   (pP : PathP (λ i → Ty (Δ ▹ A [ σ ]Ty ▹ eP i)) (P [ (σ ⁺) ⁺ ]Ty) P')
                   -- the method
                   {d' : Tm Δ (P' [ reflSub (a [ σ ]Tm) ]Ty)}
                   (ed : P [ reflSub a ]Ty [ σ ]Ty ≡ P' [ reflSub (a [ σ ]Tm) ]Ty)
                   (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
                 → -------------------------------------------------------------------
                   PathP (λ i → Tm (Δ ▹ A [ σ ]Ty ▹ eP i) (pP i))
                         (elimId a P d [ (σ ⁺) ⁺ ]Tm)
                         (elimId (a [ σ ]Tm) P' d')

    -- | Projections of reflSub, from the pairing laws

    p∘reflSub : {A : Ty Γ} (a : Tm Γ A) → p ∘ reflSub a ≡ ⟨ a ⟩
    p∘reflSub a = p⟪⟫ ⟨ a ⟩ (reflId a)

    q[reflSub] : {A : Ty Γ} (a : Tm Γ A)
               → PathP (λ i → Tm Γ (coerce ⟨ a ⟩ (reflId a) i)) (q [ reflSub a ]Tm) (reflId a)
    q[reflSub] a = q⟪⟫ ⟨ a ⟩ (reflId a)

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
