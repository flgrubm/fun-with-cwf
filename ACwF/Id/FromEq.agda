module ACwF.Id.FromEq where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (subst⁻)

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Eq
open import ACwF.Id

-- | Extensional identity types are intensional ones.  `IdTy` is `EqTy`, and the
-- eliminator moves the case along `reflSub a ∘ (p ∘ p) ≡ id`, which equality
-- reflection gives.  Terms of `EqTy` are unique, so the laws about them hold
-- for free.
--
-- `Id-Structure` keeps `reflId'` and `IdCtx[⁺]Ty` although the other fields
-- determine them (Fording).  A model may supply its own (`IdFording`), so that
-- they compute; `Eq→IdWith` derives everything else, and `Eq→Id` uses
-- `defaultIdFording`.
module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm)
         (E : Eq-Structure cwf) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_ ; id)
  open Eq-Structure E

  private variable
    Δ Γ : Ctx

  -- terms of an equality type are unique
  isPropTmEq : (A : Ty Γ) (a b : Tm Γ A)
             → -----------------------------
               isProp (Tm Γ (EqTy A a b))
  isPropTmEq {Γ = Γ} A a b =
    isOfHLevelRetractFromIso 1 (EqTmIso A a b) (isSetTm Γ A a b)

  -- and stay unique under substitution
  isPropTmEq[] : (A : Ty Γ) (a b : Tm Γ A) (σ : Δ ⟶ Γ)
               → ----------------------------------------
                 isProp (Tm Δ (EqTy A a b [ σ ]Ty))
  isPropTmEq[] {Δ = Δ} A a b σ =
    subst⁻ (λ X → isProp (Tm Δ X)) (Eq[]Ty A a b σ) (isPropTmEq _ _ _)

  -- the type of paths from `a` to the variable, and its context
  PathTyEq : (A : Ty Γ) (a : Tm Γ A) → Ty (Γ ▹ A)
  PathTyEq A a = EqTy (A [ p ]Ty) (a [ p ]Tm) q

  PathCtxEq : (A : Ty Γ) (a : Tm Γ A) → Ctx
  PathCtxEq A a = _ ▹ A ▹ PathTyEq A a

  -- substituting in the type of paths from `a` substitutes in `a`
  PathTyEq[⁺]Ty : (A : Ty Γ) (a : Tm Γ A) (σ : Δ ⟶ Γ)
                → ----------------------------------------------------------
                  PathTyEq A a [ σ ⁺ ]Ty ≡ PathTyEq (A [ σ ]Ty) (a [ σ ]Tm)
  PathTyEq[⁺]Ty A a σ =
      Eq[]Ty (A [ p ]Ty) (a [ p ]Tm) q (σ ⁺)
    ∙ λ i → EqTy ([p][⁺]Ty A σ i) ([p][⁺]Tm a σ i) (q[⁺]Tm σ i)

  -- at `a`, the endpoint `a` is the variable
  a≡q[⟨a⟩] : (A : Ty Γ) (a : Tm Γ A)
           → -------------------------------------
             a [ p ]Tm [ ⟨ a ⟩ ]Tm ≡ q [ ⟨ a ⟩ ]Tm
  a≡q[⟨a⟩] A a = reindex ([p][⟨⟩]Tm a a ∙Tm symP (q[⟨⟩]Tm a))

  -- | The fields of `Id-Structure` that the others determine
  record IdFording : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where
    field
      reflId' : {A : Ty Γ} (a : Tm Γ A)
              → --------------------------------
                Tm Γ (PathTyEq A a [ ⟨ a ⟩ ]Ty)

      IdCtx[⁺]Ty : (A : Ty Γ) (a : Tm Γ A) (σ : Δ ⟶ Γ)
                 → ----------------------------------------------------------
                   PathTyEq A a [ σ ⁺ ]Ty ≡ PathTyEq (A [ σ ]Ty) (a [ σ ]Tm)

  defaultIdFording : IdFording
  defaultIdFording .IdFording.reflId' {A = A} a =
    subst⁻ (Tm _) (Eq[]Ty (A [ p ]Ty) (a [ p ]Tm) q ⟨ a ⟩)
                  (EqTmIso _ _ _ .Iso.inv (a≡q[⟨a⟩] A a))
  defaultIdFording .IdFording.IdCtx[⁺]Ty = PathTyEq[⁺]Ty

  module _ (F : IdFording) where

    open IdFording F

    -- the endpoint `a` and the path `reflId' a`; this is `reflSub` of `Id-Structure`
    reflSubEq : {A : Ty Γ} (a : Tm Γ A)
              → ------------------------
                Γ ⟶ PathCtxEq A a
    reflSubEq a = ⟪ ⟨ a ⟩ , reflId' a ⟫

    private
      p∘reflSub : {A : Ty Γ} (a : Tm Γ A)
                → -------------------------
                  p ∘ reflSubEq a ≡ ⟨ a ⟩
      p∘reflSub a = p⟪⟫ ⟨ a ⟩ (reflId' a)

      -- over the context of paths from `a`, the endpoint `a` is the free
      -- endpoint (equality reflection)
      a≡q[p] : (A : Ty Γ) (a : Tm Γ A)
             → --------------------------------------------------
               a [ p ]Tm [ p {A = PathTyEq A a} ]Tm ≡ q [ p ]Tm
      a≡q[p] A a =
        EqTmIso _ _ _ .Iso.fun (subst (Tm _) (Eq[]Ty (A [ p ]Ty) (a [ p ]Tm) q p) q)

      -- over the context of paths from `a`, the free endpoint is `a`
      ⟨a⟩∘pp≡p : {A : Ty Γ} (a : Tm Γ A)
               → ----------------------------------------------
                 ⟨ a ⟩ ∘ (p ∘ p {A = PathTyEq A a}) ≡ p
      ⟨a⟩∘pp≡p {A = A} a = ▹-ext fstEq lastEq
        where
          fstEq : p ∘ (⟨ a ⟩ ∘ (p ∘ p {A = PathTyEq A a})) ≡ p ∘ p
          fstEq =
              sym (∘Assoc p ⟨ a ⟩ (p ∘ p))
            ∙ cong (_∘ (p ∘ p)) (p∘⟨⟩≡id a)
            ∙ ∘idL (p ∘ p)

          lastEq = [][]Tm q (p ∘ p {A = PathTyEq A a}) ⟨ a ⟩
               ∙Tm congP (λ _ t → t [ p ∘ p {A = PathTyEq A a} ]Tm) (q[⟨⟩]Tm a)
               ∙Tm [][]Tm a p p
               ∙Tm a≡q[p] A a

      -- the identity of the context of paths from `a` factors through `reflSub a`
      reflSub∘pp : {A : Ty Γ} (a : Tm Γ A)
                 → ---------------------------------------------
                   reflSubEq a ∘ (p ∘ p {A = PathTyEq A a}) ≡ id
      reflSub∘pp {A = A} a =
        ▹-extProp (isPropTmEq[] _ _ _ _)
          ( sym (∘Assoc p (reflSubEq a) (p ∘ p))
          ∙ cong (_∘ (p ∘ p)) (p∘reflSub a)
          ∙ ⟨a⟩∘pp≡p a
          ∙ sym (∘idR p))

      pp∘reflSub : {A : Ty Γ} (a : Tm Γ A)
                 → ---------------------------------------------
                   (p ∘ p {A = PathTyEq A a}) ∘ reflSubEq a ≡ id
      pp∘reflSub a =
          ∘Assoc p p (reflSubEq a)
        ∙ cong (p ∘_) (p∘reflSub a)
        ∙ p∘⟨⟩≡id a

      -- the two projections out of the context of paths commute with `(σ ⁺) ⁺`
      pp∘⁺⁺ : {A : Ty Γ} {a : Tm Γ A} (σ : Δ ⟶ Γ)
            → ---------------------------------------------------------------
              (p ∘ p {A = PathTyEq A a}) ∘ (σ ⁺) ⁺ ≡ σ ∘ (p ∘ p)
      pp∘⁺⁺ {A = A} {a = a} σ =
          ∘Assoc p p ((σ ⁺) ⁺)
        ∙ cong (p ∘_) (p∘⁺ (σ ⁺))
        ∙ sym (∘Assoc p (σ ⁺) p)
        ∙ cong (_∘ p {A = PathTyEq A a [ σ ⁺ ]Ty}) (p∘⁺ σ)
        ∙ ∘Assoc σ p p

      -- | The eliminator: the case weakened to the context of paths, moved
      -- along `reflSub∘pp`

      idElimTy : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtxEq A a))
               → --------------------------------------
                 P [ reflSubEq a ]Ty [ p ∘ p ]Ty ≡ P
      idElimTy A a P =
          sym ([][]Ty P (p ∘ p) (reflSubEq a))
        ∙ cong (P [_]Ty) (reflSub∘pp a)
        ∙ [id]Ty P

      -- opaque, so that comparing types never unfolds it; only its filler needs
      -- the definition
      opaque
        idElim : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtxEq A a))
               → Tm Γ (P [ reflSubEq a ]Ty)
               → --------------------------
                 Tm (PathCtxEq A a) P
        idElim A a P d = subst (Tm _) (idElimTy A a P) (d [ p ∘ p ]Tm)

      opaque
        unfolding idElim

        idElim-filler : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtxEq A a))
                        (d : Tm Γ (P [ reflSubEq a ]Ty))
                      → --------------------------------------------------------------------
                        PathP (λ i → Tm _ (idElimTy A a P i)) (d [ p ∘ p ]Tm) (idElim A a P d)
        idElim-filler A a P d = subst-filler (Tm _) (idElimTy A a P) (d [ p ∘ p ]Tm)

      idElim-β : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtxEq A a))
                 (d : Tm Γ (P [ reflSubEq a ]Ty))
               → -------------------------------------
                 idElim A a P d [ reflSubEq a ]Tm ≡ d
      idElim-β A a P d = reindex
        ( symP (congP (λ _ t → t [ reflSubEq a ]Tm) (idElim-filler A a P d))
        ∙Tm symP ([][]Tm d (reflSubEq a) (p ∘ p))
        ∙Tm (λ i → d [ pp∘reflSub a i ]Tm)
        ∙Tm [id]Tm d)

      -- | Naturality of the eliminator.  Both sides are the case, substituted
      -- along `σ` and weakened to the context of paths at `σ`; the middle of
      -- the proof carries it across `IdCtx[⁺]Ty`.

      -- the type of the case, substituted and weakened, is the motive
      -- substituted along `(σ ⁺) ⁺`
      caseTy[⁺⁺] : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtxEq A a)) (σ : Δ ⟶ Γ)
                 → ---------------------------------------------------------------------------------
                   P [ reflSubEq a ]Ty [ σ ]Ty [ p ∘ p {A = PathTyEq A a [ σ ⁺ ]Ty} ]Ty ≡ P [ (σ ⁺) ⁺ ]Ty
      caseTy[⁺⁺] A a P σ =
          sym ([][]Ty (P [ reflSubEq a ]Ty) (p ∘ p) σ)
        ∙ cong (P [ reflSubEq a ]Ty [_]Ty) (sym (pp∘⁺⁺ σ))
        ∙ [][]Ty (P [ reflSubEq a ]Ty) ((σ ⁺) ⁺) (p ∘ p)
        ∙ cong (_[ (σ ⁺) ⁺ ]Ty) (idElimTy A a P)

      -- the eliminator substituted along `(σ ⁺) ⁺` is the case substituted and weakened
      idElim[⁺⁺] : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtxEq A a))
                   (d : Tm Γ (P [ reflSubEq a ]Ty)) (σ : Δ ⟶ Γ)
                 → ---------------------------------------------------------------------
                   PathP (λ i → Tm _ (caseTy[⁺⁺] A a P σ i))
                         (d [ σ ]Tm [ p ∘ p ]Tm) (idElim A a P d [ (σ ⁺) ⁺ ]Tm)
      idElim[⁺⁺] A a P d σ = reindex
        ( symP ([][]Tm d (p ∘ p) σ)
        ∙Tm (λ i → d [ pp∘⁺⁺ σ (~ i) ]Tm)
        ∙Tm [][]Tm d ((σ ⁺) ⁺) (p ∘ p)
        ∙Tm congP (λ _ t → t [ (σ ⁺) ⁺ ]Tm) (idElim-filler A a P d))

      idElim[]Tm : (A : Ty Γ) (a : Tm Γ A) (P : Ty (PathCtxEq A a))
                   (d : Tm Γ (P [ reflSubEq a ]Ty)) (σ : Δ ⟶ Γ)
                   {P' : Ty (PathCtxEq (A [ σ ]Ty) (a [ σ ]Tm))}
                   (pP : PathP (λ i → Ty (Δ ▹ A [ σ ]Ty ▹ IdCtx[⁺]Ty A a σ i)) (P [ (σ ⁺) ⁺ ]Ty) P')
                   {d' : Tm Δ (P' [ reflSubEq (a [ σ ]Tm) ]Ty)}
                   (ed : P [ reflSubEq a ]Ty [ σ ]Ty ≡ P' [ reflSubEq (a [ σ ]Tm) ]Ty)
                   (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
                 → ----------------------------------------------------------------
                   PathP (λ i → Tm (Δ ▹ A [ σ ]Ty ▹ IdCtx[⁺]Ty A a σ i) (pP i))
                         (idElim A a P d [ (σ ⁺) ⁺ ]Tm)
                         (idElim (A [ σ ]Ty) (a [ σ ]Tm) P' d')
      idElim[]Tm {Δ = Δ} A a P d σ {P'} pP {d'} ed pd = start ◁ across ▷ end
        where
          -- the context of paths at `σ`, along `IdCtx[⁺]Ty`
          ctx : I → Ctx
          ctx i = Δ ▹ A [ σ ]Ty ▹ IdCtx[⁺]Ty A a σ i

          -- the case, substituted along `σ` and weakened to `ctx i`
          case : (i : I) → Tm (ctx i) (P [ reflSubEq a ]Ty [ σ ]Ty [ p ∘ p {A = IdCtx[⁺]Ty A a σ i} ]Ty)
          case i = d [ σ ]Tm [ p ∘ p {A = IdCtx[⁺]Ty A a σ i} ]Tm

          -- `ed`, weakened to the context of paths at `a [ σ ]Tm`
          ed⁺ : P [ reflSubEq a ]Ty [ σ ]Ty [ p ∘ p {A = PathTyEq (A [ σ ]Ty) (a [ σ ]Tm)} ]Ty
              ≡ P' [ reflSubEq (a [ σ ]Tm) ]Ty [ p ∘ p ]Ty
          ed⁺ = cong (_[ p ∘ p ]Ty) ed

          -- the type of `case i1` is the motive, along `ed⁺` and `idElimTy`; opaque, so
          -- that comparing it never unfolds the composite
          opaque
            caseTy₁ : P [ reflSubEq a ]Ty [ σ ]Ty [ p ∘ p {A = PathTyEq (A [ σ ]Ty) (a [ σ ]Tm)} ]Ty
                    ≡ P'
            caseTy₁ = ed⁺ ∙ idElimTy (A [ σ ]Ty) (a [ σ ]Tm) P'

          -- at each point of `ctx`, the type of `case` is the motive
          caseTy≡ : PathP (λ i → P [ reflSubEq a ]Ty [ σ ]Ty [ p ∘ p {A = IdCtx[⁺]Ty A a σ i} ]Ty
                                 ≡ pP i)
                          (caseTy[⁺⁺] A a P σ) caseTy₁
          caseTy≡ = isProp→PathP (λ i → isSetTy _ _ _) _ _

          across : PathP (λ i → Tm (ctx i) (pP i))
                         (transport (λ j → Tm (ctx i0) (caseTy≡ i0 j)) (case i0))
                         (transport (λ j → Tm (ctx i1) (caseTy≡ i1 j)) (case i1))
          across i = transport (λ j → Tm (ctx i) (caseTy≡ i j)) (case i)

          start : idElim A a P d [ (σ ⁺) ⁺ ]Tm
                ≡ transport (λ j → Tm (ctx i0) (caseTy≡ i0 j)) (case i0)
          start = sym (fromPathP (idElim[⁺⁺] A a P d σ))

          -- `pd`, weakened likewise
          pd⁺ : PathP (λ j → Tm (ctx i1) (ed⁺ j)) (case i1) (d' [ p ∘ p ]Tm)
          pd⁺ = congP (λ _ t → t [ p ∘ p ]Tm) pd

          -- `case i1` is `d' [ p ∘ p ]Tm` along `ed⁺`, which `idElim` moves to `P'`
          opaque
            unfolding caseTy₁

            case→elim : PathP (λ j → Tm (ctx i1) (caseTy₁ j))
                              (case i1) (idElim (A [ σ ]Ty) (a [ σ ]Tm) P' d')
            case→elim = pd⁺ ∙Tm idElim-filler (A [ σ ]Ty) (a [ σ ]Tm) P' d'

          end : transport (λ j → Tm (ctx i1) (caseTy≡ i1 j)) (case i1)
              ≡ idElim (A [ σ ]Ty) (a [ σ ]Tm) P' d'
          end = fromPathP case→elim

    Eq→IdWith : Id-Structure cwf
    Eq→IdWith .Id-Structure.IdTy                       = EqTy
    Eq→IdWith .Id-Structure.Id[]Ty                     = Eq[]Ty
    Eq→IdWith .Id-Structure.reflId {A = A} a           = EqTmIso A a a .Iso.inv refl
    Eq→IdWith .Id-Structure.reflId[]Tm {A = A} a σ     = EqTmIsoInv[]Tm A a a refl σ
    Eq→IdWith .Id-Structure.reflId'                    = reflId'
    Eq→IdWith .Id-Structure.reflId≡reflId' a e         =
      isPropTm→PathP e (isPropTmEq[] _ _ _ _) _ _
    Eq→IdWith .Id-Structure.IdCtx[⁺]Ty                 = IdCtx[⁺]Ty
    Eq→IdWith .Id-Structure.elimId {A = A}             = idElim A
    Eq→IdWith .Id-Structure.elimIdβ {A = A}            = idElim-β A
    Eq→IdWith .Id-Structure.elimId[]Tm {A = A}         = idElim[]Tm A

  Eq→Id : Id-Structure cwf
  Eq→Id = Eq→IdWith defaultIdFording
