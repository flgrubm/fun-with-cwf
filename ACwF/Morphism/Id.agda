module ACwF.Morphism.Id where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Id
open import ACwF.Morphism.Base

open Category
open Functor

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y)
         (SX : Id-Structure X) (SY : Id-Structure Y) where

  open CwFMorphism F

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module SX = Id-Structure SX
    module SY = Id-Structure SY

    F₀ : C .ob → D .ob
    F₀ = ctxMorph .F-ob

  -- A morphism of CwFs preserves identity types
  record Id-Morphism : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy (ℓ-max ℓTm (ℓ-max ℓOb' (ℓ-max ℓHom' (ℓ-max ℓTy' ℓTm'))))))) where

    no-eta-equality

    field
      preservesIdTy : {Γ : C .ob} (A : X.Ty Γ) (a b : X.Tm Γ A)
                    → -----------------------------------------------------------------
                      tyMorph (SX.IdTy A a b) ≡ SY.IdTy (tyMorph A) (tmMorph a) (tmMorph b)

      preserves-reflId : {Γ : C .ob} {A : X.Ty Γ} (a : X.Tm Γ A)
                       → -----------------------------------------------
                         tmMorph (SX.reflId a) Y.≡Tm SY.reflId (tmMorph a)

    -- the context of the motive, over any path between the identity types with a
    -- free endpoint
    preservesIdCtx : {Γ : C .ob} {A : X.Ty Γ} (a : X.Tm Γ A)
                   → PathP (λ i → Y.Ty (preserves▹ Γ A i))
                           (tyMorph (SX.IdTy (A X.[ X.p ]Ty) (a X.[ X.p ]Tm) X.q))
                           (SY.IdTy (tyMorph A Y.[ Y.p ]Ty) (tmMorph a Y.[ Y.p ]Tm) Y.q)
                   → --------------------------------------------------------------
                     F₀ (SX.IdCtx A a) ≡ SY.IdCtx (tyMorph A) (tmMorph a)
    preservesIdCtx {Γ} {A} a e = preserves▹ (Γ X.▹ A) _ ∙ (λ i → preserves▹ Γ A i Y.▹ e i)

    field
      preserves-Id-elim : {Γ : C .ob} {A : X.Ty Γ} (a : X.Tm Γ A) (P : X.Ty (SX.IdCtx A a))
                          (d : X.Tm Γ (P X.[ SX.reflSub a ]Ty))
                          (e : PathP (λ i → Y.Ty (preserves▹ Γ A i))
                                     (tyMorph (SX.IdTy (A X.[ X.p ]Ty) (a X.[ X.p ]Tm) X.q))
                                     (SY.IdTy (tyMorph A Y.[ Y.p ]Ty) (tmMorph a Y.[ Y.p ]Tm) Y.q))
                          -- the motive
                          {P' : Y.Ty (SY.IdCtx (tyMorph A) (tmMorph a))}
                          (pP : PathP (λ i → Y.Ty (preservesIdCtx a e i)) (tyMorph P) P')
                          -- the method
                          {d' : Y.Tm (F₀ Γ) (P' Y.[ SY.reflSub (tmMorph a) ]Ty)}
                          (pd : tmMorph d Y.≡Tm d')
                        → ------------------------------------------------------------
                          PathP (λ i → Y.Tm (preservesIdCtx a e i) (pP i))
                                (tmMorph (SX.Id-elim a P d)) (SY.Id-elim (tmMorph a) P' d')

  -- preservation is a property
  isPropId-Morphism : isProp Id-Morphism
  isPropId-Morphism a b i .Id-Morphism.preservesIdTy A x y =
    Y.isSetTy _ _ _ (a .Id-Morphism.preservesIdTy A x y) (b .Id-Morphism.preservesIdTy A x y) i
  isPropId-Morphism a b i .Id-Morphism.preserves-reflId x =
    Y.isProp≡Tm _ _ (a .Id-Morphism.preserves-reflId x) (b .Id-Morphism.preserves-reflId x) i
  isPropId-Morphism a b i .Id-Morphism.preserves-Id-elim x P d e pP pd =
    isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _
      (a .Id-Morphism.preserves-Id-elim x P d e pP pd)
      (b .Id-Morphism.preserves-Id-elim x P d e pP pd) i

  -- | Preservation over paths of contexts (see `Over`)

  open Over F

  module _ (FI : Id-Morphism) where

    opaque
      IdR : {Γ : C .ob} (A : X.Ty Γ) (a b : X.Tm Γ A) (G : D .ob) (Γᴾ : F₀ Γ ≡ G) (AM : Y.Ty G) → TyR Γᴾ A AM
          → (aM : Y.Tm G AM) → TmR Γᴾ a aM → (bM : Y.Tm G AM) → TmR Γᴾ b bM
          → TyR Γᴾ (SX.IdTy A a b) (SY.IdTy AM aM bM)
      IdR {Γ} A a b = J> J> λ aM aᴾ bM bᴾ → at aM (Y.≡Tm→≡ aᴾ) bM (Y.≡Tm→≡ bᴾ)
        where
          at : (aM : Y.Tm (F₀ Γ) (tyMorph A)) → tmMorph a ≡ aM
             → (bM : Y.Tm (F₀ Γ) (tyMorph A)) → tmMorph b ≡ bM
             → TyR refl (SX.IdTy A a b) (SY.IdTy (tyMorph A) aM bM)
          at = J> J> FI .Id-Morphism.preservesIdTy A a b

    -- the type of paths from `a`
    IdFromR : {Γ : C .ob} {G : D .ob} (Γᴾ : F₀ Γ ≡ G) {A : X.Ty Γ} {AM : Y.Ty G} (Aᴾ : TyR Γᴾ A AM)
              {a : X.Tm Γ A} {aM : Y.Tm G AM} → TmR Γᴾ a aM
            → TyR (▹R Γᴾ Aᴾ) (SX.IdTy (A X.[ X.p ]Ty) (a X.[ X.p ]Tm) X.q)
                  (SY.IdTy (AM Y.[ Y.p ]Ty) (aM Y.[ Y.p ]Tm) Y.q)
    IdFromR Γᴾ {A} Aᴾ {a} aᴾ =
      IdR (A X.[ X.p ]Ty) (a X.[ X.p ]Tm) X.q _ (▹R Γᴾ Aᴾ) _ ([]TyR Aᴾ (pR A _ Γᴾ _ Aᴾ))
           _ ([]TmR aᴾ (pR A _ Γᴾ _ Aᴾ)) _ (qR Γᴾ Aᴾ)
