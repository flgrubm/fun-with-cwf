-- The category of models of a theory over categories whose objects form a
-- set.  (Without that, morphisms of models do not form a set: the action on
-- contexts and the paths `preserves⟨⟩` and `preserves▹` are data in the
-- objects of the target.)
module ACwF.Models.Category where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Functor.Properties using (isSetFunctor)

open import ACwF.Base
open import ACwF.Models
open import ACwF.Morphism.Base
open import ACwF.Morphism.Path
open import ACwF.Morphism.Pi
open import ACwF.Morphism.Sigma
open import ACwF.Morphism.Empty
open import ACwF.Morphism.Unit
open import ACwF.Morphism.Bool
open import ACwF.Morphism.Nat
open import ACwF.Morphism.Id
open import ACwF.Morphism.Eq
open import ACwF.Morphism.Models
open import ACwF.Morphism.Compose

open Category
open Functor
open CwFMorphism

-- A square in a family of sets.  (Opaque, so that its sides are read off its
-- type when the square is used as a side of a square of records, instead of
-- being computed.)
opaque
  setSquareP : {ℓ : Level} {A : I → I → Type ℓ} (isSet : (i j : I) → isSet (A i j))
               {a₀₀ : A i0 i0} {a₀₁ : A i0 i1} (a₀₋ : PathP (λ j → A i0 j) a₀₀ a₀₁)
               {a₁₀ : A i1 i0} {a₁₁ : A i1 i1} (a₁₋ : PathP (λ j → A i1 j) a₁₀ a₁₁)
               (a₋₀ : PathP (λ i → A i i0) a₀₀ a₁₀) (a₋₁ : PathP (λ i → A i i1) a₀₁ a₁₁)
             → SquareP A a₀₋ a₁₋ a₋₀ a₋₁
  setSquareP = isSet→SquareP

  -- ... and in a set
  setSquare : {ℓ : Level} {A : Type ℓ} → isSet A → {x y : A} (p q : x ≡ y) → p ≡ q
  setSquare isSetA = isSetA _ _

-- | Morphisms of CwFs

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (isSetD : isSet (D .ob)) where

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y

  -- They form a set: every field lives in a set, given the functor
  isSetCwFMorphism : isSet (CwFMorphism C D X Y)
  isSetCwFMorphism F G p q = sq
    where
      cS : Square (cong ctxMorph p) (cong ctxMorph q) refl refl
      cS = setSquare (isSetFunctor isSetD) (cong ctxMorph p) (cong ctxMorph q)

      tS : ∀ {Γ} (A : X.Ty Γ)
         → SquareP (λ i j → Y.Ty (cS i j .F-ob Γ))
                   (λ j → p j .tyMorph A) (λ j → q j .tyMorph A) refl refl
      tS A = setSquareP (λ _ _ → Y.isSetTy _) _ _ _ _

      mS : ∀ {Γ} {A : X.Ty Γ} (a : X.Tm Γ A)
         → SquareP (λ i j → Y.Tm (cS i j .F-ob Γ) (tS A i j))
                   (λ j → p j .tmMorph a) (λ j → q j .tmMorph a) refl refl
      mS a = setSquareP (λ _ _ → Y.isSetTm _ _) _ _ _ _

      eS : SquareP (λ i j → cS i j .F-ob (X.⟨⟩ .fst) ≡ Y.⟨⟩ .fst)
                   (λ j → p j .preserves⟨⟩) (λ j → q j .preserves⟨⟩) refl refl
      eS = setSquareP (λ _ _ → isProp→isSet (isSetD _ _)) _ _ _ _

      tyS : ∀ {Γ Δ} {A : X.Ty Γ} (σ : C [ Δ , Γ ])
          → SquareP (λ i j → tS (A X.[ σ ]Ty) i j ≡ tS A i j Y.[ cS i j .F-hom σ ]Ty)
                    (λ j → p j .preserves[]Ty σ) (λ j → q j .preserves[]Ty σ) refl refl
      tyS σ = setSquareP (λ _ _ → isProp→isSet (Y.isSetTy _ _ _)) _ _ _ _

      tmS : ∀ {Γ Δ} {A : X.Ty Γ} {x : X.Tm Γ A} (σ : C [ Δ , Γ ])
          → SquareP (λ i j → PathP (λ k → Y.Tm (cS i j .F-ob Δ) (tyS {A = A} σ i j k))
                                   (mS (x X.[ σ ]Tm) i j) (mS x i j Y.[ cS i j .F-hom σ ]Tm))
                    (λ j → p j .preserves[]Tm σ) (λ j → q j .preserves[]Tm σ) refl refl
      tmS σ = setSquareP (λ _ _ → isProp→isSet (isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _)) _ _ _ _

      xS : ∀ Γ A → SquareP (λ i j → cS i j .F-ob (Γ X.▹ A) ≡ cS i j .F-ob Γ Y.▹ tS A i j)
                           (λ j → p j .preserves▹ Γ A) (λ j → q j .preserves▹ Γ A) refl refl
      xS Γ A = setSquareP (λ _ _ → isProp→isSet (isSetD _ _)) _ _ _ _

      pS : ∀ {Γ} {A : X.Ty Γ}
         → SquareP (λ i j → PathP (λ k → D [ xS Γ A i j k , cS i j .F-ob Γ ])
                                  (cS i j .F-hom (X.p {A = A})) Y.p)
                   (λ j → p j .preservesp) (λ j → q j .preservesp) refl refl
      pS = setSquareP (λ _ _ → isProp→isSet (isOfHLevelPathP' 1 (D .isSetHom) _ _)) _ _ _ _

      qS : ∀ {Γ} {A : X.Ty Γ}
         → SquareP (λ i j → PathP (λ k → Y.Tm (xS Γ A i j k)
                                              ((tyS {A = A} X.p i j
                                                ◁ (λ k → tS A i j Y.[ pS {Γ} {A} i j k ]Ty)) k))
                                  (mS (X.q {A = A}) i j) Y.q)
                   (λ j → p j .preservesq) (λ j → q j .preservesq) refl refl
      qS = setSquareP (λ _ _ → isProp→isSet (isOfHLevelPathP' 1 (Y.isSetTm _ _) _ _)) _ _ _ _

      sq : p ≡ q
      sq i j .ctxMorph         = cS i j
      sq i j .tyMorph A        = tS A i j
      sq i j .tmMorph a        = mS a i j
      sq i j .preserves⟨⟩      = eS i j
      sq i j .preserves[]Ty σ  = tyS σ i j
      sq i j .preserves[]Tm σ  = tmS σ i j
      sq i j .preserves▹ Γ A   = xS Γ A i j
      sq i j .preservesp       = pS i j
      sq i j .preservesq       = qS i j

  -- Composition is unital
  module _ (F : CwFMorphism C D X Y) where

    compCwF-idL : compCwF isSetD (idCwF Y) F ≡ F
    compCwF-idL = CwFMorphism≡ _ _ (Functor≡ (λ _ → refl) (λ _ → refl)) (λ _ → refl) (λ _ → refl)
                    (isProp→PathP (λ _ → isSetD _ _) _ _)
                    (λ _ _ → isProp→PathP (λ _ → isSetD _ _) _ _)

    compCwF-idR : compCwF isSetD F (idCwF X) ≡ F
    compCwF-idR = CwFMorphism≡ _ _ (Functor≡ (λ _ → refl) (λ _ → refl)) (λ _ → refl) (λ _ → refl)
                    (isProp→PathP (λ _ → isSetD _ _) _ _)
                    (λ _ _ → isProp→PathP (λ _ → isSetD _ _) _ _)

-- ... and associative
module _ {ℓC ℓC' ℓD ℓD' ℓE ℓE' ℓW ℓW' ℓTyX ℓTmX ℓTyY ℓTmY ℓTyZ ℓTmZ ℓTyV ℓTmV : Level}
         {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'} {W : Category ℓW ℓW'}
         {X : Algebraic.CwF C ℓTyX ℓTmX} {Y : Algebraic.CwF D ℓTyY ℓTmY}
         {Z : Algebraic.CwF E ℓTyZ ℓTmZ} {V : Algebraic.CwF W ℓTyV ℓTmV}
         (isSetE : isSet (E .ob)) (isSetW : isSet (W .ob))
         (H : CwFMorphism E W Z V) (G : CwFMorphism D E Y Z) (F : CwFMorphism C D X Y) where

  compCwF-assoc : compCwF isSetW H (compCwF isSetE G F) ≡ compCwF isSetW (compCwF isSetW H G) F
  compCwF-assoc = CwFMorphism≡ _ _ (Functor≡ (λ _ → refl) (λ _ → refl)) (λ _ → refl) (λ _ → refl)
                    (isProp→PathP (λ _ → isSetW _ _) _ _)
                    (λ _ _ → isProp→PathP (λ _ → isSetW _ _) _ _)

-- | Morphisms of models

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'} where

  open TT₀-Morphism
  open ITT₀-Morphism
  open ETT₀-Morphism

  -- They are equal as soon as their morphisms of CwFs are
  TT₀-Morphism≡ : {M : TT₀ C ℓTy ℓTm} {N : TT₀ D ℓTy' ℓTm'} {f g : TT₀-Morphism M N}
                → f .cwfMor ≡ g .cwfMor → f ≡ g
  TT₀-Morphism≡ {M} {N} {f} {g} c i .cwfMor  = c i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Πmor    =
    isProp→PathP (λ i → isPropΠ-Morphism (c i) (M .TT₀.Πs) (N .TT₀.Πs)) (f .Πmor) (g .Πmor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Σmor    =
    isProp→PathP (λ i → isPropΣ-Morphism (c i) (M .TT₀.Σs) (N .TT₀.Σs)) (f .Σmor) (g .Σmor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .⊥mor    =
    isProp→PathP (λ i → isProp⊥-Morphism (c i) (M .TT₀.⊥s) (N .TT₀.⊥s)) (f .⊥mor) (g .⊥mor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Unitmor =
    isProp→PathP (λ i → isPropUnit-Morphism (c i) (M .TT₀.Units) (N .TT₀.Units))
                 (f .Unitmor) (g .Unitmor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Boolmor =
    isProp→PathP (λ i → isPropBool-Morphism (c i) (M .TT₀.Bools) (N .TT₀.Bools))
                 (f .Boolmor) (g .Boolmor) i
  TT₀-Morphism≡ {M} {N} {f} {g} c i .Natmor  =
    isProp→PathP (λ i → isPropNat-Morphism (c i) (M .TT₀.Nats) (N .TT₀.Nats)) (f .Natmor) (g .Natmor) i

  ITT₀-Morphism≡ : {M : ITT₀ C ℓTy ℓTm} {N : ITT₀ D ℓTy' ℓTm'} {f g : ITT₀-Morphism M N}
                 → f .coreMor ≡ g .coreMor → f ≡ g
  ITT₀-Morphism≡ c i .coreMor = c i
  ITT₀-Morphism≡ {M} {N} {f} {g} c i .Idmor   =
    isProp→PathP (λ i → isPropId-Morphism (c i .cwfMor) (M .ITT₀.Ids) (N .ITT₀.Ids))
                 (f .Idmor) (g .Idmor) i

  ETT₀-Morphism≡ : {M : ETT₀ C ℓTy ℓTm} {N : ETT₀ D ℓTy' ℓTm'} {f g : ETT₀-Morphism M N}
                 → f .coreMor ≡ g .coreMor → f ≡ g
  ETT₀-Morphism≡ c i .coreMor = c i
  ETT₀-Morphism≡ {M} {N} {f} {g} c i .Eqmor   =
    isProp→PathP (λ i → isPropEq-Morphism (c i .cwfMor) (M .ETT₀.Eqs) (N .ETT₀.Eqs))
                 (f .Eqmor) (g .Eqmor) i

  -- They form a set if the objects of the target do
  module _ (isSetD : isSet (D .ob)) where

    isSetTT₀-Morphism : {M : TT₀ C ℓTy ℓTm} {N : TT₀ D ℓTy' ℓTm'} → isSet (TT₀-Morphism M N)
    isSetTT₀-Morphism {M} {N} f g p q i j .cwfMor  = cS f g p q i j
      where
        cS : (f g : TT₀-Morphism M N) (p q : f ≡ g) → Square (cong cwfMor p) (cong cwfMor q) refl refl
        cS f g p q = isSetCwFMorphism isSetD _ _ (cong cwfMor p) (cong cwfMor q)
    isSetTT₀-Morphism {M} {N} f g p q i j .Πmor    =
      setSquareP (λ i j → isProp→isSet (isPropΠ-Morphism
                       (isSetCwFMorphism isSetD _ _ (cong cwfMor p) (cong cwfMor q) i j)
                       (M .TT₀.Πs) (N .TT₀.Πs)))
                    (λ j → p j .Πmor) (λ j → q j .Πmor) refl refl i j
    isSetTT₀-Morphism {M} {N} f g p q i j .Σmor    =
      setSquareP (λ i j → isProp→isSet (isPropΣ-Morphism
                       (isSetCwFMorphism isSetD _ _ (cong cwfMor p) (cong cwfMor q) i j)
                       (M .TT₀.Σs) (N .TT₀.Σs)))
                    (λ j → p j .Σmor) (λ j → q j .Σmor) refl refl i j
    isSetTT₀-Morphism {M} {N} f g p q i j .⊥mor    =
      setSquareP (λ i j → isProp→isSet (isProp⊥-Morphism
                       (isSetCwFMorphism isSetD _ _ (cong cwfMor p) (cong cwfMor q) i j)
                       (M .TT₀.⊥s) (N .TT₀.⊥s)))
                    (λ j → p j .⊥mor) (λ j → q j .⊥mor) refl refl i j
    isSetTT₀-Morphism {M} {N} f g p q i j .Unitmor =
      setSquareP (λ i j → isProp→isSet (isPropUnit-Morphism
                       (isSetCwFMorphism isSetD _ _ (cong cwfMor p) (cong cwfMor q) i j)
                       (M .TT₀.Units) (N .TT₀.Units)))
                    (λ j → p j .Unitmor) (λ j → q j .Unitmor) refl refl i j
    isSetTT₀-Morphism {M} {N} f g p q i j .Boolmor =
      setSquareP (λ i j → isProp→isSet (isPropBool-Morphism
                       (isSetCwFMorphism isSetD _ _ (cong cwfMor p) (cong cwfMor q) i j)
                       (M .TT₀.Bools) (N .TT₀.Bools)))
                    (λ j → p j .Boolmor) (λ j → q j .Boolmor) refl refl i j
    isSetTT₀-Morphism {M} {N} f g p q i j .Natmor  =
      setSquareP (λ i j → isProp→isSet (isPropNat-Morphism
                       (isSetCwFMorphism isSetD _ _ (cong cwfMor p) (cong cwfMor q) i j)
                       (M .TT₀.Nats) (N .TT₀.Nats)))
                    (λ j → p j .Natmor) (λ j → q j .Natmor) refl refl i j

    isSetITT₀-Morphism : {M : ITT₀ C ℓTy ℓTm} {N : ITT₀ D ℓTy' ℓTm'} → isSet (ITT₀-Morphism M N)
    isSetITT₀-Morphism f g p q i j .coreMor =
      isSetTT₀-Morphism _ _ (cong coreMor p) (cong coreMor q) i j
    isSetITT₀-Morphism {M} {N} f g p q i j .Idmor   =
      setSquareP (λ i j → isProp→isSet (isPropId-Morphism
                       (isSetTT₀-Morphism _ _ (cong coreMor p) (cong coreMor q) i j .cwfMor)
                       (M .ITT₀.Ids) (N .ITT₀.Ids)))
                    (λ j → p j .Idmor) (λ j → q j .Idmor) refl refl i j

    isSetETT₀-Morphism : {M : ETT₀ C ℓTy ℓTm} {N : ETT₀ D ℓTy' ℓTm'} → isSet (ETT₀-Morphism M N)
    isSetETT₀-Morphism f g p q i j .coreMor =
      isSetTT₀-Morphism _ _ (cong coreMor p) (cong coreMor q) i j
    isSetETT₀-Morphism {M} {N} f g p q i j .Eqmor   =
      setSquareP (λ i j → isProp→isSet (isPropEq-Morphism
                       (isSetTT₀-Morphism _ _ (cong coreMor p) (cong coreMor q) i j .cwfMor)
                       (M .ETT₀.Eqs) (N .ETT₀.Eqs)))
                    (λ j → p j .Eqmor) (λ j → q j .Eqmor) refl refl i j

  -- The underlying morphism of CwFs
  Model-Morphism→CwF : (t : Theory) {M : Model C t ℓTy ℓTm} {N : Model D t ℓTy' ℓTm'}
                     → Model-Morphism t M N
                     → CwFMorphism C D (Model→TT₀ C t M .TT₀.cwf) (Model→TT₀ D t N .TT₀.cwf)
  Model-Morphism→CwF tt₀  f = f .cwfMor
  Model-Morphism→CwF itt₀ f = f .coreMor .cwfMor
  Model-Morphism→CwF ett₀ f = f .coreMor .cwfMor

  Model-Morphism≡ : (t : Theory) {M : Model C t ℓTy ℓTm} {N : Model D t ℓTy' ℓTm'}
                    {f g : Model-Morphism t M N}
                  → Model-Morphism→CwF t f ≡ Model-Morphism→CwF t g → f ≡ g
  Model-Morphism≡ tt₀  c = TT₀-Morphism≡ c
  Model-Morphism≡ itt₀ c = ITT₀-Morphism≡ (TT₀-Morphism≡ c)
  Model-Morphism≡ ett₀ c = ETT₀-Morphism≡ (TT₀-Morphism≡ c)

  isSetModel-Morphism : (t : Theory) → isSet (D .ob)
                      → {M : Model C t ℓTy ℓTm} {N : Model D t ℓTy' ℓTm'}
                      → isSet (Model-Morphism t M N)
  isSetModel-Morphism tt₀  isSetD = isSetTT₀-Morphism isSetD
  isSetModel-Morphism itt₀ isSetD = isSetITT₀-Morphism isSetD
  isSetModel-Morphism ett₀ isSetD = isSetETT₀-Morphism isSetD

-- | Identities

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (isSetC : isSet (C .ob)) where

  open TT₀-Morphism
  open ITT₀-Morphism
  open ETT₀-Morphism

  idTT₀ : (M : TT₀ C ℓTy ℓTm) → TT₀-Morphism M M
  idTT₀ M .cwfMor  = idCwF (M .TT₀.cwf)
  idTT₀ M .Πmor    = idΠ isSetC (M .TT₀.Πs)
  idTT₀ M .Σmor    = idΣ isSetC (M .TT₀.Σs)
  idTT₀ M .⊥mor    = id⊥ isSetC (M .TT₀.⊥s)
  idTT₀ M .Unitmor = idUnit isSetC (M .TT₀.Units)
  idTT₀ M .Boolmor = idBool isSetC (M .TT₀.Bools)
  idTT₀ M .Natmor  = idNat isSetC (M .TT₀.Nats)

  idITT₀ : (M : ITT₀ C ℓTy ℓTm) → ITT₀-Morphism M M
  idITT₀ M .coreMor = idTT₀ (M .ITT₀.core)
  idITT₀ M .Idmor   = idId isSetC (M .ITT₀.Ids)

  idETT₀ : (M : ETT₀ C ℓTy ℓTm) → ETT₀-Morphism M M
  idETT₀ M .coreMor = idTT₀ (M .ETT₀.core)
  idETT₀ M .Eqmor   = idEq isSetC (M .ETT₀.Eqs)

  idModel : (t : Theory) (M : Model C t ℓTy ℓTm) → Model-Morphism t M M
  idModel tt₀  = idTT₀
  idModel itt₀ = idITT₀
  idModel ett₀ = idETT₀

-- | Composition

module _ {ℓC ℓC' ℓD ℓD' ℓE ℓE' ℓTyX ℓTmX ℓTyY ℓTmY ℓTyZ ℓTmZ : Level}
         {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
         (isSetD : isSet (D .ob)) (isSetE : isSet (E .ob)) where

  open TT₀-Morphism
  open ITT₀-Morphism
  open ETT₀-Morphism

  -- (The morphism of CwFs is a named definition in a module with the two
  -- morphisms as parameters: with `compCwF …` in its place, checking the
  -- remaining fields takes forty times as long.)
  module _ {L : TT₀ C ℓTyX ℓTmX} {M : TT₀ D ℓTyY ℓTmY} {N : TT₀ E ℓTyZ ℓTmZ}
           (G : TT₀-Morphism M N) (F : TT₀-Morphism L M) where

    private
      GF = compCwF isSetE (G .cwfMor) (F .cwfMor)

    compTT₀ : TT₀-Morphism L N
    compTT₀ .cwfMor  = GF
    compTT₀ .Πmor    = compΠ isSetD isSetE (G .cwfMor) (F .cwfMor) (G .Πmor) (F .Πmor)
    compTT₀ .Σmor    = compΣ isSetD isSetE (G .cwfMor) (F .cwfMor) (G .Σmor) (F .Σmor)
    compTT₀ .⊥mor    = comp⊥ isSetD isSetE (G .cwfMor) (F .cwfMor) (G .⊥mor) (F .⊥mor)
    compTT₀ .Unitmor = compUnit isSetD isSetE (G .cwfMor) (F .cwfMor) (G .Unitmor) (F .Unitmor)
    compTT₀ .Boolmor = compBool isSetD isSetE (G .cwfMor) (F .cwfMor) (G .Boolmor) (F .Boolmor)
    compTT₀ .Natmor  = compNat isSetD isSetE (G .cwfMor) (F .cwfMor) (G .Natmor) (F .Natmor)

  module _ {L : ITT₀ C ℓTyX ℓTmX} {M : ITT₀ D ℓTyY ℓTmY} {N : ITT₀ E ℓTyZ ℓTmZ}
           (G : ITT₀-Morphism M N) (F : ITT₀-Morphism L M) where

    private
      GF = compTT₀ (G .coreMor) (F .coreMor)

    compITT₀ : ITT₀-Morphism L N
    compITT₀ .coreMor = GF
    compITT₀ .Idmor   =
      compId isSetD isSetE (G .coreMor .cwfMor) (F .coreMor .cwfMor) (G .Idmor) (F .Idmor)

  module _ {L : ETT₀ C ℓTyX ℓTmX} {M : ETT₀ D ℓTyY ℓTmY} {N : ETT₀ E ℓTyZ ℓTmZ}
           (G : ETT₀-Morphism M N) (F : ETT₀-Morphism L M) where

    private
      GF = compTT₀ (G .coreMor) (F .coreMor)

    compETT₀ : ETT₀-Morphism L N
    compETT₀ .coreMor = GF
    compETT₀ .Eqmor   =
      compEq isSetD isSetE (G .coreMor .cwfMor) (F .coreMor .cwfMor) (G .Eqmor) (F .Eqmor)

  compModel : (t : Theory) {L : Model C t ℓTyX ℓTmX} {M : Model D t ℓTyY ℓTmY}
              {N : Model E t ℓTyZ ℓTmZ}
            → Model-Morphism t M N → Model-Morphism t L M → Model-Morphism t L N
  compModel tt₀  = compTT₀
  compModel itt₀ = compITT₀
  compModel ett₀ = compETT₀

-- | The category

-- A model of `t` over a category whose objects form a set
record StrictModel (t : Theory) (ℓOb ℓHom ℓTy ℓTm : Level)
       : Type (ℓ-suc (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))) where
  no-eta-equality
  field
    cat     : Category ℓOb ℓHom
    isSetOb : isSet (cat .ob)
    model   : Model cat t ℓTy ℓTm

open StrictModel

module _ (t : Theory) (ℓOb ℓHom ℓTy ℓTm : Level) where

  private
    Ob = StrictModel t ℓOb ℓHom ℓTy ℓTm

    Hom : Ob → Ob → Type (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))
    Hom M N = Model-Morphism t (M .model) (N .model)

    -- (The objects are explicit: they are not determined by the morphisms.)
    idᴹ : (M : Ob) → Hom M M
    idᴹ M = idModel (M .isSetOb) t (M .model)

    compᴹ : (L M N : Ob) → Hom L M → Hom M N → Hom L N
    compᴹ L M N f g = compModel (M .isSetOb) (N .isSetOb) t g f

    ⋆IdL' : (M N : Ob) (f : Hom M N) → compᴹ M M N (idᴹ M) f ≡ f
    ⋆IdL' M N f = Model-Morphism≡ t (lem t f)
      where
        lem : (t : Theory) {M' : Model (M .cat) t ℓTy ℓTm} {N' : Model (N .cat) t ℓTy ℓTm}
              (f : Model-Morphism t M' N')
            → Model-Morphism→CwF t (compModel (M .isSetOb) (N .isSetOb) t f (idModel (M .isSetOb) t M'))
            ≡ Model-Morphism→CwF t f
        lem tt₀  f = compCwF-idR (N .isSetOb) _
        lem itt₀ f = compCwF-idR (N .isSetOb) _
        lem ett₀ f = compCwF-idR (N .isSetOb) _

    ⋆IdR' : (M N : Ob) (f : Hom M N) → compᴹ M N N f (idᴹ N) ≡ f
    ⋆IdR' M N f = Model-Morphism≡ t (lem t f)
      where
        lem : (t : Theory) {M' : Model (M .cat) t ℓTy ℓTm} {N' : Model (N .cat) t ℓTy ℓTm}
              (f : Model-Morphism t M' N')
            → Model-Morphism→CwF t (compModel (N .isSetOb) (N .isSetOb) t (idModel (N .isSetOb) t N') f)
            ≡ Model-Morphism→CwF t f
        lem tt₀  f = compCwF-idL (N .isSetOb) _
        lem itt₀ f = compCwF-idL (N .isSetOb) _
        lem ett₀ f = compCwF-idL (N .isSetOb) _

    ⋆Assoc' : (K L M N : Ob) (f : Hom K L) (g : Hom L M) (h : Hom M N)
            → compᴹ K M N (compᴹ K L M f g) h ≡ compᴹ K L N f (compᴹ L M N g h)
    ⋆Assoc' K L M N f g h = Model-Morphism≡ t (lem t f g h)
      where
        lem : (t : Theory) {K' : Model (K .cat) t ℓTy ℓTm} {L' : Model (L .cat) t ℓTy ℓTm}
              {M' : Model (M .cat) t ℓTy ℓTm} {N' : Model (N .cat) t ℓTy ℓTm}
              (f : Model-Morphism t K' L') (g : Model-Morphism t L' M') (h : Model-Morphism t M' N')
            → Model-Morphism→CwF t (compModel (M .isSetOb) (N .isSetOb) t h
                                     (compModel (L .isSetOb) (M .isSetOb) t g f))
            ≡ Model-Morphism→CwF t (compModel (L .isSetOb) (N .isSetOb) t
                                     (compModel (M .isSetOb) (N .isSetOb) t h g) f)
        lem tt₀  f g h = compCwF-assoc (M .isSetOb) (N .isSetOb) _ _ _
        lem itt₀ f g h = compCwF-assoc (M .isSetOb) (N .isSetOb) _ _ _
        lem ett₀ f g h = compCwF-assoc (M .isSetOb) (N .isSetOb) _ _ _

  -- The models of `t` over categories with a set of objects, and their morphisms
  MODELS : Category (ℓ-suc (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm)))
                    (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm))
  MODELS .ob                         = Ob
  MODELS .Hom[_,_]                   = Hom
  MODELS .id {M}                     = idᴹ M
  MODELS ._⋆_ {L} {M} {N}            = compᴹ L M N
  MODELS .⋆IdL {M} {N}               = ⋆IdL' M N
  MODELS .⋆IdR {M} {N}               = ⋆IdR' M N
  MODELS .⋆Assoc {K} {L} {M} {N}     = ⋆Assoc' K L M N
  MODELS .isSetHom {y = N}           = isSetModel-Morphism t (N .isSetOb)
