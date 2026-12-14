-- Identity and composition of morphisms of CwFs and of the structure for
-- each type former.  Composition is defined for targets whose contexts form a
-- set, which is what makes the paths of contexts irrelevant.
module ACwF.Morphism.Compose where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import ACwF.Base
open import ACwF.Pi
open import ACwF.Sigma
open import ACwF.Empty
open import ACwF.Unit
open import ACwF.Bool
open import ACwF.Nat
open import ACwF.Id
open import ACwF.Eq
open import ACwF.Morphism.Base
open import ACwF.Morphism.Pi
open import ACwF.Morphism.Sigma
open import ACwF.Morphism.Empty
open import ACwF.Morphism.Unit
open import ACwF.Morphism.Bool
open import ACwF.Morphism.Nat
open import ACwF.Morphism.Id
open import ACwF.Morphism.Eq

open Category
open Functor
open CwFMorphism

-- | CwFs whose contexts form a set

-- Dependent paths of types and terms may be moved to any path of contexts,
-- composed and split.
module Strict {ℓOb ℓHom ℓTy ℓTm : Level} {D : Category ℓOb ℓHom}
              (Y : Algebraic.CwF D ℓTy ℓTm) (isSetOb : isSet (D .ob)) where

  private
    module Y = Algebraic.CwF Y

    isSetΣTy : isSet (Σ (D .ob) Y.Ty)
    isSetΣTy = isSetΣ isSetOb Y.isSetTy

    TmΣ : Σ (D .ob) Y.Ty → Type ℓTm
    TmΣ x = Y.Tm (x .fst) (x .snd)

    variable
      Γ₀ Γ₁ Γ₂ : D .ob
      A₀ : Y.Ty Γ₀
      A₁ : Y.Ty Γ₁
      A₂ : Y.Ty Γ₂

  -- moving
  reTy : {P Q : Γ₀ ≡ Γ₁} → PathP (λ i → Y.Ty (P i)) A₀ A₁ → PathP (λ i → Y.Ty (Q i)) A₀ A₁
  reTy {A₀ = A₀} {A₁ = A₁} {P = P} {Q} =
    subst (λ r → PathP (λ i → Y.Ty (r i)) A₀ A₁) (isSetOb _ _ P Q)

  reTm : {P Q : Γ₀ ≡ Γ₁} {S : PathP (λ i → Y.Ty (P i)) A₀ A₁} {T : PathP (λ i → Y.Ty (Q i)) A₀ A₁}
         {a₀ : Y.Tm Γ₀ A₀} {a₁ : Y.Tm Γ₁ A₁}
       → PathP (λ i → Y.Tm (P i) (S i)) a₀ a₁ → PathP (λ i → Y.Tm (Q i) (T i)) a₀ a₁
  reTm {P = P} {Q} {S = S} {T} {a₀} {a₁} =
    subst (λ r → PathP (λ i → TmΣ (r i)) a₀ a₁) (isSetΣTy _ _ (λ i → P i , S i) (λ i → Q i , T i))

  -- composing
  joinTm : {P : Γ₀ ≡ Γ₁} {Q : Γ₁ ≡ Γ₂} {R : Γ₀ ≡ Γ₂}
           {S : PathP (λ i → Y.Ty (P i)) A₀ A₁} {T : PathP (λ i → Y.Ty (Q i)) A₁ A₂}
           {U : PathP (λ i → Y.Ty (R i)) A₀ A₂}
           {a₀ : Y.Tm Γ₀ A₀} {a₁ : Y.Tm Γ₁ A₁} {a₂ : Y.Tm Γ₂ A₂}
         → PathP (λ i → Y.Tm (P i) (S i)) a₀ a₁ → PathP (λ i → Y.Tm (Q i) (T i)) a₁ a₂
         → PathP (λ i → Y.Tm (R i) (U i)) a₀ a₂
  joinTm {P = P} {Q} {R} {S = S} {T} {U} {a₀} {a₂ = a₂} h k =
    subst (λ r → PathP (λ i → TmΣ (r i)) a₀ a₂)
          (isSetΣTy _ _ ((λ i → P i , S i) ∙ (λ i → Q i , T i)) (λ i → R i , U i))
          (compPathP' {B = TmΣ} {p = λ i → P i , S i} {q = λ i → Q i , T i} h k)

  -- splitting off the first step
  splitTy : {P : Γ₀ ≡ Γ₁} {Q : Γ₁ ≡ Γ₂} {R : Γ₀ ≡ Γ₂}
          → PathP (λ i → Y.Ty (P i)) A₀ A₁ → PathP (λ i → Y.Ty (R i)) A₀ A₂
          → PathP (λ i → Y.Ty (Q i)) A₁ A₂
  splitTy h k = reTy (compPathP' {B = Y.Ty} (symP h) k)

  splitTm : {P : Γ₀ ≡ Γ₁} {Q : Γ₁ ≡ Γ₂} {R : Γ₀ ≡ Γ₂}
            {S : PathP (λ i → Y.Ty (P i)) A₀ A₁} {T : PathP (λ i → Y.Ty (Q i)) A₁ A₂}
            {U : PathP (λ i → Y.Ty (R i)) A₀ A₂}
            {a₀ : Y.Tm Γ₀ A₀} {a₁ : Y.Tm Γ₁ A₁} {a₂ : Y.Tm Γ₂ A₂}
          → PathP (λ i → Y.Tm (P i) (S i)) a₀ a₁ → PathP (λ i → Y.Tm (R i) (U i)) a₀ a₂
          → PathP (λ i → Y.Tm (Q i) (T i)) a₁ a₂
  splitTm h k = joinTm (symP h) k

-- | Identities

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (X : Algebraic.CwF C ℓTy ℓTm) where

  private
    module X = Algebraic.CwF X

  idCwF : CwFMorphism C C X X
  idCwF .ctxMorph        = Id
  idCwF .tyMorph A       = A
  idCwF .tmMorph a       = a
  idCwF .preserves⟨⟩     = refl
  idCwF .preserves[]Ty σ = refl
  idCwF .preserves[]Tm σ = refl
  idCwF .preserves▹ Γ A  = refl
  idCwF .preservesp      = refl
  idCwF .preservesq      = X.reindex {e = refl} refl

-- | Composition

module _ {ℓC ℓC' ℓD ℓD' ℓE ℓE' ℓTyX ℓTmX ℓTyY ℓTmY ℓTyZ ℓTmZ : Level}
         {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
         {X : Algebraic.CwF C ℓTyX ℓTmX} {Y : Algebraic.CwF D ℓTyY ℓTmY}
         {Z : Algebraic.CwF E ℓTyZ ℓTmZ}
         (isSetE : isSet (E .ob)) (G : CwFMorphism D E Y Z) (F : CwFMorphism C D X Y) where

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module Z = Algebraic.CwF Z
    module F = CwFMorphism F
    module G = CwFMorphism G

    F₀ = F.ctxMorph .F-ob
    F₁ = F.ctxMorph .F-hom
    G₀ = G.ctxMorph .F-ob
    G₁ = G.ctxMorph .F-hom

  open Strict Z isSetE

  compCwF : CwFMorphism C E X Z
  compCwF .ctxMorph                     = G.ctxMorph ∘F F.ctxMorph
  compCwF .tyMorph A                    = G.tyMorph (F.tyMorph A)
  compCwF .tmMorph a                    = G.tmMorph (F.tmMorph a)
  compCwF .preserves⟨⟩                  = cong G₀ F.preserves⟨⟩ ∙ G.preserves⟨⟩
  compCwF .preserves[]Ty σ              =
    cong G.tyMorph (F.preserves[]Ty σ) ∙ G.preserves[]Ty (F₁ σ)
  compCwF .preserves[]Tm {Δ = Δ} σ      =
    compPathP' {B = Z.Tm (G₀ (F₀ Δ))} (congP (λ _ → G.tmMorph) (F.preserves[]Tm σ))
                                     (G.preserves[]Tm (F₁ σ))
  compCwF .preserves▹ Γ A               =
    cong G₀ (F.preserves▹ Γ A) ∙ G.preserves▹ (F₀ Γ) (F.tyMorph A)
  compCwF .preservesp {Γ}               =
    compPathP' {B = λ x → E [ x , G₀ (F₀ Γ) ]} (congP (λ _ → G₁) F.preservesp) G.preservesp
  compCwF .preservesq                   =
    joinTm (congP (λ _ → G.tmMorph) F.preservesq) G.preservesq

-- | The structure for the type formers

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} {X : Algebraic.CwF C ℓTy ℓTm}
         (isSetC : isSet (C .ob)) where

  private
    module X = Algebraic.CwF X
    I' = idCwF X
  open Strict X isSetC

  idΠ : (S : Π-Structure X) → Π-Morphism I' S S
  idΠ S .Π-Morphism.preservesΠTy A B pB         = cong (S .Π-Structure.ΠTy A) pB
  idΠ S .Π-Morphism.preserves-lam {A = A} f pB pf =
    cong (S .Π-Structure.ΠTy A) pB , λ i → Π-Structure.lam S (pf i)

  idΣ : (S : Σ-Structure X) → Σ-Morphism I' S S
  idΣ S .Σ-Morphism.preservesΣTy A B pB                 = cong (S .Σ-Structure.ΣTy A) pB
  idΣ S .Σ-Morphism.preserves-pair {A = A} a b pB pb =
      cong (S .Σ-Structure.ΣTy A) pB
    , λ i → Σ-Structure.pair S a (X.≡Tm→PathP pb (λ j → pB j X.[ X.⟨ a ⟩ ]Ty) i)

  id⊥ : (S : ⊥-Structure X) → ⊥-Morphism I' S S
  id⊥ S .⊥-Morphism.preserves⊥Ty                = refl
  id⊥ S .⊥-Morphism.preserves-⊥-elim {Γ} A {A'} pA = reTm (λ i → ⊥-Structure.⊥-elim S (pA' i))
    where
      pA' : A ≡ A'
      pA' = reTy pA

  idUnit : (S : Unit-Structure X) → Unit-Morphism I' S S
  idUnit S .Unit-Morphism.preservesUnitTy = refl

  idBool : (S : Bool-Structure X) → Bool-Morphism I' S S
  idBool S .Bool-Morphism.preservesBoolTy  = refl
  idBool S .Bool-Morphism.preserves-Btrue  = X.reflTm
  idBool S .Bool-Morphism.preserves-Bfalse = X.reflTm
  idBool S .Bool-Morphism.preserves-Bool-elim {Γ} A tf {A'} pA {tf'} pt pf =
    reTm (λ i → Bool-Structure.Bool-elim S (pA' i) (t i , f i))
    where
      module S = Bool-Structure S

      pA' : A ≡ A'
      pA' = reTy pA

      t : PathP (λ i → X.Tm Γ (pA' i X.[ X.⟨ S.Btrue ⟩ ]Ty)) (tf .fst) (tf' .fst)
      t = X.≡Tm→PathP pt _

      f : PathP (λ i → X.Tm Γ (pA' i X.[ X.⟨ S.Bfalse ⟩ ]Ty)) (tf .snd) (tf' .snd)
      f = X.≡Tm→PathP pf _

  idNat : (S : Nat-Structure X) → Nat-Morphism I' S S
  idNat S .Nat-Morphism.preservesNatTy  = refl
  idNat S .Nat-Morphism.preserves-Nzero = X.reflTm
  idNat S .Nat-Morphism.preserves-Nsuc e =
    reTm {P = refl} {S = refl} (λ _ → Nat-Structure.Nsuc S)
  idNat S .Nat-Morphism.preserves-Nat-elim {Γ} A Az As {A'} pA {Az'} pz {As'} es ps =
    reTm (λ i → S.Nat-elim (pA' i) (z i) (s i))
    where
      module S = Nat-Structure S

      pA' : A ≡ A'
      pA' = reTy pA

      z : PathP (λ i → X.Tm Γ (pA' i X.[ X.⟨ S.Nzero ⟩ ]Ty)) Az Az'
      z = X.≡Tm→PathP pz _

      s : PathP (λ i → X.Tm (Γ X.▹ S.NatTy X.▹ pA' i) (pA' i X.[ S.sucσ ]Ty)) As As'
      s = reTm ps

  idId : (S : Id-Structure X) → Id-Morphism I' S S
  idId S .Id-Morphism.preservesIdTy A a b = refl
  idId S .Id-Morphism.preserves-reflId a  = X.reflTm
  idId S .Id-Morphism.preserves-Id-elim {Γ} {A} a P d e {P'} pP {d'} pd =
    reTm (λ i → S.Id-elim a (pP' i) (d₌ i))
    where
      module S = Id-Structure S

      pP' : P ≡ P'
      pP' = reTy pP

      d₌ : PathP (λ i → X.Tm Γ (pP' i X.[ S.reflSub a ]Ty)) d d'
      d₌ = X.≡Tm→PathP pd _

  idEq : (S : Eq-Structure X) → Eq-Morphism I' S S
  idEq S .Eq-Morphism.preservesEqTy A a b = refl
  idEq S .Eq-Morphism.preserves-eqIntro e = X.reflTm

-- | The steps through the middle CwF

-- For a morphism `F`: the targets in its codomain through which a composite
-- with a morphism out of it is taken, and the paths to them (in the sense
-- of `Over F`).
module Move {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
            {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
            {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
            (F : CwFMorphism C D X Y) where

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module F = CwFMorphism F
    F₀ = F.ctxMorph .F-ob

    variable
      Γ : C .ob
      G : D .ob

  open Over F

  -- the image of a type or of a term, moved along a path
  moveTy : F₀ Γ ≡ G → X.Ty Γ → Y.Ty G
  moveTy d A = subst Y.Ty d (F.tyMorph A)

  moveTyᴾ : (d : F₀ Γ ≡ G) (A : X.Ty Γ) → TyR d A (moveTy d A)
  moveTyᴾ d A = subst-filler Y.Ty d (F.tyMorph A)

  moveTm : (d : F₀ Γ ≡ G) {A : X.Ty Γ} {AM : Y.Ty G} → TyR d A AM → X.Tm Γ A → Y.Tm G AM
  moveTm d Aᴾ a = transport (λ i → Y.Tm (d i) (Aᴾ i)) (F.tmMorph a)

  moveTmᴾ : (d : F₀ Γ ≡ G) {A : X.Ty Γ} {AM : Y.Ty G} (Aᴾ : TyR d A AM) (a : X.Tm Γ A)
          → PathP (λ i → Y.Tm (d i) (Aᴾ i)) (F.tmMorph a) (moveTm d Aᴾ a)
  moveTmᴾ d Aᴾ a = transport-filler (λ i → Y.Tm (d i) (Aᴾ i)) (F.tmMorph a)

  -- the image of a term, retyped
  retype : {T : X.Ty Γ} {TM : Y.Ty (F₀ Γ)} → F.tyMorph T ≡ TM → X.Tm Γ T → Y.Tm (F₀ Γ) TM
  retype e a = subst (Y.Tm _) e (F.tmMorph a)

  retype≡ : {T : X.Ty Γ} {TM : Y.Ty (F₀ Γ)} (e : F.tyMorph T ≡ TM) (a : X.Tm Γ T)
          → F.tmMorph a Y.≡Tm retype e a
  retype≡ e a = Y.symTm (Y.subst≡Tm e (F.tmMorph a))

  -- types and terms over an extended context
  ▹moveTyᴾ : (Γ : C .ob) (A : X.Ty Γ) (B : X.Ty (Γ X.▹ A))
           → TyR (F.preserves▹ Γ A) B (moveTy (F.preserves▹ Γ A) B)
  ▹moveTyᴾ Γ A B = moveTyᴾ (F.preserves▹ Γ A) B

  ▹moveTmᴾ : (Γ : C .ob) (A : X.Ty Γ) {B : X.Ty (Γ X.▹ A)} (b : X.Tm (Γ X.▹ A) B)
           → PathP (λ i → Y.Tm (F.preserves▹ Γ A i) (▹moveTyᴾ Γ A B i)) (F.tmMorph b)
                   (moveTm (F.preserves▹ Γ A) (▹moveTyᴾ Γ A B) b)
  ▹moveTmᴾ Γ A {B} b = moveTmᴾ (F.preserves▹ Γ A) (▹moveTyᴾ Γ A B) b

  -- instantiating the moved type
  [⟨⟩]moveTy : (Γ : C .ob) (A : X.Ty Γ) (B : X.Ty (Γ X.▹ A)) (a : X.Tm Γ A)
             → F.tyMorph (B X.[ X.⟨ a ⟩ ]Ty) ≡ moveTy (F.preserves▹ Γ A) B Y.[ Y.⟨ F.tmMorph a ⟩ ]Ty
  [⟨⟩]moveTy Γ A B a =
    []TyR (∙refl (λ e → PathP (λ i → Y.Ty (e i)) (F.tyMorph B) (moveTy (F.preserves▹ Γ A) B))
                 (▹moveTyᴾ Γ A B))
          (⟨⟩R a _ refl _ refl _ Y.reflTm)

  module BoolStep {SX : Bool-Structure X} {SY : Bool-Structure Y} (FB : Bool-Morphism F SX SY) where

    private
      module SX = Bool-Structure SX
      module SY = Bool-Structure SY

    Boolᴾ : {Γ : C .ob} → TyR refl (SX.BoolTy {Γ}) SY.BoolTy
    Boolᴾ = FB .Bool-Morphism.preservesBoolTy

    motiveᴾ : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.BoolTy)) → TyR (▹R refl Boolᴾ) A (moveTy (▹R refl Boolᴾ) A)
    motiveᴾ Γ A = moveTyᴾ (▹R refl Boolᴾ) A

    trueTy : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.BoolTy))
           → F.tyMorph (A X.[ X.⟨ SX.Btrue ⟩ ]Ty) ≡ moveTy (▹R refl Boolᴾ) A Y.[ Y.⟨ SY.Btrue ⟩ ]Ty
    trueTy Γ A =
      []TyR (motiveᴾ Γ A) (⟨⟩R SX.Btrue _ refl _ Boolᴾ _ (FB .Bool-Morphism.preserves-Btrue))

    falseTy : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.BoolTy))
            → F.tyMorph (A X.[ X.⟨ SX.Bfalse ⟩ ]Ty) ≡ moveTy (▹R refl Boolᴾ) A Y.[ Y.⟨ SY.Bfalse ⟩ ]Ty
    falseTy Γ A =
      []TyR (motiveᴾ Γ A) (⟨⟩R SX.Bfalse _ refl _ Boolᴾ _ (FB .Bool-Morphism.preserves-Bfalse))

  module NatStep {SX : Nat-Structure X} {SY : Nat-Structure Y} (FN : Nat-Morphism F SX SY) where

    private
      module SX = Nat-Structure SX
      module SY = Nat-Structure SY

    Natᴾ : {Γ : C .ob} → TyR refl (SX.NatTy {Γ}) SY.NatTy
    Natᴾ = FN .Nat-Morphism.preservesNatTy

    -- the weakened natural numbers
    wkᴾ : (Γ : C .ob) → TyR (▹R refl Natᴾ) (SX.NatTy {Γ} X.[ X.p ]Ty) (SY.NatTy Y.[ Y.p ]Ty)
    wkᴾ Γ = []TyR Natᴾ (pR SX.NatTy _ refl _ Natᴾ)

    motiveᴾ : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.NatTy)) → TyR (▹R refl Natᴾ) A (moveTy (▹R refl Natᴾ) A)
    motiveᴾ Γ A = moveTyᴾ (▹R refl Natᴾ) A

    zeroTy : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.NatTy))
           → F.tyMorph (A X.[ X.⟨ SX.Nzero ⟩ ]Ty) ≡ moveTy (▹R refl Natᴾ) A Y.[ Y.⟨ SY.Nzero ⟩ ]Ty
    zeroTy Γ A =
      []TyR (motiveᴾ Γ A) (⟨⟩R SX.Nzero _ refl _ Natᴾ _ (FN .Nat-Morphism.preserves-Nzero))

    suc⁺ᴾ : (Γ : C .ob) → SubR (▹R refl Natᴾ) (▹R refl Natᴾ) (SX.suc⁺ {Γ}) SY.suc⁺
    suc⁺ᴾ Γ = ⟪⟫R X.p SX.Nsuc _ refl _ Natᴾ _ (▹R refl Natᴾ) _ (pR SX.NatTy _ refl _ Natᴾ) _
                  (wkᴾ Γ , FN .Nat-Morphism.preserves-Nsuc (wkᴾ Γ))

    -- the successor case
    sucTy : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.NatTy))
          → TyR (▹R (▹R refl Natᴾ) (motiveᴾ Γ A)) (A X.[ SX.sucσ ]Ty)
                (moveTy (▹R refl Natᴾ) A Y.[ SY.sucσ ]Ty)
    sucTy Γ A = []TyR (motiveᴾ Γ A) (⋆R (pR A _ (▹R refl Natᴾ) _ (motiveᴾ Γ A)) (suc⁺ᴾ Γ))

    sucᴾ : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.NatTy)) (As : X.Tm (Γ X.▹ SX.NatTy X.▹ A) (A X.[ SX.sucσ ]Ty))
         → PathP (λ i → Y.Tm (▹R (▹R refl Natᴾ) (motiveᴾ Γ A) i) (sucTy Γ A i)) (F.tmMorph As)
                 (moveTm (▹R (▹R refl Natᴾ) (motiveᴾ Γ A)) (sucTy Γ A) As)
    sucᴾ Γ A As = moveTmᴾ (▹R (▹R refl Natᴾ) (motiveᴾ Γ A)) (sucTy Γ A) As

  module IdStep {SX : Id-Structure X} {SY : Id-Structure Y} (FI : Id-Morphism F SX SY) where

    private
      module SX = Id-Structure SX
      module SY = Id-Structure SY

    -- the identity type with a free endpoint
    fromᴾ : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A)
          → TyR (F.preserves▹ Γ A) (SX.IdTy (A X.[ X.p ]Ty) (a X.[ X.p ]Tm) X.q)
                (SY.IdTy (F.tyMorph A Y.[ Y.p ]Ty) (F.tmMorph a Y.[ Y.p ]Tm) Y.q)
    fromᴾ Γ A a = unTy (IdFromR F SX SY FI refl refl Y.reflTm)

    ctxᴾ : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A) → F₀ (SX.IdCtx A a) ≡ SY.IdCtx (F.tyMorph A) (F.tmMorph a)
    ctxᴾ Γ A a = ▹R (F.preserves▹ Γ A) (fromᴾ Γ A a)

    motiveᴾ : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A) (P : X.Ty (SX.IdCtx A a))
            → TyR (ctxᴾ Γ A a) P (moveTy (ctxᴾ Γ A a) P)
    motiveᴾ Γ A a P = moveTyᴾ (ctxᴾ Γ A a) P

    reflSubᴾ : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A)
             → SubR refl (ctxᴾ Γ A a) (SX.reflSub a) (SY.reflSub (F.tmMorph a))
    reflSubᴾ Γ A a =
      ⟪⟫R X.⟨ a ⟩ (SX.reflId' a) _ (F.preserves▹ Γ A) _ (fromᴾ Γ A a) _ refl _ F.preserves⟨ a ⟩ _
          (      Y.symTm (F.tmMorph≡Tm (SX.reflId≡reflId' a))
           Y.∙Tm FI .Id-Morphism.preserves-reflId a
           Y.∙Tm SY.reflId≡reflId' (F.tmMorph a))

    methodTy : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A) (P : X.Ty (SX.IdCtx A a))
             → F.tyMorph (P X.[ SX.reflSub a ]Ty)
             ≡ moveTy (ctxᴾ Γ A a) P Y.[ SY.reflSub (F.tmMorph a) ]Ty
    methodTy Γ A a P = []TyR (motiveᴾ Γ A a P) (reflSubᴾ Γ A a)

-- | Composites of the structure

module _ {ℓC ℓC' ℓD ℓD' ℓE ℓE' ℓTyX ℓTmX ℓTyY ℓTmY ℓTyZ ℓTmZ : Level}
         {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
         {X : Algebraic.CwF C ℓTyX ℓTmX} {Y : Algebraic.CwF D ℓTyY ℓTmY}
         {Z : Algebraic.CwF E ℓTyZ ℓTmZ}
         (isSetE : isSet (E .ob))
         (G : CwFMorphism D E Y Z) (F : CwFMorphism C D X Y) where

  private
    module Z = Algebraic.CwF Z
    module F = CwFMorphism F
    module G = CwFMorphism G
    module MF = Move F

    GF = compCwF isSetE G F

  open Strict Z isSetE

  module _ {SX : Π-Structure X} {SY : Π-Structure Y} {SZ : Π-Structure Z} where

    compΠ : Π-Morphism G SY SZ → Π-Morphism F SX SY → Π-Morphism GF SX SZ
    compΠ GΠ FΠ .Π-Morphism.preservesΠTy {Γ} A B pB =
        cong G.tyMorph (FΠ .Π-Morphism.preservesΠTy A B (MF.▹moveTyᴾ Γ A B))
      ∙ GΠ .Π-Morphism.preservesΠTy (F.tyMorph A) _
          (splitTy (congP (λ _ → G.tyMorph) (MF.▹moveTyᴾ Γ A B)) pB)
    compΠ GΠ FΠ .Π-Morphism.preserves-lam {Γ} {A} {B} f pB pf =
        G.tmMorph≡Tm (FΠ .Π-Morphism.preserves-lam f (MF.▹moveTyᴾ Γ A B) (MF.▹moveTmᴾ Γ A f))
      Z.∙Tm GΠ .Π-Morphism.preserves-lam _
              (splitTy (congP (λ _ → G.tyMorph) (MF.▹moveTyᴾ Γ A B)) pB)
              (splitTm (congP (λ _ → G.tmMorph) (MF.▹moveTmᴾ Γ A f)) pf)

  module _ {SX : Σ-Structure X} {SY : Σ-Structure Y} {SZ : Σ-Structure Z} where

    compΣ : Σ-Morphism G SY SZ → Σ-Morphism F SX SY → Σ-Morphism GF SX SZ
    compΣ GΣ FΣ .Σ-Morphism.preservesΣTy {Γ} A B pB =
        cong G.tyMorph (FΣ .Σ-Morphism.preservesΣTy A B (MF.▹moveTyᴾ Γ A B))
      ∙ GΣ .Σ-Morphism.preservesΣTy (F.tyMorph A) _
          (splitTy (congP (λ _ → G.tyMorph) (MF.▹moveTyᴾ Γ A B)) pB)
    compΣ GΣ FΣ .Σ-Morphism.preserves-pair {Γ} {A} {B} a b pB pb =
        G.tmMorph≡Tm (FΣ .Σ-Morphism.preserves-pair a b (MF.▹moveTyᴾ Γ A B)
                        (MF.retype≡ (MF.[⟨⟩]moveTy Γ A B a) b))
      Z.∙Tm GΣ .Σ-Morphism.preserves-pair (F.tmMorph a) _
              (splitTy (congP (λ _ → G.tyMorph) (MF.▹moveTyᴾ Γ A B)) pB)
              (Z.symTm (G.tmMorph≡Tm (MF.retype≡ (MF.[⟨⟩]moveTy Γ A B a) b)) Z.∙Tm pb)

  module _ {SX : ⊥-Structure X} {SY : ⊥-Structure Y} {SZ : ⊥-Structure Z} where

    comp⊥ : ⊥-Morphism G SY SZ → ⊥-Morphism F SX SY → ⊥-Morphism GF SX SZ
    comp⊥ G⊥ F⊥ .⊥-Morphism.preserves⊥Ty =
      cong G.tyMorph (F⊥ .⊥-Morphism.preserves⊥Ty) ∙ G⊥ .⊥-Morphism.preserves⊥Ty
    comp⊥ G⊥ F⊥ .⊥-Morphism.preserves-⊥-elim {Γ} A pA =
      joinTm (congP (λ _ → G.tmMorph)
                    (F⊥ .⊥-Morphism.preserves-⊥-elim A (MF.moveTyᴾ (⊥-Morphism.preserves▹⊥ F⊥ Γ) A)))
             (G⊥ .⊥-Morphism.preserves-⊥-elim _
                (splitTy (congP (λ _ → G.tyMorph) (MF.moveTyᴾ (⊥-Morphism.preserves▹⊥ F⊥ Γ) A)) pA))

  module _ {SX : Unit-Structure X} {SY : Unit-Structure Y} {SZ : Unit-Structure Z} where

    compUnit : Unit-Morphism G SY SZ → Unit-Morphism F SX SY → Unit-Morphism GF SX SZ
    compUnit GU FU .Unit-Morphism.preservesUnitTy =
      cong G.tyMorph (FU .Unit-Morphism.preservesUnitTy) ∙ GU .Unit-Morphism.preservesUnitTy

  module _ {SX : Bool-Structure X} {SY : Bool-Structure Y} {SZ : Bool-Structure Z}
           (GB : Bool-Morphism G SY SZ) (FB : Bool-Morphism F SX SY) where

    private
      module B = MF.BoolStep FB

    compBool : Bool-Morphism GF SX SZ
    compBool .Bool-Morphism.preservesBoolTy =
      cong G.tyMorph (FB .Bool-Morphism.preservesBoolTy) ∙ GB .Bool-Morphism.preservesBoolTy
    compBool .Bool-Morphism.preserves-Btrue =
      G.tmMorph≡Tm (FB .Bool-Morphism.preserves-Btrue) Z.∙Tm GB .Bool-Morphism.preserves-Btrue
    compBool .Bool-Morphism.preserves-Bfalse =
      G.tmMorph≡Tm (FB .Bool-Morphism.preserves-Bfalse) Z.∙Tm GB .Bool-Morphism.preserves-Bfalse
    compBool .Bool-Morphism.preserves-Bool-elim {Γ} A tf pA pt pf =
      joinTm (congP (λ _ → G.tmMorph)
                    (FB .Bool-Morphism.preserves-Bool-elim A tf (B.motiveᴾ Γ A)
                       (MF.retype≡ (B.trueTy Γ A) (tf .fst))
                       (MF.retype≡ (B.falseTy Γ A) (tf .snd))))
             (GB .Bool-Morphism.preserves-Bool-elim _ _
                (splitTy (congP (λ _ → G.tyMorph) (B.motiveᴾ Γ A)) pA)
                (Z.symTm (G.tmMorph≡Tm (MF.retype≡ (B.trueTy Γ A) (tf .fst))) Z.∙Tm pt)
                (Z.symTm (G.tmMorph≡Tm (MF.retype≡ (B.falseTy Γ A) (tf .snd))) Z.∙Tm pf))

  module _ {SX : Nat-Structure X} {SY : Nat-Structure Y} {SZ : Nat-Structure Z}
           (GN : Nat-Morphism G SY SZ) (FN : Nat-Morphism F SX SY) where

    private
      module N = MF.NatStep FN
      module NG = Move.NatStep G GN

    compNat : Nat-Morphism GF SX SZ
    compNat .Nat-Morphism.preservesNatTy =
      cong G.tyMorph (FN .Nat-Morphism.preservesNatTy) ∙ GN .Nat-Morphism.preservesNatTy
    compNat .Nat-Morphism.preserves-Nzero =
      G.tmMorph≡Tm (FN .Nat-Morphism.preserves-Nzero) Z.∙Tm GN .Nat-Morphism.preserves-Nzero
    compNat .Nat-Morphism.preserves-Nsuc {Γ} e =
      joinTm (congP (λ _ → G.tmMorph) (FN .Nat-Morphism.preserves-Nsuc (N.wkᴾ Γ)))
             (GN .Nat-Morphism.preserves-Nsuc (NG.wkᴾ (F.ctxMorph .F-ob Γ)))
    compNat .Nat-Morphism.preserves-Nat-elim {Γ} A Az As pA pz es ps =
      joinTm (congP (λ _ → G.tmMorph)
                    (FN .Nat-Morphism.preserves-Nat-elim A Az As (N.motiveᴾ Γ A)
                       (MF.retype≡ (N.zeroTy Γ A) Az)
                       (N.sucTy Γ A)
                       (N.sucᴾ Γ A As)))
             (GN .Nat-Morphism.preserves-Nat-elim _ _ _
                (splitTy (congP (λ _ → G.tyMorph) (N.motiveᴾ Γ A)) pA)
                (Z.symTm (G.tmMorph≡Tm (MF.retype≡ (N.zeroTy Γ A) Az)) Z.∙Tm pz)
                (splitTy (congP (λ _ → G.tyMorph) (N.sucTy Γ A)) es)
                (splitTm (congP (λ _ → G.tmMorph)
                                (N.sucᴾ Γ A As))
                         ps))

  module _ {SX : Id-Structure X} {SY : Id-Structure Y} {SZ : Id-Structure Z}
           (GI : Id-Morphism G SY SZ) (FI : Id-Morphism F SX SY) where

    private
      module I = MF.IdStep FI

    compId : Id-Morphism GF SX SZ
    compId .Id-Morphism.preservesIdTy A a b =
      cong G.tyMorph (FI .Id-Morphism.preservesIdTy A a b)
      ∙ GI .Id-Morphism.preservesIdTy (F.tyMorph A) (F.tmMorph a) (F.tmMorph b)
    compId .Id-Morphism.preserves-reflId a =
      G.tmMorph≡Tm (FI .Id-Morphism.preserves-reflId a)
      Z.∙Tm GI .Id-Morphism.preserves-reflId (F.tmMorph a)
    compId .Id-Morphism.preserves-Id-elim {Γ} {A} a P d e pP pd =
      joinTm (congP (λ _ → G.tmMorph)
                    (FI .Id-Morphism.preserves-Id-elim a P d (I.fromᴾ Γ A a) (I.motiveᴾ Γ A a P)
                       (MF.retype≡ (I.methodTy Γ A a P) d)))
             (GI .Id-Morphism.preserves-Id-elim (F.tmMorph a) _ _
                (splitTy (congP (λ _ → G.tyMorph) (I.fromᴾ Γ A a)) e)
                (splitTy (congP (λ _ → G.tyMorph) (I.motiveᴾ Γ A a P)) pP)
                (Z.symTm (G.tmMorph≡Tm (MF.retype≡ (I.methodTy Γ A a P) d)) Z.∙Tm pd))

  module _ {SX : Eq-Structure X} {SY : Eq-Structure Y} {SZ : Eq-Structure Z} where

    compEq : Eq-Morphism G SY SZ → Eq-Morphism F SX SY → Eq-Morphism GF SX SZ
    compEq GE FE .Eq-Morphism.preservesEqTy A a b =
      cong G.tyMorph (FE .Eq-Morphism.preservesEqTy A a b)
      ∙ GE .Eq-Morphism.preservesEqTy (F.tyMorph A) (F.tmMorph a) (F.tmMorph b)
    compEq GE FE .Eq-Morphism.preserves-eqIntro e =
      G.tmMorph≡Tm (FE .Eq-Morphism.preserves-eqIntro e)
      Z.∙Tm GE .Eq-Morphism.preserves-eqIntro (cong F.tmMorph e)
