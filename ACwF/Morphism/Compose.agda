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
open import ACwF.Morphism.Relation

open Category
open Functor
open CwFMorphism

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

-- For a morphism into a CwF whose contexts form a set: the targets in that
-- CwF through which a composite is taken, and the paths to them.  (Separate
-- modules with few parameters, as this is where the terms are built.)

module _ {ℓOb ℓHom ℓOb' ℓHom' ℓTy ℓTm ℓTy' ℓTm' : Level}
         {C : Category ℓOb ℓHom} {D : Category ℓOb' ℓHom'}
         {X : Algebraic.CwF C ℓTy ℓTm} {Y : Algebraic.CwF D ℓTy' ℓTm'}
         (F : CwFMorphism C D X Y) (isSetD : isSet (D .ob)) where

  private
    module X = Algebraic.CwF X
    module Y = Algebraic.CwF Y
    module F = CwFMorphism F
    F₀ = F.ctxMorph .F-ob

  open Rel F isSetD
  open Strict Y isSetD using (reTy ; reHom)

  module BoolStep {SX : Bool-Structure X} {SY : Bool-Structure Y} (FB : Bool-Morphism F SX SY) where

    private
      module SX = Bool-Structure SX
      module SY = Bool-Structure SY

    Boolᴾ : {Γ : C .ob} → TyR refl (SX.BoolTy {Γ}) SY.BoolTy
    Boolᴾ = FB .Bool-Morphism.preservesBoolTy

    motiveᴾ : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.BoolTy)) → TyR (▹ᴾ refl Boolᴾ) A (moveTy (▹ᴾ refl Boolᴾ) A)
    motiveᴾ Γ A = moveTyᴾ (▹ᴾ refl Boolᴾ) A

    trueTy : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.BoolTy))
           → F.tyMorph (A X.[ X.⟨ SX.Btrue ⟩ ]Ty) ≡ moveTy (▹ᴾ refl Boolᴾ) A Y.[ Y.⟨ SY.Btrue ⟩ ]Ty
    trueTy Γ A =
      []Tyᴾ (motiveᴾ Γ A) (⟨⟩ᴾ refl Boolᴾ (Y.≡Tm→PathP (FB .Bool-Morphism.preserves-Btrue) Boolᴾ))

    falseTy : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.BoolTy))
            → F.tyMorph (A X.[ X.⟨ SX.Bfalse ⟩ ]Ty) ≡ moveTy (▹ᴾ refl Boolᴾ) A Y.[ Y.⟨ SY.Bfalse ⟩ ]Ty
    falseTy Γ A =
      []Tyᴾ (motiveᴾ Γ A) (⟨⟩ᴾ refl Boolᴾ (Y.≡Tm→PathP (FB .Bool-Morphism.preserves-Bfalse) Boolᴾ))

  module NatStep {SX : Nat-Structure X} {SY : Nat-Structure Y} (FN : Nat-Morphism F SX SY) where

    private
      module SX = Nat-Structure SX
      module SY = Nat-Structure SY

    Natᴾ : {Γ : C .ob} → TyR refl (SX.NatTy {Γ}) SY.NatTy
    Natᴾ = FN .Nat-Morphism.preservesNatTy

    -- the weakened natural numbers
    wkᴾ : (Γ : C .ob) → TyR (▹ᴾ refl Natᴾ) (SX.NatTy {Γ} X.[ X.p ]Ty) (SY.NatTy Y.[ Y.p ]Ty)
    wkᴾ Γ = []Tyᴾ Natᴾ (pᴾ refl Natᴾ)

    motiveᴾ : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.NatTy)) → TyR (▹ᴾ refl Natᴾ) A (moveTy (▹ᴾ refl Natᴾ) A)
    motiveᴾ Γ A = moveTyᴾ (▹ᴾ refl Natᴾ) A

    zeroTy : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.NatTy))
           → F.tyMorph (A X.[ X.⟨ SX.Nzero ⟩ ]Ty) ≡ moveTy (▹ᴾ refl Natᴾ) A Y.[ Y.⟨ SY.Nzero ⟩ ]Ty
    zeroTy Γ A =
      []Tyᴾ (motiveᴾ Γ A) (⟨⟩ᴾ refl Natᴾ (Y.≡Tm→PathP (FN .Nat-Morphism.preserves-Nzero) Natᴾ))

    suc⁺ᴾ : (Γ : C .ob) → SubR (▹ᴾ refl Natᴾ) (▹ᴾ refl Natᴾ) (SX.suc⁺ {Γ}) SY.suc⁺
    suc⁺ᴾ Γ = ⟪⟫ᴾ refl Natᴾ (▹ᴾ refl Natᴾ) (pᴾ refl Natᴾ) (FN .Nat-Morphism.preserves-Nsuc (wkᴾ Γ))

    sucTy : (Γ : C .ob) (A : X.Ty (Γ X.▹ SX.NatTy))
          → TyR (▹ᴾ (▹ᴾ refl Natᴾ) (motiveᴾ Γ A)) (A X.[ SX.sucσ ]Ty)
                (moveTy (▹ᴾ refl Natᴾ) A Y.[ SY.sucσ ]Ty)
    sucTy Γ A = []Tyᴾ (motiveᴾ Γ A) (⋆ᴾ (pᴾ (▹ᴾ refl Natᴾ) (motiveᴾ Γ A)) (suc⁺ᴾ Γ))

  module IdStep {SX : Id-Structure X} {SY : Id-Structure Y} (FI : Id-Morphism F SX SY) where

    private
      module SX = Id-Structure SX
      module SY = Id-Structure SY

    -- the identity type with a free endpoint
    fromᴾ : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A)
          → TyR (F.preserves▹ Γ A) (SX.IdTy (A X.[ X.p ]Ty) (a X.[ X.p ]Tm) X.q)
                (SY.IdTy (F.tyMorph A Y.[ Y.p ]Ty) (F.tmMorph a Y.[ Y.p ]Tm) Y.q)
    fromᴾ Γ A a = reTy (FI .Id-Morphism.preservesIdTy _ _ _
                          ◁ (λ i → SY.IdTy ([]Tyᴾ {Γᴾ = refl} refl (pᴾ refl refl) i)
                                           ([]Tmᴾ {Γᴾ = refl} {Aᴾ = refl} {a = a} refl (pᴾ refl refl) i)
                                           (qᴾ refl {A = A} refl i)))

    ctxᴾ : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A) → F₀ (SX.IdCtx A a) ≡ SY.IdCtx (F.tyMorph A) (F.tmMorph a)
    ctxᴾ Γ A a = ▹ᴾ (F.preserves▹ Γ A) (fromᴾ Γ A a)

    motiveᴾ : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A) (P : X.Ty (SX.IdCtx A a))
            → TyR (ctxᴾ Γ A a) P (moveTy (ctxᴾ Γ A a) P)
    motiveᴾ Γ A a P = moveTyᴾ (ctxᴾ Γ A a) P

    reflSubᴾ : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A)
             → SubR refl (ctxᴾ Γ A a) (SX.reflSub a) (SY.reflSub (F.tmMorph a))
    reflSubᴾ Γ A a =
      ⟪⟫ᴾ (F.preserves▹ Γ A) (fromᴾ Γ A a) refl (reHom (⟨⟩ᴾ {a = a} refl refl refl))
          (Y.≡Tm→PathP ( Y.symTm (F.tmMorph≡Tm (SX.reflId≡reflId' a))
                        Y.∙Tm FI .Id-Morphism.preserves-reflId a
                        Y.∙Tm SY.reflId≡reflId' (F.tmMorph a)) _)

    methodTy : (Γ : C .ob) (A : X.Ty Γ) (a : X.Tm Γ A) (P : X.Ty (SX.IdCtx A a))
             → F.tyMorph (P X.[ SX.reflSub a ]Ty)
             ≡ moveTy (ctxᴾ Γ A a) P Y.[ SY.reflSub (F.tmMorph a) ]Ty
    methodTy Γ A a P = []Tyᴾ (motiveᴾ Γ A a P) (reflSubᴾ Γ A a)

-- | Composites of the structure

module _ {ℓC ℓC' ℓD ℓD' ℓE ℓE' ℓTyX ℓTmX ℓTyY ℓTmY ℓTyZ ℓTmZ : Level}
         {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
         {X : Algebraic.CwF C ℓTyX ℓTmX} {Y : Algebraic.CwF D ℓTyY ℓTmY}
         {Z : Algebraic.CwF E ℓTyZ ℓTmZ}
         (isSetD : isSet (D .ob)) (isSetE : isSet (E .ob))
         (G : CwFMorphism D E Y Z) (F : CwFMorphism C D X Y) where

  private
    module Z = Algebraic.CwF Z
    module F = CwFMorphism F
    module G = CwFMorphism G
    module RF = Rel F isSetD
    module SY' = Strict Y isSetD

    GF = compCwF isSetE G F

  open Strict Z isSetE

  module _ {SX : Π-Structure X} {SY : Π-Structure Y} {SZ : Π-Structure Z} where

    compΠ : Π-Morphism G SY SZ → Π-Morphism F SX SY → Π-Morphism GF SX SZ
    compΠ GΠ FΠ .Π-Morphism.preservesΠTy {Γ} A B pB =
        cong G.tyMorph (FΠ .Π-Morphism.preservesΠTy A B (RF.▹moveTyᴾ Γ A B))
      ∙ GΠ .Π-Morphism.preservesΠTy (F.tyMorph A) _
          (splitTy (congP (λ _ → G.tyMorph) (RF.▹moveTyᴾ Γ A B)) pB)
    compΠ GΠ FΠ .Π-Morphism.preserves-lam {Γ} {A} {B} f pB pf =
        G.tmMorph≡Tm (FΠ .Π-Morphism.preserves-lam f (RF.▹moveTyᴾ Γ A B) (RF.▹moveTmᴾ Γ A f))
      Z.∙Tm GΠ .Π-Morphism.preserves-lam _
              (splitTy (congP (λ _ → G.tyMorph) (RF.▹moveTyᴾ Γ A B)) pB)
              (splitTm (congP (λ _ → G.tmMorph) (RF.▹moveTmᴾ Γ A f)) pf)

  module _ {SX : Σ-Structure X} {SY : Σ-Structure Y} {SZ : Σ-Structure Z} where

    compΣ : Σ-Morphism G SY SZ → Σ-Morphism F SX SY → Σ-Morphism GF SX SZ
    compΣ GΣ FΣ .Σ-Morphism.preservesΣTy {Γ} A B pB =
        cong G.tyMorph (FΣ .Σ-Morphism.preservesΣTy A B (RF.▹moveTyᴾ Γ A B))
      ∙ GΣ .Σ-Morphism.preservesΣTy (F.tyMorph A) _
          (splitTy (congP (λ _ → G.tyMorph) (RF.▹moveTyᴾ Γ A B)) pB)
    compΣ GΣ FΣ .Σ-Morphism.preserves-pair {Γ} {A} {B} a b pB pb =
        G.tmMorph≡Tm (FΣ .Σ-Morphism.preserves-pair a b (RF.▹moveTyᴾ Γ A B)
                        (SY'.retype≡ (RF.[⟨⟩]moveTy Γ A B a) (F.tmMorph b)))
      Z.∙Tm GΣ .Σ-Morphism.preserves-pair (F.tmMorph a) _
              (splitTy (congP (λ _ → G.tyMorph) (RF.▹moveTyᴾ Γ A B)) pB)
              (Z.symTm (G.tmMorph≡Tm (SY'.retype≡ (RF.[⟨⟩]moveTy Γ A B a) (F.tmMorph b))) Z.∙Tm pb)

  module _ {SX : ⊥-Structure X} {SY : ⊥-Structure Y} {SZ : ⊥-Structure Z} where

    comp⊥ : ⊥-Morphism G SY SZ → ⊥-Morphism F SX SY → ⊥-Morphism GF SX SZ
    comp⊥ G⊥ F⊥ .⊥-Morphism.preserves⊥Ty =
      cong G.tyMorph (F⊥ .⊥-Morphism.preserves⊥Ty) ∙ G⊥ .⊥-Morphism.preserves⊥Ty
    comp⊥ G⊥ F⊥ .⊥-Morphism.preserves-⊥-elim {Γ} A pA =
      joinTm (congP (λ _ → G.tmMorph)
                    (F⊥ .⊥-Morphism.preserves-⊥-elim A (RF.moveTyᴾ (⊥-Morphism.preserves▹⊥ F⊥ Γ) A)))
             (G⊥ .⊥-Morphism.preserves-⊥-elim _
                (splitTy (congP (λ _ → G.tyMorph) (RF.moveTyᴾ (⊥-Morphism.preserves▹⊥ F⊥ Γ) A)) pA))

  module _ {SX : Unit-Structure X} {SY : Unit-Structure Y} {SZ : Unit-Structure Z} where

    compUnit : Unit-Morphism G SY SZ → Unit-Morphism F SX SY → Unit-Morphism GF SX SZ
    compUnit GU FU .Unit-Morphism.preservesUnitTy =
      cong G.tyMorph (FU .Unit-Morphism.preservesUnitTy) ∙ GU .Unit-Morphism.preservesUnitTy

  module _ {SX : Bool-Structure X} {SY : Bool-Structure Y} {SZ : Bool-Structure Z}
           (GB : Bool-Morphism G SY SZ) (FB : Bool-Morphism F SX SY) where

    private
      module B = BoolStep F isSetD FB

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
                       (SY'.retype≡ (B.trueTy Γ A) (F.tmMorph (tf .fst)))
                       (SY'.retype≡ (B.falseTy Γ A) (F.tmMorph (tf .snd)))))
             (GB .Bool-Morphism.preserves-Bool-elim _ _
                (splitTy (congP (λ _ → G.tyMorph) (B.motiveᴾ Γ A)) pA)
                (Z.symTm (G.tmMorph≡Tm (SY'.retype≡ (B.trueTy Γ A) (F.tmMorph (tf .fst)))) Z.∙Tm pt)
                (Z.symTm (G.tmMorph≡Tm (SY'.retype≡ (B.falseTy Γ A) (F.tmMorph (tf .snd)))) Z.∙Tm pf))

  module _ {SX : Nat-Structure X} {SY : Nat-Structure Y} {SZ : Nat-Structure Z}
           (GN : Nat-Morphism G SY SZ) (FN : Nat-Morphism F SX SY) where

    private
      module N = NatStep F isSetD FN
      module NG = NatStep G isSetE GN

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
                       (SY'.retype≡ (N.zeroTy Γ A) (F.tmMorph Az))
                       (N.sucTy Γ A)
                       (RF.moveTmᴾ (RF.▹ᴾ (RF.▹ᴾ refl N.Natᴾ) (N.motiveᴾ Γ A)) (N.sucTy Γ A) As)))
             (GN .Nat-Morphism.preserves-Nat-elim _ _ _
                (splitTy (congP (λ _ → G.tyMorph) (N.motiveᴾ Γ A)) pA)
                (Z.symTm (G.tmMorph≡Tm (SY'.retype≡ (N.zeroTy Γ A) (F.tmMorph Az))) Z.∙Tm pz)
                (splitTy (congP (λ _ → G.tyMorph) (N.sucTy Γ A)) es)
                (splitTm (congP (λ _ → G.tmMorph)
                                (RF.moveTmᴾ (RF.▹ᴾ (RF.▹ᴾ refl N.Natᴾ) (N.motiveᴾ Γ A)) (N.sucTy Γ A) As))
                         ps))

  module _ {SX : Id-Structure X} {SY : Id-Structure Y} {SZ : Id-Structure Z}
           (GI : Id-Morphism G SY SZ) (FI : Id-Morphism F SX SY) where

    private
      module I = IdStep F isSetD FI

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
                       (SY'.retype≡ (I.methodTy Γ A a P) (F.tmMorph d))))
             (GI .Id-Morphism.preserves-Id-elim (F.tmMorph a) _ _
                (splitTy (congP (λ _ → G.tyMorph) (I.fromᴾ Γ A a)) e)
                (splitTy (congP (λ _ → G.tyMorph) (I.motiveᴾ Γ A a P)) pP)
                (Z.symTm (G.tmMorph≡Tm (SY'.retype≡ (I.methodTy Γ A a P) (F.tmMorph d))) Z.∙Tm pd))

  module _ {SX : Eq-Structure X} {SY : Eq-Structure Y} {SZ : Eq-Structure Z} where

    compEq : Eq-Morphism G SY SZ → Eq-Morphism F SX SY → Eq-Morphism GF SX SZ
    compEq GE FE .Eq-Morphism.preservesEqTy A a b =
      cong G.tyMorph (FE .Eq-Morphism.preservesEqTy A a b)
      ∙ GE .Eq-Morphism.preservesEqTy (F.tyMorph A) (F.tmMorph a) (F.tmMorph b)
    compEq GE FE .Eq-Morphism.preserves-eqIntro e =
      G.tmMorph≡Tm (FE .Eq-Morphism.preserves-eqIntro e)
      Z.∙Tm GE .Eq-Morphism.preserves-eqIntro (cong F.tmMorph e)
