-- The syntactic model is initial
open import CwF.Models using (TypeFormers)

module Syntax.Initial (fs : TypeFormers) where

open import Agda.Primitive using (_⊔_)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

open import Cubical.Data.Sigma

open import CwF.Base
open import CwF.Pi
open import CwF.PiWithoutEta
open import CwF.Sigma
open import CwF.Empty
open import CwF.Unit
open import CwF.Bool
open import CwF.Nat
open import CwF.Eq
open import CwF.Id
open import CwF.Models
open import CwF.StrictMorphism.Base
open import CwF.StrictMorphism.Pi
open import CwF.StrictMorphism.PiWithoutEta
open import CwF.StrictMorphism.Sigma
open import CwF.StrictMorphism.Empty
open import CwF.StrictMorphism.Unit
open import CwF.StrictMorphism.Bool
open import CwF.StrictMorphism.Nat
open import CwF.StrictMorphism.Eq
open import CwF.StrictMorphism.Id
open import CwF.StrictMorphism.Models
open import CwF.Instances.Syn fs

open import Syntax.Base fs
open import Syntax.Recursor fs
open import Syntax.ElimProp fs

-- | Every morphism out of the syntax is the interpretation

module Uniqueness {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom}
                  (N : Model C fs ℓTy ℓTm) (K : Model-Morphism fs Syn N) where

  open Model N renaming (cwf to M)
  open Model-Morphism K renaming (cwfMor to F)

  private
    module C  = Category C
    module M  = Algebraic.CwF M
    module S  = Algebraic.CwF SynCwF
    module F  = CwFMorphism F

  open Functor

  private
    F₀ : Con → C.ob
    F₀ = F.ctxMorph .F-ob

    F₁ : {Γ Δ : Con} → Subst Δ Γ → C [ F₀ Δ , F₀ Γ ]
    F₁ = F.ctxMorph .F-hom

  private
    variable
      Γ Δ Θ : Con
      G GΔ GΘ : C.ob

  TyR : (Γᴾ : F₀ Γ ≡ G) (A : Ty Γ) (AM : M.Ty G) → Type ℓTy
  TyR Γᴾ A AM = PathP (λ i → M.Ty (Γᴾ i)) (F.tyMorph A) AM

  SubR : (Δᴾ : F₀ Δ ≡ GΔ) (Γᴾ : F₀ Γ ≡ G) (σ : Subst Δ Γ) (σM : C [ GΔ , G ]) → Type ℓHom
  SubR Δᴾ Γᴾ σ σM = PathP (λ i → C [ Δᴾ i , Γᴾ i ]) (F₁ σ) σM

  TmR : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} (a : Tm Γ A) {AM : M.Ty G} (aM : M.Tm G AM)
      → Type (ℓTy ⊔ ℓTm)
  TmR Γᴾ a aM = F.tmMorph a M.≡Tm[ Γᴾ ] aM

  -- context extension
  ▹R : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} → TyR Γᴾ A AM → F₀ (Γ ▹ A) ≡ G M.▹ AM
  ▹R {Γ = Γ} Γᴾ {A} Aᴾ = F.preserves▹ Γ A ∙ (λ i → Γᴾ i M.▹ Aᴾ i)

  -- Over constant paths ▹R is a path followed by refl
  ∙refl : {ℓ : Level} {x y : C.ob} {d : x ≡ y} (P : x ≡ y → Type ℓ) → P d → P (d ∙ refl)
  ∙refl {d = d} P = subst P (rUnit d)

  unTy : {x y : C.ob} {d : x ≡ y} {S : M.Ty x} {T : M.Ty y}
       → PathP (λ i → M.Ty ((d ∙ refl) i)) S T → PathP (λ i → M.Ty (d i)) S T
  unTy {d = d} {S} {T} = subst (λ e → PathP (λ i → M.Ty (e i)) S T) (sym (rUnit d))

  unTm : {x y : C.ob} {d : x ≡ y} {S : M.Ty x} {T : M.Ty y} {a : M.Tm x S} {b : M.Tm y T}
       → a M.≡Tm[ d ∙ refl ] b → a M.≡Tm[ d ] b
  unTm {d = d} {a = a} {b} = subst (λ e → a M.≡Tm[ e ] b) (sym (rUnit d))

  -- Types form a set, so a statement about a path between two types holds
  -- for all of them if it holds for one
  canon : {ℓ : Level} {x : C.ob} {S T : M.Ty x} (c : S ≡ T) (P : S ≡ T → Type ℓ)
        → P c → (e : S ≡ T) → P e
  canon c P u e = subst P (M.isSetTy _ _ _ c e) u

  opaque
    idR : (Γᴾ : F₀ Γ ≡ G) → SubR Γᴾ Γᴾ id (C.id)
    idR Γᴾ = F.ctxMorph .F-id ◁ (λ i → C.id {Γᴾ i})

    ⋆R : {Θᴾ : F₀ Θ ≡ GΘ} {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G}
         {τ : Subst Θ Δ} {τM : C [ GΘ , GΔ ]} {σ : Subst Δ Γ} {σM : C [ GΔ , G ]}
       → SubR Θᴾ Δᴾ τ τM → SubR Δᴾ Γᴾ σ σM → SubR Θᴾ Γᴾ (σ ∘ τ) (τM ⋆⟨ C ⟩ σM)
    ⋆R {τ = τ} {σ = σ} τᴾ σᴾ = F.ctxMorph .F-seq τ σ ◁ (λ i → τᴾ i ⋆⟨ C ⟩ σᴾ i)

    []TyR : {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G} {σ : Subst Δ Γ} {σM : C [ GΔ , G ]}
            {A : Ty Γ} {AM : M.Ty G}
          → TyR Γᴾ A AM → SubR Δᴾ Γᴾ σ σM → TyR Δᴾ (A [ σ ]Ty) (AM M.[ σM ]Ty)
    []TyR {σ = σ} Aᴾ σᴾ = F.preserves[]Ty σ ◁ (λ i → Aᴾ i M.[ σᴾ i ]Ty)

    []TmR : {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G} {σ : Subst Δ Γ} {σM : C [ GΔ , G ]}
            {A : Ty Γ} {a : Tm Γ A} {AM : M.Ty G} {aM : M.Tm G AM}
          → TmR Γᴾ a aM → SubR Δᴾ Γᴾ σ σM → TmR Δᴾ (a [ σ ]Tm) (aM M.[ σM ]Tm)
    []TmR {σ = σ} {a = a} (S , h) σᴾ =
      (F.preserves[]Ty σ , F.preserves[]Tm σ)
      M.◁Tm ((λ i → S i M.[ σᴾ i ]Ty) , (λ i → h i M.[ σᴾ i ]Tm))

    pR : (A : Ty Γ) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
       → SubR (▹R Γᴾ Aᴾ) Γᴾ p M.p
    pR {Γ = Γ} A = J> J> ∙refl (λ e → PathP (λ i → C [ e i , F₀ Γ ]) (F₁ p) M.p) F.preservesp

    qR : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyR Γᴾ A AM) → TmR (▹R Γᴾ Aᴾ) q M.q
    qR {Γ = Γ} Γᴾ {A} Aᴾ =
      M._∙Tm[]_ {e = F.preserves▹ Γ A} {e' = λ i → Γᴾ i M.▹ Aᴾ i}
        ((F.preserves[]Ty p ◁ (λ j → F.tyMorph A M.[ F.preservesp j ]Ty)) , F.preservesq)
        ((λ i → Aᴾ i M.[ M.p ]Ty) , (λ i → M.q {A = Aᴾ i}))

    ⟨⟩R : {A : Ty Γ} (a : Tm Γ A) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G)
          (Aᴾ : TyR Γᴾ A AM) (aM : M.Tm G AM)
        → TmR Γᴾ a aM → SubR Γᴾ (▹R Γᴾ Aᴾ) ⟨ a ⟩ M.⟨ aM ⟩
    ⟨⟩R {Γ = Γ} {A} a = J> J> λ aM aᴾ → at aM (M.≡Tm→≡ aᴾ)
      where
        at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
           → SubR refl (▹R refl refl) ⟨ a ⟩ M.⟨ aM ⟩
        at = J> ∙refl (λ e → PathP (λ i → C [ F₀ Γ , e i ]) (F₁ ⟨ a ⟩) M.⟨ F.tmMorph a ⟩)
                      F.preserves⟨ a ⟩

    ⁺R : (A : Ty Γ) (σ : Subst Δ Γ) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G)
         (Aᴾ : TyR Γᴾ A AM) (GΔ : C.ob) (Δᴾ : F₀ Δ ≡ GΔ) (σM : C [ GΔ , G ])
         (σᴾ : SubR Δᴾ Γᴾ σ σM) (Tᴾ : TyR Δᴾ (A [ σ ]Ty) (AM M.[ σM ]Ty))
       → SubR (▹R Δᴾ Tᴾ) (▹R Γᴾ Aᴾ) (σ ⁺) (M._⁺ σM)
    ⁺R {Γ = Γ} {Δ = Δ} A σ =
      J> J> J> J>
        canon (F.preserves[]Ty σ)
              (λ Tᴾ → SubR (▹R refl Tᴾ) (▹R refl refl) (σ ⁺) (M._⁺ (F₁ σ)))
              (∙refl (λ e → PathP (λ i → C [ ▹R refl {A [ σ ]Ty} (F.preserves[]Ty σ) i , e i ])
                                  (F₁ (σ ⁺)) (M._⁺ (F₁ σ)))
                     (F.preserves⁺ σ))

    ⟪⟫R : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty)) (G : C.ob)
          (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM) (GΔ : C.ob) (Δᴾ : F₀ Δ ≡ GΔ)
          (σM : C [ GΔ , G ]) (σᴾ : SubR Δᴾ Γᴾ σ σM) (aM : M.Tm GΔ (AM M.[ σM ]Ty))
        → TmR Δᴾ a aM → SubR Δᴾ (▹R Γᴾ Aᴾ) (⟪ σ , a ⟫) (M.⟪_,_⟫ σM aM)
    ⟪⟫R {Γ = Γ} {Δ = Δ} σ a =
      J> J> J> J> λ aM aᴾ →
        ∙refl (λ e → PathP (λ i → C [ F₀ Δ , e i ]) (F₁ (⟪ σ , a ⟫)) (M.⟪_,_⟫ (F₁ σ) aM))
              (F.preserves⟪⟫ σ a aᴾ)

    -- a term that is equal to the variable
    qVar : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyR Γᴾ A AM)
           {S : Ty (Γ ▹ A)} {x : Tm (Γ ▹ A) S} {SM : M.Ty (G M.▹ AM)}
           {xM : M.Tm (G M.▹ AM) SM}
         → x S.≡Tm q → xM M.≡Tm M.q → TmR (▹R Γᴾ Aᴾ) x xM
    qVar Γᴾ Aᴾ e eM = F.tmMorph≡Tm e M.◁Tm (qR Γᴾ Aᴾ M.▷Tm M.symTm eM)

  opaque
    !R : (Γᴾ : F₀ Γ ≡ G) → SubR Γᴾ F.preserves⟨⟩ ! (M.⟨⟩ .snd G .fst)
    !R Γᴾ = toPathP (isContr→isProp (M.⟨⟩ .snd _) _ _)

  -- | The unit type

  module _ (w : has Unit-type) where

    private
      module MU = Unit-Structure (str Unit-type w)
      module FU = Unit-Morphism (mor Unit-type w)

    opaque
      UnitR : (Γᴾ : F₀ Γ ≡ G) → TyR Γᴾ (UnitTy w) MU.UnitTy
      UnitR Γᴾ = FU.preservesUnitTy ◁ (λ i → MU.UnitTy {Γᴾ i})

      -- both sides are terms of (a type equal to) the (unit {w = w}) type
      unitR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) → TmR Γᴾ (unit {w = w}) MU.unit
      unitR = J> (      M.symTm (M.subst≡Tm FU.preservesUnitTy (F.tmMorph (unit {w = w})))
                  M.∙Tm M.≡→≡Tm (MU.Unitη _))

  -- | The empty type

  module _ (w : has ⊥-type) where

    private
      module M⊥ = ⊥-Structure (str ⊥-type w)
      module F⊥ = ⊥-Morphism (mor ⊥-type w)

    opaque
      ⊥R : (Γᴾ : F₀ Γ ≡ G) → TyR Γᴾ (⊥Ty w) M⊥.⊥Ty
      ⊥R Γᴾ = F⊥.preserves⊥Ty ◁ (λ i → M⊥.⊥Ty {Γᴾ i})

      ⊥-elimR : (A : Ty (Γ ▹ ⊥Ty w)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (Tᴾ : TyR Γᴾ (⊥Ty w) M⊥.⊥Ty)
                (AM : M.Ty (G M.▹ M⊥.⊥Ty)) → TyR (▹R Γᴾ Tᴾ) A AM
              → TmR (▹R Γᴾ Tᴾ) (⊥-elim A) (M⊥.⊥-elim AM)
      ⊥-elimR A = J> λ Tᴾ AM Aᴾ → Aᴾ , F⊥.preserves-⊥-elim A Tᴾ Aᴾ

  -- | The booleans

  module _ (w : has Bool-type) where

    private
      module MB = Bool-Structure (str Bool-type w)
      module FB = Bool-Morphism (mor Bool-type w)

    opaque
      BoolR : (Γᴾ : F₀ Γ ≡ G) → TyR Γᴾ (BoolTy w) MB.BoolTy
      BoolR Γᴾ = FB.preservesBoolTy ◁ (λ i → MB.BoolTy {Γᴾ i})

      trueR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) → TmR Γᴾ (Btrue {w = w}) MB.Btrue
      trueR = J> FB.preserves-Btrue

      falseR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) → TmR Γᴾ (Bfalse {w = w}) MB.Bfalse
      falseR = J> FB.preserves-Bfalse

      Bool-elimR : (A : Ty (Γ ▹ BoolTy w)) (t : Tm Γ (A [ ⟨ Btrue {w = w} ⟩ ]Ty))
                   (f : Tm Γ (A [ ⟨ Bfalse {w = w} ⟩ ]Ty))
                   (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (Tᴾ : TyR Γᴾ (BoolTy w) MB.BoolTy)
                   (AM : M.Ty (G M.▹ MB.BoolTy)) → TyR (▹R Γᴾ Tᴾ) A AM
                 → (tM : M.Tm G (AM M.[ M.⟨ MB.Btrue ⟩ ]Ty)) → TmR Γᴾ t tM
                 → (fM : M.Tm G (AM M.[ M.⟨ MB.Bfalse ⟩ ]Ty)) → TmR Γᴾ f fM
                 → TmR (▹R Γᴾ Tᴾ) (Bool-elim A t f) (MB.Bool-elim AM (tM , fM))
      Bool-elimR A t f =
        J> λ Tᴾ AM Aᴾ tM tᴾ fM fᴾ → Aᴾ , FB.preserves-Bool-elim A (t , f) Tᴾ Aᴾ tᴾ fᴾ

  -- | The natural numbers

  module _ (w : has Nat-type) where

    private
      module MN = Nat-Structure (str Nat-type w)
      module FN = Nat-Morphism (mor Nat-type w)

    opaque
      NatR : (Γᴾ : F₀ Γ ≡ G) → TyR Γᴾ (NatTy w) MN.NatTy
      NatR Γᴾ = FN.preservesNatTy ◁ (λ i → MN.NatTy {Γᴾ i})

      zeroR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) → TmR Γᴾ (Nzero {w = w}) MN.Nzero
      zeroR = J> FN.preserves-Nzero

      sucR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (Tᴾ : TyR Γᴾ (NatTy w) MN.NatTy)
           → TmR (▹R Γᴾ Tᴾ) (Nsuc {w = w}) MN.Nsuc
      sucR {Γ = Γ} = J> λ Tᴾ → e Tᴾ , FN.preserves-Nsuc Tᴾ (e Tᴾ)
        where
          e : (Tᴾ : TyR refl (NatTy w) MN.NatTy)
            → TyR (▹R refl Tᴾ) (NatTy {Γ} w [ p ]Ty) (MN.NatTy M.[ M.p ]Ty)
          e Tᴾ = []TyR Tᴾ (pR (NatTy w) _ refl _ Tᴾ)

      Nat-elimR : (A : Ty (Γ ▹ NatTy w)) (Az : Tm Γ (A [ ⟨ Nzero {w = w} ⟩ ]Ty))
                  (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
                  (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (Tᴾ : TyR Γᴾ (NatTy w) MN.NatTy)
                  (AM : M.Ty (G M.▹ MN.NatTy)) (Aᴾ : TyR (▹R Γᴾ Tᴾ) A AM)
                  (AzM : M.Tm G (AM M.[ M.⟨ MN.Nzero ⟩ ]Ty)) → TmR Γᴾ Az AzM
                → (AsM : M.Tm (G M.▹ MN.NatTy M.▹ AM) (AM M.[ MN.sucσ ]Ty))
                → TmR (▹R (▹R Γᴾ Tᴾ) Aᴾ) As AsM
                → TmR (▹R Γᴾ Tᴾ) (Nat-elim A Az As) (MN.Nat-elim AM AzM AsM)
      Nat-elimR A Az As =
        J> λ Tᴾ AM Aᴾ AzM zᴾ AsM sᴾ →
          Aᴾ , FN.preserves-Nat-elim A Az As Tᴾ Aᴾ zᴾ (sᴾ .fst) (sᴾ .snd)

  -- | Π-types

  module _ (w : has Π-types) where

    private
      module MΠ = Π-Structure (str Π-types w)
      module FΠ = Π-Morphism (mor Π-types w)

    opaque
      ΠR : (A : Ty Γ) (B : Ty (Γ ▹ A)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
           (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM → TyR Γᴾ (ΠTy w A B) (MΠ.ΠTy AM BM)
      ΠR A B = J> J> λ BM Bᴾ → FΠ.preservesΠTy A B (unTy Bᴾ)

      lamR : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (G : C.ob) (Γᴾ : F₀ Γ ≡ G)
             (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM) {BM : M.Ty (G M.▹ AM)} (fM : M.Tm (G M.▹ AM) BM)
           → TmR (▹R Γᴾ Aᴾ) f fM → TmR Γᴾ (lam {w = w} f) (MΠ.lam fM)
      lamR f = J> J> λ fM fᴾ → FΠ.preserves-lam f (unTm fᴾ .fst) (unTm fᴾ .snd)

      -- app is preserved because lam is, and they are inverse
      appR : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΠTy w A B)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G)
             (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM) (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM
           → (tM : M.Tm G (MΠ.ΠTy AM BM)) → TmR Γᴾ t tM → TmR (▹R Γᴾ Aᴾ) (app t) (MΠ.app tM)
      appR {Γ = Γ} {A} {B} t = J> J> λ BM Bᴾ tM tᴾ →
        let -- the image of app t, moved to the type BM
            Bᴾ' = unTy Bᴾ
            u   = transport (λ i → M.Tm (F.preserves▹ Γ A i) (Bᴾ' i)) (F.tmMorph (app t))
            uᴾ  = transport-filler (λ i → M.Tm (F.preserves▹ Γ A i) (Bᴾ' i)) (F.tmMorph (app t))
            l : MΠ.lam u ≡ tM
            l = M.≡Tm→≡ (      M.symTm (FΠ.preserves-lam (app t) Bᴾ' uᴾ)
                         M.∙Tm M.≡→≡Tm (cong F.tmMorph (Πη t))
                         M.∙Tm tᴾ)
        in ∙refl (λ e → F.tmMorph (app t) M.≡Tm[ e ] MΠ.app tM)
                 ((Bᴾ' , uᴾ) M.▷Tm M.≡→≡Tm (sym (MΠ.Πβ u) ∙ cong MΠ.app l))

  -- | Π-types without η

  module _ (w : has Π-types-without-η) where

    private
      module MP = ΠWithoutEta-Structure (str Π-types-without-η w)
      module FP = ΠWithoutEta-Morphism (mor Π-types-without-η w)

    opaque
      Π⁻R : (A : Ty Γ) (B : Ty (Γ ▹ A)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
            (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM → TyR Γᴾ (Π⁻Ty w A B) (MP.ΠTy AM BM)
      Π⁻R A B = J> J> λ BM Bᴾ → FP.preservesΠTy A B (unTy Bᴾ)

      lam⁻R : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (G : C.ob) (Γᴾ : F₀ Γ ≡ G)
              (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM) {BM : M.Ty (G M.▹ AM)} (fM : M.Tm (G M.▹ AM) BM)
            → TmR (▹R Γᴾ Aᴾ) f fM → TmR Γᴾ (lam⁻ {w = w} f) (MP.lam fM)
      lam⁻R f = J> J> λ fM fᴾ → FP.preserves-lam f (unTm fᴾ .fst) (unTm fᴾ .snd)

      -- here app is preserved by assumption
      app⁻R : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (Π⁻Ty w A B)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G)
              (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM) (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM
            → (tM : M.Tm G (MP.ΠTy AM BM)) → TmR Γᴾ t tM → TmR (▹R Γᴾ Aᴾ) (app⁻ t) (MP.app tM)
      app⁻R t = J> J> λ BM Bᴾ tM tᴾ →
        ∙refl (λ e → F.tmMorph (app⁻ t) M.≡Tm[ e ] MP.app tM)
              (unTy Bᴾ , FP.preserves-app t (unTy Bᴾ) tᴾ)

  -- | Σ-types

  module _ (w : has Σ-types) where

    private
      module MΣ = Σ-Structure (str Σ-types w)
      module FΣ = Σ-Morphism (mor Σ-types w)

    opaque
      ΣR : (A : Ty Γ) (B : Ty (Γ ▹ A)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
           (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM → TyR Γᴾ (ΣTy w A B) (MΣ.ΣTy AM BM)
      ΣR A B = J> J> λ BM Bᴾ → FΣ.preservesΣTy A B (unTy Bᴾ)

      pairR : {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
              (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
              (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM
            → (aM : M.Tm G AM) → TmR Γᴾ a aM → (bM : M.Tm G (BM M.[ M.⟨ aM ⟩ ]Ty)) → TmR Γᴾ b bM
            → TmR Γᴾ (pair {w = w} a b) (MΣ.pair aM bM)
      pairR {Γ = Γ} {A} {B} a b = J> J> λ BM Bᴾ aM aᴾ → at BM Bᴾ aM (M.≡Tm→≡ aᴾ)
        where
          at : (BM : M.Ty (F₀ Γ M.▹ F.tyMorph A)) → TyR (▹R refl refl) B BM
             → (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
             → (bM : M.Tm (F₀ Γ) (BM M.[ M.⟨ aM ⟩ ]Ty)) → TmR refl b bM
             → TmR refl (pair {w = w} a b) (MΣ.pair aM bM)
          at BM Bᴾ = J> λ bM bᴾ → FΣ.preserves-pair a b (unTy Bᴾ) bᴾ

      -- The projections are preserved because pairing is, and they are inverse
      πR : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy w A B)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G)
           (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM) (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM
         → (tM : M.Tm G (MΣ.ΣTy AM BM)) → TmR Γᴾ t tM
         → TmR Γᴾ (π₁ t) (MΣ.π₁ tM) × TmR Γᴾ (π₂ t) (MΣ.π₂ tM)
      πR {Γ = Γ} {A} {B} t = J> J> λ BM Bᴾ tM tᴾ →
        let a  = F.tmMorph (π₁ t)
            -- the image of π₂ t, moved to the type BM [ ⟨ a ⟩ ]
            e  = []TyR Bᴾ (⟨⟩R (π₁ t) _ refl _ refl a M.reflTm)
            b  = subst (M.Tm (F₀ Γ)) e (F.tmMorph (π₂ t))
            bᴾ = M.symTm (M.subst≡Tm e (F.tmMorph (π₂ t)))
            l : MΣ.pair a b ≡ tM
            l = M.≡Tm→≡ (      M.symTm (FΣ.preserves-pair (π₁ t) (π₂ t) (unTy Bᴾ) bᴾ)
                         M.∙Tm M.≡→≡Tm (cong F.tmMorph (Ση t))
                         M.∙Tm tᴾ)
            β = MΣ.Σβ a b
        in M.≡→≡Tm (cong fst (sym β) ∙ cong MΣ.π₁ l)
         , (      bᴾ
            M.∙Tm ((λ i → BM M.[ M.⟨ β (~ i) .fst ⟩ ]Ty) , (λ i → β (~ i) .snd))
            M.∙Tm ((λ i → BM M.[ M.⟨ MΣ.π₁ (l i) ⟩ ]Ty) , (λ i → MΣ.π₂ (l i))))

  -- | Equality types

  module _ (w : has Eq-types) where

    private
      module E   = Eq-Structure (str Eq-types w)
      module FEq = Eq-Morphism (mor Eq-types w)

    opaque
      EqR : (A : Ty Γ) (a b : Tm Γ A) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) → TyR Γᴾ A AM
          → (aM : M.Tm G AM) → TmR Γᴾ a aM → (bM : M.Tm G AM) → TmR Γᴾ b bM
          → TyR Γᴾ (EqTy w A a b) (E.EqTy AM aM bM)
      EqR {Γ = Γ} A a b = J> J> λ aM aᴾ bM bᴾ → at aM (M.≡Tm→≡ aᴾ) bM (M.≡Tm→≡ bᴾ)
        where
          at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
             → (bM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph b ≡ bM
             → TyR refl (EqTy w A a b) (E.EqTy (F.tyMorph A) aM bM)
          at = J> J> FEq.preservesEqTy A a b

      reflEqR : {A : Ty Γ} (a : Tm Γ A) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) → TyR Γᴾ A AM
              → (aM : M.Tm G AM) → TmR Γᴾ a aM
              → TmR Γᴾ (reflEq {w = w} a) (E.eqIntro {a = aM} refl)
      reflEqR {Γ = Γ} {A} a = J> J> λ aM aᴾ → at aM (M.≡Tm→≡ aᴾ)
        where
          at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
             → TmR refl (reflEq {w = w} a) (E.eqIntro {a = aM} refl)
          at = J> (      F.tmMorph≡Tm (S.symTm (eqIntroS≡ w {a = a} refl))
                   M.∙Tm FEq.preserves-eqIntro {a = a} refl)

  -- | Identity types

  module _ (w : has Id-types) where

    private
      module I   = Id-Structure (str Id-types w)
      module FId = Id-Morphism (mor Id-types w)
      module SI  = Id-Structure (SynId w)

    opaque
      IdR : (A : Ty Γ) (a b : Tm Γ A) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) → TyR Γᴾ A AM
          → (aM : M.Tm G AM) → TmR Γᴾ a aM → (bM : M.Tm G AM) → TmR Γᴾ b bM
          → TyR Γᴾ (SI.IdTy A a b) (I.IdTy AM aM bM)
      IdR {Γ} A a b = J> J> λ aM aᴾ bM bᴾ → at aM (M.≡Tm→≡ aᴾ) bM (M.≡Tm→≡ bᴾ)
        where
          at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
             → (bM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph b ≡ bM
             → TyR refl (SI.IdTy A a b) (I.IdTy (F.tyMorph A) aM bM)
          at = J> J> FId.preservesIdTy A a b

    -- the type of paths from a
    IdFromR : {G : C.ob} (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyR Γᴾ A AM)
              {a : Tm Γ A} {aM : M.Tm G AM} → TmR Γᴾ a aM
            → TyR (▹R Γᴾ Aᴾ) (SI.IdTy (A [ p ]Ty) (a [ p ]Tm) q)
                  (I.IdTy (AM M.[ M.p ]Ty) (aM M.[ M.p ]Tm) M.q)
    IdFromR Γᴾ {A} Aᴾ {a} aᴾ =
      IdR (A [ p ]Ty) (a [ p ]Tm) q _ (▹R Γᴾ Aᴾ) _ ([]TyR Aᴾ (pR A _ Γᴾ _ Aᴾ))
           _ ([]TmR aᴾ (pR A _ Γᴾ _ Aᴾ)) _ (qR Γᴾ Aᴾ)

    opaque
      reflIdR : {A : Ty Γ} (a : Tm Γ A) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) → TyR Γᴾ A AM
              → (aM : M.Tm G AM) → TmR Γᴾ a aM
              → TmR Γᴾ (reflId {w = w} a) (I.reflId aM) × TmR Γᴾ (reflId' {w = w} a) (I.reflId' aM)
      reflIdR {Γ = Γ} {A} a = J> J> λ aM aᴾ → at aM (M.≡Tm→≡ aᴾ)
        where
          at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
             → TmR refl (reflId {w = w} a) (I.reflId aM)
             × TmR refl (reflId' {w = w} a) (I.reflId' aM)
          at = J> ( FId.preserves-reflId a
                  ,       M.symTm (F.tmMorph≡Tm (SI.reflId≡reflId' a))
                    M.∙Tm FId.preserves-reflId a
                    M.∙Tm I.reflId≡reflId' (F.tmMorph a))

    opaque
      Id-elimR : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx w A a)) (d : Tm Γ (P [ reflSub a ]Ty))
                 (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
                 (aM : M.Tm G AM) → TmR Γᴾ a aM
               → (Eᴾ : TyR (▹R Γᴾ Aᴾ) (IdFrom w a) (I.IdTy (AM M.[ M.p ]Ty) (aM M.[ M.p ]Tm) M.q))
                 (PM : M.Ty (I.IdCtx AM aM)) (Pᴾ : TyR (▹R (▹R Γᴾ Aᴾ) Eᴾ) P PM)
                 (dM : M.Tm G (PM M.[ I.reflSub aM ]Ty)) → TmR Γᴾ d dM
               → TmR (▹R (▹R Γᴾ Aᴾ) Eᴾ) (Id-elim a P d) (I.Id-elim aM PM dM)
      Id-elimR {Γ = Γ} {A} a P d = J> J> λ aM aᴾ → at aM (M.≡Tm→≡ aᴾ)
        where
          aF : M.Tm (F₀ Γ) (F.tyMorph A)
          aF = F.tmMorph a

          EM : M.Ty (F₀ Γ M.▹ F.tyMorph A)
          EM = I.IdTy (F.tyMorph A M.[ M.p ]Ty) (aF M.[ M.p ]Tm) M.q

          -- for any path in the place of preserves▹ Γ A ∙ refl
          Goal : F₀ (Γ ▹ A) ≡ F₀ Γ M.▹ F.tyMorph A → Type (ℓTy ⊔ ℓTm)
          Goal c = (Eᴾ : PathP (λ i → M.Ty (c i)) (F.tyMorph (IdFrom w a)) EM)
                   (PM : M.Ty (I.IdCtx (F.tyMorph A) aF))
                   (Pᴾ : PathP (λ i → M.Ty ((F.preserves▹ (Γ ▹ A) (IdFrom w a)
                                             ∙ (λ i → c i M.▹ Eᴾ i)) i))
                               (F.tyMorph P) PM)
                   (dM : M.Tm (F₀ Γ) (PM M.[ I.reflSub aF ]Ty)) → TmR refl d dM
                 → F.tmMorph (Id-elim a P d)
                   M.≡Tm[ F.preserves▹ (Γ ▹ A) (IdFrom w a) ∙ (λ i → c i M.▹ Eᴾ i) ]
                   I.Id-elim aF PM dM

          at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
             → (Eᴾ : TyR (▹R refl refl) (IdFrom w a)
                         (I.IdTy (F.tyMorph A M.[ M.p ]Ty) (aM M.[ M.p ]Tm) M.q))
               (PM : M.Ty (I.IdCtx (F.tyMorph A) aM)) (Pᴾ : TyR (▹R (▹R refl refl) Eᴾ) P PM)
               (dM : M.Tm (F₀ Γ) (PM M.[ I.reflSub aM ]Ty)) → TmR refl d dM
             → TmR (▹R (▹R refl refl) Eᴾ) (Id-elim a P d) (I.Id-elim aM PM dM)
          at = J> ∙refl Goal (λ Eᴾ PM Pᴾ dM dᴾ →
                 Pᴾ , FId.preserves-Id-elim a P d Eᴾ Pᴾ dᴾ)

  -- | The induction

  -- The statements with the interpretation filled in form a motive for the
  -- induction principle of the syntax and the cases above are its methods.
  private
    ⟦_⟧Con' = ⟦_⟧Con N
    ⟦_⟧Subst' = ⟦_⟧Subst N
    ⟦_⟧Ty' = ⟦_⟧Ty N
    ⟦_⟧Tm' = ⟦_⟧Tm N

  motive : Motive ℓOb ℓHom ℓTy (ℓTy ⊔ ℓTm)
  motive .Motive.PC       Γ       = F₀ Γ ≡ ⟦ Γ ⟧Con'
  motive .Motive.PS       Δᴾ Γᴾ σ = SubR Δᴾ Γᴾ σ ⟦ σ ⟧Subst'
  motive .Motive.PT       Γᴾ A    = TyR Γᴾ A ⟦ A ⟧Ty'
  motive .Motive.Pt       Γᴾ a    = TmR Γᴾ a ⟦ a ⟧Tm'
  motive .Motive.isPropPS = isOfHLevelPathP' 1 C.isSetHom _ _
  motive .Motive.isPropPT = isOfHLevelPathP' 1 (M.isSetTy _) _ _
  motive .Motive.isPropPt =
    isPropΣ (isOfHLevelPathP' 1 (M.isSetTy _) _ _) λ _ → isOfHLevelPathP' 1 (M.isSetTm _ _) _ _

  methods : Methods motive
  methods .Methods.εᴹ                             = F.preserves⟨⟩
  methods .Methods.▹ᴹ Γᴾ Aᴾ                       = ▹R Γᴾ Aᴾ
  methods .Methods.idᴹ Γᴾ                         = idR Γᴾ
  methods .Methods.∘ᴹ Θᴾ Δᴾ Γᴾ σᴾ σ'ᴾ             = ⋆R σ'ᴾ σᴾ
  methods .Methods.!ᴹ Γᴾ                          = !R Γᴾ
  methods .Methods.pᴹ {A = A} Γᴾ Aᴾ               = pR A _ Γᴾ _ Aᴾ
  methods .Methods.[]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ              = []TyR Aᴾ σᴾ
  methods .Methods.⁺ᴹ Δᴾ Γᴾ {A} Aᴾ {σ} σᴾ         = ⁺R A σ _ Γᴾ _ Aᴾ _ Δᴾ _ σᴾ ([]TyR Aᴾ σᴾ)
  methods .Methods.[]Tmᴹ Δᴾ Γᴾ aᴾ σᴾ              = []TmR aᴾ σᴾ
  methods .Methods.qᴹ Γᴾ Aᴾ                       = qR Γᴾ Aᴾ
  methods .Methods.⟨⟩ᴹ Γᴾ Aᴾ {a} aᴾ               = ⟨⟩R a _ Γᴾ _ Aᴾ _ aᴾ
  methods .Methods.⟪⟫ᴹ Δᴾ Γᴾ Aᴾ {σ} σᴾ {a} aᴾ      = ⟪⟫R σ a _ Γᴾ _ Aᴾ _ Δᴾ _ σᴾ _ aᴾ
  methods .Methods.Unitᴹ Γᴾ w                     = UnitR w Γᴾ
  methods .Methods.unitᴹ Γᴾ {w}                   = unitR w _ Γᴾ
  methods .Methods.⊥ᴹ Γᴾ w                        = ⊥R w Γᴾ
  methods .Methods.q⊥ᴹ Δᴾ {w} σ                   =
    qVar Δᴾ (⊥R w Δᴾ) (⊥-Structure.q⊥≡q (Syn⊥ w) σ) (⊥-Structure.q⊥≡q (str ⊥-type w) _)
  methods .Methods.⊥-elimᴹ Γᴾ {w} {A} Aᴾ          = ⊥-elimR w A _ Γᴾ (⊥R w Γᴾ) _ Aᴾ
  methods .Methods.Boolᴹ Γᴾ w                     = BoolR w Γᴾ
  methods .Methods.trueᴹ Γᴾ {w}                   = trueR w _ Γᴾ
  methods .Methods.falseᴹ Γᴾ {w}                  = falseR w _ Γᴾ
  methods .Methods.qBoolᴹ Δᴾ {w} σ                =
    qVar Δᴾ (BoolR w Δᴾ) (Bool-Structure.qBool≡q (SynBool w) σ)
         (Bool-Structure.qBool≡q (str Bool-type w) _)
  methods .Methods.Bool-elimᴹ Γᴾ {w} {A} Aᴾ {t} tᴾ {f} fᴾ =
    Bool-elimR w A t f _ Γᴾ (BoolR w Γᴾ) _ Aᴾ _ tᴾ _ fᴾ
  methods .Methods.Natᴹ Γᴾ w                      = NatR w Γᴾ
  methods .Methods.zeroᴹ Γᴾ {w}                   = zeroR w _ Γᴾ
  methods .Methods.qNatᴹ Δᴾ {w} σ                 =
    qVar Δᴾ (NatR w Δᴾ) (Nat-Structure.qNat≡q (SynNat w) σ)
         (Nat-Structure.qNat≡q (str Nat-type w) _)
  methods .Methods.sucᴹ Γᴾ {w}                    = sucR w _ Γᴾ (NatR w Γᴾ)
  methods .Methods.Nat-elimᴹ Γᴾ {w} {A} Aᴾ {Az} zᴾ {As} sᴾ =
    Nat-elimR w A Az As _ Γᴾ (NatR w Γᴾ) _ Aᴾ _ zᴾ _ sᴾ
  methods .Methods.Πᴹ Γᴾ w {A} Aᴾ {B} Bᴾ          = ΠR w A B _ Γᴾ _ Aᴾ _ Bᴾ
  methods .Methods.lamᴹ Γᴾ {w} Aᴾ {f = f} fᴾ      = lamR w f _ Γᴾ _ Aᴾ _ fᴾ
  methods .Methods.appᴹ Γᴾ {w} Aᴾ Bᴾ {t} tᴾ       = appR w t _ Γᴾ _ Aᴾ _ Bᴾ _ tᴾ
  methods .Methods.Π⁻ᴹ Γᴾ w {A} Aᴾ {B} Bᴾ         = Π⁻R w A B _ Γᴾ _ Aᴾ _ Bᴾ
  methods .Methods.lam⁻ᴹ Γᴾ {w} Aᴾ {f = f} fᴾ     = lam⁻R w f _ Γᴾ _ Aᴾ _ fᴾ
  methods .Methods.app⁻ᴹ Γᴾ {w} Aᴾ Bᴾ {t} tᴾ      = app⁻R w t _ Γᴾ _ Aᴾ _ Bᴾ _ tᴾ
  methods .Methods.Σᴹ Γᴾ w {A} Aᴾ {B} Bᴾ          = ΣR w A B _ Γᴾ _ Aᴾ _ Bᴾ
  methods .Methods.pairᴹ Γᴾ {w} Aᴾ Bᴾ {a} aᴾ {b} bᴾ = pairR w a b _ Γᴾ _ Aᴾ _ Bᴾ _ aᴾ _ bᴾ
  methods .Methods.π₁ᴹ Γᴾ {w} Aᴾ Bᴾ {t} tᴾ        = πR w t _ Γᴾ _ Aᴾ _ Bᴾ _ tᴾ .fst
  methods .Methods.π₂ᴹ Γᴾ {w} Aᴾ Bᴾ {t} tᴾ        = πR w t _ Γᴾ _ Aᴾ _ Bᴾ _ tᴾ .snd
  methods .Methods.Eqᴹ Γᴾ w {A} Aᴾ {a} {b} aᴾ bᴾ  = EqR w A a b _ Γᴾ _ Aᴾ _ aᴾ _ bᴾ
  methods .Methods.reflEqᴹ Γᴾ {w} Aᴾ {a} aᴾ       = reflEqR w a _ Γᴾ _ Aᴾ _ aᴾ
  methods .Methods.Idᴹ Γᴾ w {A} Aᴾ {a} {b} aᴾ bᴾ  = IdR w A a b _ Γᴾ _ Aᴾ _ aᴾ _ bᴾ
  methods .Methods.reflIdᴹ Γᴾ {w} Aᴾ {a} aᴾ       = reflIdR w a _ Γᴾ _ Aᴾ _ aᴾ .fst
  methods .Methods.reflId'ᴹ Γᴾ {w} Aᴾ {a} aᴾ      = reflIdR w a _ Γᴾ _ Aᴾ _ aᴾ .snd
  methods .Methods.qIdᴹ Δᴾ Γᴾ {w} Aᴾ {a} aᴾ {σ} σᴾ =
    qVar (▹R Δᴾ ([]TyR Aᴾ σᴾ)) (IdFromR w Δᴾ ([]TyR Aᴾ σᴾ) ([]TmR aᴾ σᴾ))
         (Id-Structure.qId≡q (SynId w) a σ) (Id-Structure.qId≡q (str Id-types w) _ _)
  methods .Methods.Id-elimᴹ Γᴾ {w} Aᴾ {a} aᴾ {P} Pᴾ {d} dᴾ =
    Id-elimR w a P d _ Γᴾ _ Aᴾ _ aᴾ (IdFromR w Γᴾ Aᴾ aᴾ) _ Pᴾ _ dᴾ

  open Elim motive methods

  -- | The path from F to the interpretation

  private
    tmP : {A : Ty Γ} (a : Tm Γ A)
        → PathP (λ i → M.Tm (elimCon Γ i) (elimTy A i)) (F.tmMorph a) ⟦ a ⟧Tm'
    tmP {Γ = Γ} {A = A} a =
      subst (λ S → PathP (λ i → M.Tm (elimCon Γ i) (S i)) (F.tmMorph a) ⟦ a ⟧Tm')
            (isOfHLevelPathP' 1 (M.isSetTy _) _ _ _ _)
            (elimTm a .snd)

  -- A path of morphisms of CwFs is determined by its action on contexts,
  -- substitutions, types and terms and by the two paths for the empty
  -- context and for context extension
  opaque
    unique : F ≡ ⟦⟧-morphism N
    unique =
      CwFMorphism≡ F (⟦⟧-morphism N)
        (Functor≡ elimCon elimSubst) elimTy tmP
        (λ i j → F.preserves⟨⟩ (i ∨ j))
        (λ Γ A i j → compPath-filler' (F.preserves▹ Γ A) (λ k → elimCon Γ k M.▹ elimTy A k) (~ j) i)

-- | The syntax is the initial model: the space of model morphisms from Syn to N is contractible

Syn-initial : {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom}
              (N : Model C fs ℓTy ℓTm)
            → isContr (Model-Morphism fs Syn N)
Syn-initial N .fst   = ⟦⟧-model N
Syn-initial N .snd K = Model-Morphism≡ (sym (Uniqueness.unique N K))
