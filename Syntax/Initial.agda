-- The syntactic model is initial
open import ACwF.Models using (Theory; HasId; HasEq)

module Syntax.Initial (t : Theory) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.Terminal

open import ACwF.Base
open import ACwF.Unit
open import ACwF.Pi
open import ACwF.Sigma
open import ACwF.Empty
open import ACwF.Bool
open import ACwF.Nat
open import ACwF.Eq
open import ACwF.Id
open import ACwF.Models
open import ACwF.Morphism.Base
open import ACwF.Morphism.Path
open import ACwF.Morphism.Empty
open import ACwF.Morphism.Bool
open import ACwF.Morphism.Nat
open import ACwF.Morphism.Eq
open import ACwF.Morphism.Id
open import ACwF.Morphism.Models
open import ACwF.Morphism.Unit
open import ACwF.Morphism.Pi
open import ACwF.Morphism.Sigma
open import Syntax.Base t
open import Syntax.Syn t
open import Syntax.NatSingle
open import Syntax.IdSingle
open import Syntax.Recursor t
open import Syntax.ElimProp t

-- | Every morphism out of the syntax is the interpretation

-- A morphism of CwFs from the syntax that preserves the structure for each
-- type former, as one record (for the same reason as `Structures`)
record Morphism {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (N : Structures C ℓTy ℓTm)
       : Type (ℓ-max (ℓ-max ℓOb ℓHom) (ℓ-max ℓTy ℓTm)) where
  no-eta-equality
  open Structures N
  field
    cwfMor  : CwFMorphism SynCat C SynCwF cwf
    Unitmor : Unit-Morphism cwfMor SynUnit Units
    Πmor    : Π-Morphism cwfMor SynΠ Πs
    ⊥mor    : ⊥-Morphism cwfMor Syn⊥ ⊥s
    Boolmor : Bool-Morphism cwfMor SynBool Bools
    Natmor  : Nat-Morphism cwfMor SynNat Nats
    Σmor    : Σ-Morphism cwfMor SynΣ Σs
    Eqmor   : (w : HasEq t) → Eq-Morphism cwfMor (SynEq w) (Eqs w)
    Idmor   : (w : HasId t) → Id-Morphism cwfMor (SynId w) (Ids w)

module Uniqueness {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (N : Structures C ℓTy ℓTm) (K : Morphism N) where

  open Structures N
    renaming ( cwf to M ; Units to MU ; Πs to MΠ ; ⊥s to M⊥ ; Bools to MB ; Nats to MN
             ; Σs to MΣ ; Eqs to ME ; Ids to MI )
  open Morphism K using ()
    renaming ( cwfMor to F ; Unitmor to FU ; Πmor to FΠ ; ⊥mor to F⊥ ; Boolmor to FB
             ; Natmor to FN ; Σmor to FΣ ; Eqmor to FE ; Idmor to FI )

  private
    module C = Category C
    module M = Algebraic.CwF M
    module S = Algebraic.CwF SynCwF
    module F = CwFMorphism F
    module MU = Unit-Structure MU
    module FU = Unit-Morphism FU
    module MΠ = Π-Structure MΠ
    module FΠ = Π-Morphism FΠ
    module M⊥ = ⊥-Structure M⊥
    module F⊥ = ⊥-Morphism F⊥
    module S⊥ = ⊥-Structure Syn⊥
    module MB = Bool-Structure MB
    module FB = Bool-Morphism FB
    module SB = Bool-Structure SynBool
    module MN = Nat-Structure MN
    module FN = Nat-Morphism FN
    module SN = Nat-Structure SynNat
    module NS = NatSingle M MN
    module MΣ = Σ-Structure MΣ
    module FΣ = Σ-Morphism FΣ

  open Functor

  private
    F₀ : Con → C.ob
    F₀ = F.ctxMorph .F-ob

    F₁ : {Γ Δ : Con} → Subst Δ Γ → C [ F₀ Δ , F₀ Γ ]
    F₁ = F.ctxMorph .F-hom

    F[]Tm : {Γ Δ : Con} {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
          → F.tmMorph (a [ σ ]Tm) M.≡Tm F.tmMorph a M.[ F₁ σ ]Tm
    F[]Tm a σ = F.preserves[]Ty σ , F.preserves[]Tm σ

  private
    variable
      Γ Δ Θ : Con
      G GΔ GΘ : C.ob

  -- | The statements

  -- That `F` and the interpretation agree is a path for contexts, and for
  -- everything else a path over the paths of the contexts involved.  The
  -- statements are over arbitrary such paths and arbitrary targets, so the
  -- cases of the induction can be proved one at a time, by path induction:
  -- over the constant path each case is a law of `F`.
  TyR : (Γᴾ : F₀ Γ ≡ G) (A : Ty Γ) (AM : M.Ty G) → Type ℓTy
  TyR Γᴾ A AM = PathP (λ i → M.Ty (Γᴾ i)) (F.tyMorph A) AM

  SubR : (Δᴾ : F₀ Δ ≡ GΔ) (Γᴾ : F₀ Γ ≡ G) (σ : Subst Δ Γ) (σM : C [ GΔ , G ]) → Type ℓHom
  SubR Δᴾ Γᴾ σ σM = PathP (λ i → C [ Δᴾ i , Γᴾ i ]) (F₁ σ) σM

  -- (for terms the path between the types is part of the statement, and
  -- immaterial)
  TmR : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} (a : Tm Γ A) {AM : M.Ty G} (aM : M.Tm G AM)
      → Type (ℓ-max ℓTy ℓTm)
  TmR Γᴾ a aM = F.tmMorph a M.≡Tm[ Γᴾ ] aM

  -- context extension
  ▹R : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} → TyR Γᴾ A AM → F₀ (Γ ▹ A) ≡ G M.▹ AM
  ▹R {Γ = Γ} Γᴾ {A} Aᴾ = F.preserves▹ Γ A ∙ (λ i → Γᴾ i M.▹ Aᴾ i)

  private
    -- Over constant paths `▹R` is a path followed by `refl`
    ∙refl : {ℓ : Level} {x y : C.ob} {d : x ≡ y} (P : x ≡ y → Type ℓ) → P d → P (d ∙ refl)
    ∙refl {d = d} P = subst P (rUnit d)

    unTy : {x y : C.ob} {d : x ≡ y} {X : M.Ty x} {Y : M.Ty y}
         → PathP (λ i → M.Ty ((d ∙ refl) i)) X Y → PathP (λ i → M.Ty (d i)) X Y
    unTy {d = d} {X} {Y} = subst (λ e → PathP (λ i → M.Ty (e i)) X Y) (sym (rUnit d))

    unTm : {x y : C.ob} {d : x ≡ y} {X : M.Ty x} {Y : M.Ty y} {a : M.Tm x X} {b : M.Tm y Y}
         → a M.≡Tm[ d ∙ refl ] b → a M.≡Tm[ d ] b
    unTm {d = d} {a = a} {b} = subst (λ e → a M.≡Tm[ e ] b) (sym (rUnit d))

    -- Types form a set, so a statement about a path between two types holds
    -- for all of them if it holds for one
    canon : {ℓ : Level} {x : C.ob} {X Y : M.Ty x} (c : X ≡ Y) (P : X ≡ Y → Type ℓ)
          → P c → (e : X ≡ Y) → P e
    canon c P u e = subst P (M.isSetTy _ _ _ c e) u

  -- | The cases for the CwF structure

  opaque
    idR : (Γᴾ : F₀ Γ ≡ G) → SubR Γᴾ Γᴾ id C.id
    idR Γᴾ = F.ctxMorph .F-id ◁ (λ i → C.id {Γᴾ i})

    !R : (Γᴾ : F₀ Γ ≡ G) → SubR Γᴾ F.preserves⟨⟩ ! (M.⟨⟩ .snd G .fst)
    !R Γᴾ = toPathP (isContr→isProp (M.⟨⟩ .snd _) _ _)

    ∘R : {Θᴾ : F₀ Θ ≡ GΘ} {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G}
         {σ : Subst Δ Γ} {σM : C [ GΔ , G ]} {σ' : Subst Θ Δ} {σ'M : C [ GΘ , GΔ ]}
       → SubR Δᴾ Γᴾ σ σM → SubR Θᴾ Δᴾ σ' σ'M → SubR Θᴾ Γᴾ (σ ∘ σ') (σM C.∘ σ'M)
    ∘R {σ = σ} {σ' = σ'} σᴾ σ'ᴾ = F.ctxMorph .F-seq σ' σ ◁ (λ i → σᴾ i C.∘ σ'ᴾ i)

    []TyR : {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G} {σ : Subst Δ Γ} {σM : C [ GΔ , G ]}
            {A : Ty Γ} {AM : M.Ty G}
          → TyR Γᴾ A AM → SubR Δᴾ Γᴾ σ σM → TyR Δᴾ (A [ σ ]Ty) (AM M.[ σM ]Ty)
    []TyR {σ = σ} Aᴾ σᴾ = F.preserves[]Ty σ ◁ (λ i → Aᴾ i M.[ σᴾ i ]Ty)

    []TmR : {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G} {σ : Subst Δ Γ} {σM : C [ GΔ , G ]}
            {A : Ty Γ} {a : Tm Γ A} {AM : M.Ty G} {aM : M.Tm G AM}
          → TmR Γᴾ a aM → SubR Δᴾ Γᴾ σ σM → TmR Δᴾ (a [ σ ]Tm) (aM M.[ σM ]Tm)
    []TmR {σ = σ} {a = a} (S , h) σᴾ =
      F[]Tm a σ M.◁Tm ((λ i → S i M.[ σᴾ i ]Ty) , (λ i → h i M.[ σᴾ i ]Tm))

    pR : (A : Ty Γ) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
       → SubR (▹R Γᴾ Aᴾ) Γᴾ p M.p
    pR {Γ = Γ} A = J> J> ∙refl (λ e → PathP (λ i → C [ e i , F₀ Γ ]) (F₁ p) M.p) F.preservesp

    qR : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyR Γᴾ A AM) → TmR (▹R Γᴾ Aᴾ) q M.q
    qR {Γ = Γ} Γᴾ {A} Aᴾ =
      M._∙Tm[]_ {e = F.preserves▹ Γ A} {e' = λ i → Γᴾ i M.▹ Aᴾ i}
        ((F.preserves[]Ty p ◁ (λ j → F.tyMorph A M.[ F.preservesp j ]Ty)) , F.preservesq)
        ((λ i → Aᴾ i M.[ M.p ]Ty) , (λ i → M.q {A = Aᴾ i}))

    ⟨⟩R : {A : Ty Γ} (a : Tm Γ A) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
          (aM : M.Tm G AM) → TmR Γᴾ a aM → SubR Γᴾ (▹R Γᴾ Aᴾ) ⟨ a ⟩ M.⟨ aM ⟩
    ⟨⟩R {Γ = Γ} {A} a = J> J> λ aM aᴾ → at aM (M.≡Tm→≡ aᴾ)
      where
        at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
           → SubR refl (▹R refl refl) ⟨ a ⟩ M.⟨ aM ⟩
        at = J> ∙refl (λ e → PathP (λ i → C [ F₀ Γ , e i ]) (F₁ ⟨ a ⟩) M.⟨ F.tmMorph a ⟩)
                      F.preserves⟨ a ⟩

    ⁺R : (A : Ty Γ) (σ : Subst Δ Γ) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
         (GΔ : C.ob) (Δᴾ : F₀ Δ ≡ GΔ) (σM : C [ GΔ , G ]) (σᴾ : SubR Δᴾ Γᴾ σ σM)
         (Tᴾ : TyR Δᴾ (A [ σ ]Ty) (AM M.[ σM ]Ty))
       → SubR (▹R Δᴾ Tᴾ) (▹R Γᴾ Aᴾ) (σ ⁺) (σM M.⁺)
    ⁺R {Γ = Γ} {Δ = Δ} A σ =
      J> J> J> J>
        canon (F.preserves[]Ty σ)
              (λ Tᴾ → SubR (▹R refl Tᴾ) (▹R refl refl) (σ ⁺) (F₁ σ M.⁺))
              (∙refl (λ e → PathP (λ i → C [ ▹R refl {A [ σ ]Ty} (F.preserves[]Ty σ) i , e i ])
                                  (F₁ (σ ⁺)) (F₁ σ M.⁺))
                     (F.preserves⁺ σ))

    -- a term that is equal to the variable
    qVar : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyR Γᴾ A AM)
           {X : Ty (Γ ▹ A)} {x : Tm (Γ ▹ A) X} {XM : M.Ty (G M.▹ AM)} {xM : M.Tm (G M.▹ AM) XM}
         → x S.≡Tm q → xM M.≡Tm M.q → TmR (▹R Γᴾ Aᴾ) x xM
    qVar Γᴾ Aᴾ e eM = F.tmMorph≡Tm e M.◁Tm (qR Γᴾ Aᴾ M.▷Tm M.symTm eM)

  -- | The unit type

  opaque
    UnitR : (Γᴾ : F₀ Γ ≡ G) → TyR Γᴾ UnitTy MU.UnitTy
    UnitR Γᴾ = FU.preservesUnitTy ◁ (λ i → MU.UnitTy {Γᴾ i})

    -- both sides are terms of (a type equal to) the unit type
    unitR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) → TmR Γᴾ unit MU.unit
    unitR = J> (      M.symTm (M.subst≡Tm FU.preservesUnitTy (F.tmMorph unit))
                M.∙Tm M.≡→≡Tm (MU.Unitη _))

  -- | The empty type, the booleans and the natural numbers

  opaque
    ⊥R : (Γᴾ : F₀ Γ ≡ G) → TyR Γᴾ ⊥Ty M⊥.⊥Ty
    ⊥R Γᴾ = F⊥.preserves⊥Ty ◁ (λ i → M⊥.⊥Ty {Γᴾ i})

    ⊥-elimR : (A : Ty (Γ ▹ ⊥Ty)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (Tᴾ : TyR Γᴾ ⊥Ty M⊥.⊥Ty)
              (AM : M.Ty (G M.▹ M⊥.⊥Ty)) → TyR (▹R Γᴾ Tᴾ) A AM
            → TmR (▹R Γᴾ Tᴾ) (⊥-elim A) (M⊥.⊥-elim AM)
    ⊥-elimR A =
      J> canon F⊥.preserves⊥Ty
               (λ Tᴾ → ∀ AM → TyR (▹R refl Tᴾ) A AM → TmR (▹R refl Tᴾ) (⊥-elim A) (M⊥.⊥-elim AM))
               (λ AM Aᴾ → Aᴾ , F⊥.preserves-⊥-elim A Aᴾ)

    BoolR : (Γᴾ : F₀ Γ ≡ G) → TyR Γᴾ BoolTy MB.BoolTy
    BoolR Γᴾ = FB.preservesBoolTy ◁ (λ i → MB.BoolTy {Γᴾ i})

    trueR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) → TmR Γᴾ Btrue MB.Btrue
    trueR = J> FB.preserves-Btrue

    falseR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) → TmR Γᴾ Bfalse MB.Bfalse
    falseR = J> FB.preserves-Bfalse

    Bool-elimR : (A : Ty (Γ ▹ BoolTy)) (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty))
                 (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (Tᴾ : TyR Γᴾ BoolTy MB.BoolTy)
                 (AM : M.Ty (G M.▹ MB.BoolTy)) → TyR (▹R Γᴾ Tᴾ) A AM
               → (tM : M.Tm G (AM M.[ M.⟨ MB.Btrue ⟩ ]Ty)) → TmR Γᴾ t tM
               → (fM : M.Tm G (AM M.[ M.⟨ MB.Bfalse ⟩ ]Ty)) → TmR Γᴾ f fM
               → TmR (▹R Γᴾ Tᴾ) (Bool-elim A t f) (MB.Bool-elim AM (tM , fM))
    Bool-elimR {Γ = Γ} A t f =
      J> canon FB.preservesBoolTy
               (λ Tᴾ → ∀ AM → TyR (▹R refl Tᴾ) A AM
                     → (tM : M.Tm (F₀ Γ) (AM M.[ M.⟨ MB.Btrue ⟩ ]Ty)) → TmR refl t tM
                     → (fM : M.Tm (F₀ Γ) (AM M.[ M.⟨ MB.Bfalse ⟩ ]Ty)) → TmR refl f fM
                     → TmR (▹R refl Tᴾ) (Bool-elim A t f) (MB.Bool-elim AM (tM , fM)))
               (λ AM Aᴾ tM tᴾ fM fᴾ → Aᴾ , FB.preserves-Bool-elim A (t , f) Aᴾ tᴾ fᴾ)

    NatR : (Γᴾ : F₀ Γ ≡ G) → TyR Γᴾ NatTy MN.NatTy
    NatR Γᴾ = FN.preservesNatTy ◁ (λ i → MN.NatTy {Γᴾ i})

    zeroR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) → TmR Γᴾ Nzero MN.Nzero
    zeroR = J> FN.preserves-Nzero

    sucR : (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (Tᴾ : TyR Γᴾ NatTy MN.NatTy) → TmR (▹R Γᴾ Tᴾ) Nsuc MN.Nsuc
    sucR {Γ = Γ} =
      J> canon FN.preservesNatTy (λ Tᴾ → TmR (▹R refl Tᴾ) (Nsuc {Γ}) MN.Nsuc)
               (e , FN.preserves-Nsuc e)
      where
        e : TyR (▹R refl FN.preservesNatTy) (NatTy {Γ} [ p ]Ty) (MN.NatTy M.[ M.p ]Ty)
        e = []TyR FN.preservesNatTy (pR NatTy _ refl _ FN.preservesNatTy)

    -- The interpretation of the eliminator takes the successor case retyped
    -- (`As←`), as the syntax has no pairing
    Nat-elimR : (A : Ty (Γ ▹ NatTy)) (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (Tᴾ : TyR Γᴾ NatTy MN.NatTy)
                (AM : M.Ty (G M.▹ MN.NatTy)) (Aᴾ : TyR (▹R Γᴾ Tᴾ) A AM)
                (AzM : M.Tm G (AM M.[ M.⟨ MN.Nzero ⟩ ]Ty)) → TmR Γᴾ Az AzM
              → (AsM : M.Tm (G M.▹ MN.NatTy M.▹ AM) (AM M.[ NS.sucS C.∘ M.p ]Ty))
              → TmR (▹R (▹R Γᴾ Tᴾ) Aᴾ) As AsM
              → TmR (▹R Γᴾ Tᴾ) (Nat-elim A Az As) (NS.Nat-elimS AM AzM AsM)
    Nat-elimR {Γ = Γ} A Az As =
      J> canon FN.preservesNatTy
               (λ Tᴾ → ∀ AM (Aᴾ : TyR (▹R refl Tᴾ) A AM)
                     → (AzM : M.Tm (F₀ Γ) (AM M.[ M.⟨ MN.Nzero ⟩ ]Ty)) → TmR refl Az AzM
                     → (AsM : M.Tm (F₀ Γ M.▹ MN.NatTy M.▹ AM) (AM M.[ NS.sucS C.∘ M.p ]Ty))
                     → TmR (▹R (▹R refl Tᴾ) Aᴾ) As AsM
                     → TmR (▹R refl Tᴾ) (Nat-elim A Az As) (NS.Nat-elimS AM AzM AsM))
               (λ AM Aᴾ AzM zᴾ AsM sᴾ →
                  let s' = sᴾ M.▷Tm M.symTm (NS.As←≡ AsM)
                  in Aᴾ , FN.preserves-Nat-elim A Az As Aᴾ zᴾ (s' .fst) (s' .snd))

  -- | Π-types

  opaque
    ΠR : (A : Ty Γ) (B : Ty (Γ ▹ A)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
         (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM → TyR Γᴾ (ΠTy A B) (MΠ.ΠTy AM BM)
    ΠR A B = J> J> λ BM Bᴾ → FΠ.preservesΠTy A B (unTy Bᴾ)

    lamR : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (G : C.ob) (Γᴾ : F₀ Γ ≡ G)
           (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM) {BM : M.Ty (G M.▹ AM)} (fM : M.Tm (G M.▹ AM) BM)
         → TmR (▹R Γᴾ Aᴾ) f fM → TmR Γᴾ (lam f) (MΠ.lam fM)
    lamR f = J> J> λ fM fᴾ → FΠ.preserves-lam f (unTm fᴾ .fst) (unTm fᴾ .snd)

    -- `app` is preserved because `lam` is, and they are inverse
    appR : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΠTy A B)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G)
           (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM) (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM
         → (tM : M.Tm G (MΠ.ΠTy AM BM)) → TmR Γᴾ t tM → TmR (▹R Γᴾ Aᴾ) (app t) (MΠ.app tM)
    appR {Γ = Γ} {A} {B} t = J> J> λ BM Bᴾ tM tᴾ →
      let -- the image of `app t`, moved to the type `BM`
          Bᴾ' = unTy Bᴾ
          u   = transport (λ i → M.Tm (F.preserves▹ Γ A i) (Bᴾ' i)) (F.tmMorph (app t))
          uᴾ  = transport-filler (λ i → M.Tm (F.preserves▹ Γ A i) (Bᴾ' i)) (F.tmMorph (app t))
          l : MΠ.lam u ≡ tM
          l = M.≡Tm→≡ (      M.symTm (FΠ.preserves-lam (app t) Bᴾ' uᴾ)
                       M.∙Tm M.≡→≡Tm (cong F.tmMorph (Πη t))
                       M.∙Tm tᴾ)
      in ∙refl (λ e → F.tmMorph (app t) M.≡Tm[ e ] MΠ.app tM)
               ((Bᴾ' , uᴾ) M.▷Tm M.≡→≡Tm (sym (MΠ.Πβ u) ∙ cong MΠ.app l))

  -- | Σ-types

  opaque
    ΣR : (A : Ty Γ) (B : Ty (Γ ▹ A)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
         (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM → TyR Γᴾ (ΣTy A B) (MΣ.ΣTy AM BM)
    ΣR A B = J> J> λ BM Bᴾ → FΣ.preservesΣTy A B (unTy Bᴾ)

    pairR : {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
            (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
            (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM
          → (aM : M.Tm G AM) → TmR Γᴾ a aM → (bM : M.Tm G (BM M.[ M.⟨ aM ⟩ ]Ty)) → TmR Γᴾ b bM
          → TmR Γᴾ (pair a b) (MΣ.pair aM bM)
    pairR {Γ = Γ} {A} {B} a b = J> J> λ BM Bᴾ aM aᴾ → at BM Bᴾ aM (M.≡Tm→≡ aᴾ)
      where
        at : (BM : M.Ty (F₀ Γ M.▹ F.tyMorph A)) → TyR (▹R refl refl) B BM
           → (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
           → (bM : M.Tm (F₀ Γ) (BM M.[ M.⟨ aM ⟩ ]Ty)) → TmR refl b bM
           → TmR refl (pair a b) (MΣ.pair aM bM)
        at BM Bᴾ = J> λ bM bᴾ → FΣ.preserves-pair a b (unTy Bᴾ) bᴾ

    -- The projections are preserved because pairing is, and they are inverse
    πR : {A : Ty Γ} {B : Ty (Γ ▹ A)} (t : Tm Γ (ΣTy A B)) (G : C.ob) (Γᴾ : F₀ Γ ≡ G)
         (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM) (BM : M.Ty (G M.▹ AM)) → TyR (▹R Γᴾ Aᴾ) B BM
       → (tM : M.Tm G (MΣ.ΣTy AM BM)) → TmR Γᴾ t tM
       → TmR Γᴾ (π₁ t) (MΣ.π₁ tM) × TmR Γᴾ (π₂ t) (MΣ.π₂ tM)
    πR {Γ = Γ} {A} {B} t = J> J> λ BM Bᴾ tM tᴾ →
      let a  = F.tmMorph (π₁ t)
          -- the image of `π₂ t`, moved to the type `BM [ ⟨ a ⟩ ]`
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

  module _ (w : HasEq t) where

    private
      module E   = Eq-Structure (ME w)
      module FEq = Eq-Morphism (FE w)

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

  module _ (w : HasId t) where

    private
      module I   = Id-Structure (MI w)
      module FId = Id-Morphism (FI w)
      module SI  = Id-Structure (SynId w)
      module IS  = IdSingle M (MI w)

    opaque
      IdR : (A : Ty Γ) (a b : Tm Γ A) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) → TyR Γᴾ A AM
          → (aM : M.Tm G AM) → TmR Γᴾ a aM → (bM : M.Tm G AM) → TmR Γᴾ b bM
          → TyR Γᴾ (IdTy w A a b) (I.IdTy AM aM bM)
      IdR {Γ = Γ} A a b = J> J> λ aM aᴾ bM bᴾ → at aM (M.≡Tm→≡ aᴾ) bM (M.≡Tm→≡ bᴾ)
        where
          at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
             → (bM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph b ≡ bM
             → TyR refl (IdTy w A a b) (I.IdTy (F.tyMorph A) aM bM)
          at = J> J> FId.preservesIdTy A a b

      reflIdR : {A : Ty Γ} (a : Tm Γ A) (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) → TyR Γᴾ A AM
              → (aM : M.Tm G AM) → TmR Γᴾ a aM
              → TmR Γᴾ (reflId {w = w} a) (I.reflId aM) × TmR Γᴾ (reflId' {w = w} a) (I.reflId' aM)
      reflIdR {Γ = Γ} {A} a = J> J> λ aM aᴾ → at aM (M.≡Tm→≡ aᴾ)
        where
          at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
             → TmR refl (reflId {w = w} a) (I.reflId aM) × TmR refl (reflId' {w = w} a) (I.reflId' aM)
          at = J> ( FId.preserves-reflId a
                  ,       M.symTm (F.tmMorph≡Tm (SI.reflId≡reflId' a))
                    M.∙Tm FId.preserves-reflId a
                    M.∙Tm I.reflId≡reflId' (F.tmMorph a))

    -- the type of paths from `a`
    IdFromR : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyR Γᴾ A AM)
              {a : Tm Γ A} {aM : M.Tm G AM} → TmR Γᴾ a aM
            → TyR (▹R Γᴾ Aᴾ) (IdFrom w a) (I.IdTy (AM M.[ M.p ]Ty) (aM M.[ M.p ]Tm) M.q)
    IdFromR Γᴾ {A} Aᴾ {a} aᴾ =
      IdR (A [ p ]Ty) (a [ p ]Tm) q _ (▹R Γᴾ Aᴾ) _ ([]TyR Aᴾ (pR A _ Γᴾ _ Aᴾ))
          _ ([]TmR aᴾ (pR A _ Γᴾ _ Aᴾ)) _ (qR Γᴾ Aᴾ)

    opaque
      -- The interpretation of the eliminator takes the method retyped (`d←`),
      -- as the syntax has no pairing
      Id-elimR : {A : Ty Γ} (a : Tm Γ A) (P : Ty (IdCtx w A a)) (d : Tm Γ (P [ reflSub a ]Ty))
                 (G : C.ob) (Γᴾ : F₀ Γ ≡ G) (AM : M.Ty G) (Aᴾ : TyR Γᴾ A AM)
                 (aM : M.Tm G AM) → TmR Γᴾ a aM
               → (Eᴾ : TyR (▹R Γᴾ Aᴾ) (IdFrom w a) (I.IdTy (AM M.[ M.p ]Ty) (aM M.[ M.p ]Tm) M.q))
                 (PM : M.Ty (I.IdCtx AM aM)) (Pᴾ : TyR (▹R (▹R Γᴾ Aᴾ) Eᴾ) P PM)
                 (dM : M.Tm G (PM M.[ IS.reflS aM ]Ty)) → TmR Γᴾ d dM
               → TmR (▹R (▹R Γᴾ Aᴾ) Eᴾ) (Id-elim a P d) (IS.Id-elimS aM PM dM)
      Id-elimR {Γ = Γ} {A} a P d = J> J> λ aM aᴾ → at aM (M.≡Tm→≡ aᴾ)
        where
          aF : M.Tm (F₀ Γ) (F.tyMorph A)
          aF = F.tmMorph a

          EM : M.Ty (F₀ Γ M.▹ F.tyMorph A)
          EM = I.IdTy (F.tyMorph A M.[ M.p ]Ty) (aF M.[ M.p ]Tm) M.q

          -- for any path in the place of `preserves▹ Γ A ∙ refl`
          Goal : F₀ (Γ ▹ A) ≡ F₀ Γ M.▹ F.tyMorph A → Type (ℓ-max ℓTy ℓTm)
          Goal c = (Eᴾ : PathP (λ i → M.Ty (c i)) (F.tyMorph (IdFrom w a)) EM)
                   (PM : M.Ty (I.IdCtx (F.tyMorph A) aF))
                   (Pᴾ : PathP (λ i → M.Ty ((F.preserves▹ (Γ ▹ A) (IdFrom w a) ∙ (λ i → c i M.▹ Eᴾ i)) i))
                               (F.tyMorph P) PM)
                   (dM : M.Tm (F₀ Γ) (PM M.[ IS.reflS aF ]Ty)) → TmR refl d dM
                 → F.tmMorph (Id-elim a P d)
                   M.≡Tm[ F.preserves▹ (Γ ▹ A) (IdFrom w a) ∙ (λ i → c i M.▹ Eᴾ i) ]
                   IS.Id-elimS aF PM dM

          at : (aM : M.Tm (F₀ Γ) (F.tyMorph A)) → F.tmMorph a ≡ aM
             → (Eᴾ : TyR (▹R refl refl) (IdFrom w a) (I.IdTy (F.tyMorph A M.[ M.p ]Ty) (aM M.[ M.p ]Tm) M.q))
               (PM : M.Ty (I.IdCtx (F.tyMorph A) aM)) (Pᴾ : TyR (▹R (▹R refl refl) Eᴾ) P PM)
               (dM : M.Tm (F₀ Γ) (PM M.[ IS.reflS aM ]Ty)) → TmR refl d dM
             → TmR (▹R (▹R refl refl) Eᴾ) (Id-elim a P d) (IS.Id-elimS aM PM dM)
          at = J> ∙refl Goal (λ Eᴾ PM Pᴾ dM dᴾ →
                 Pᴾ , FId.preserves-Id-elim a P d Eᴾ Pᴾ (dᴾ M.∙Tm M.symTm (IS.d←≡ dM)))

  -- | The induction

  -- The statements with the interpretation filled in form a motive for the
  -- induction principle of the syntax, and the cases above are its methods.
  private
    ⟦_⟧C' = ⟦_⟧C N
    ⟦_⟧S' = ⟦_⟧S N
    ⟦_⟧T' = ⟦_⟧T N
    ⟦_⟧t' = ⟦_⟧t N

  motive : Motive ℓOb ℓHom ℓTy (ℓ-max ℓTy ℓTm)
  motive .Motive.PC       Γ       = F₀ Γ ≡ ⟦ Γ ⟧C'
  motive .Motive.PS       Δᴾ Γᴾ σ = SubR Δᴾ Γᴾ σ ⟦ σ ⟧S'
  motive .Motive.PT       Γᴾ A    = TyR Γᴾ A ⟦ A ⟧T'
  motive .Motive.Pt       Γᴾ a    = TmR Γᴾ a ⟦ a ⟧t'
  motive .Motive.isPropPS = isOfHLevelPathP' 1 C.isSetHom _ _
  motive .Motive.isPropPT = isOfHLevelPathP' 1 (M.isSetTy _) _ _
  motive .Motive.isPropPt =
    isPropΣ (isOfHLevelPathP' 1 (M.isSetTy _) _ _) λ _ → isOfHLevelPathP' 1 (M.isSetTm _ _) _ _

  methods : Methods motive
  methods .Methods.εᴹ                             = F.preserves⟨⟩
  methods .Methods.▹ᴹ Γᴾ Aᴾ                       = ▹R Γᴾ Aᴾ
  methods .Methods.idᴹ Γᴾ                         = idR Γᴾ
  methods .Methods.∘ᴹ Θᴾ Δᴾ Γᴾ σᴾ σ'ᴾ             = ∘R σᴾ σ'ᴾ
  methods .Methods.!ᴹ Γᴾ                          = !R Γᴾ
  methods .Methods.pᴹ {A = A} Γᴾ Aᴾ               = pR A _ Γᴾ _ Aᴾ
  methods .Methods.[]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ              = []TyR Aᴾ σᴾ
  methods .Methods.⁺ᴹ Δᴾ Γᴾ {A} Aᴾ {σ} σᴾ         = ⁺R A σ _ Γᴾ _ Aᴾ _ Δᴾ _ σᴾ ([]TyR Aᴾ σᴾ)
  methods .Methods.[]Tmᴹ Δᴾ Γᴾ aᴾ σᴾ              = []TmR aᴾ σᴾ
  methods .Methods.qᴹ Γᴾ Aᴾ                       = qR Γᴾ Aᴾ
  methods .Methods.⟨⟩ᴹ Γᴾ Aᴾ {a} aᴾ               = ⟨⟩R a _ Γᴾ _ Aᴾ _ aᴾ
  methods .Methods.Unitᴹ Γᴾ                       = UnitR Γᴾ
  methods .Methods.unitᴹ Γᴾ                       = unitR _ Γᴾ
  methods .Methods.⊥ᴹ Γᴾ                          = ⊥R Γᴾ
  methods .Methods.q⊥ᴹ Δᴾ σ                       = qVar Δᴾ (⊥R Δᴾ) (S⊥.q⊥≡q σ) (M⊥.q⊥≡q _)
  methods .Methods.⊥-elimᴹ Γᴾ {A} Aᴾ              = ⊥-elimR A _ Γᴾ (⊥R Γᴾ) _ Aᴾ
  methods .Methods.Boolᴹ Γᴾ                       = BoolR Γᴾ
  methods .Methods.trueᴹ Γᴾ                       = trueR _ Γᴾ
  methods .Methods.falseᴹ Γᴾ                      = falseR _ Γᴾ
  methods .Methods.qBoolᴹ Δᴾ σ                    = qVar Δᴾ (BoolR Δᴾ) (SB.qBool≡q σ) (MB.qBool≡q _)
  methods .Methods.Bool-elimᴹ Γᴾ {A} Aᴾ {t} tᴾ {f} fᴾ =
    Bool-elimR A t f _ Γᴾ (BoolR Γᴾ) _ Aᴾ _ tᴾ _ fᴾ
  methods .Methods.Natᴹ Γᴾ                        = NatR Γᴾ
  methods .Methods.zeroᴹ Γᴾ                       = zeroR _ Γᴾ
  methods .Methods.qNatᴹ Δᴾ σ                     = qVar Δᴾ (NatR Δᴾ) (SN.qNat≡q σ) (MN.qNat≡q _)
  methods .Methods.sucᴹ Γᴾ                        = sucR _ Γᴾ (NatR Γᴾ)
  methods .Methods.Nat-elimᴹ Γᴾ {A} Aᴾ {Az} zᴾ {As} sᴾ =
    Nat-elimR A Az As _ Γᴾ (NatR Γᴾ) _ Aᴾ _ zᴾ _ sᴾ
  methods .Methods.Πᴹ Γᴾ {A} Aᴾ {B} Bᴾ            = ΠR A B _ Γᴾ _ Aᴾ _ Bᴾ
  methods .Methods.lamᴹ Γᴾ Aᴾ {f = f} fᴾ          = lamR f _ Γᴾ _ Aᴾ _ fᴾ
  methods .Methods.appᴹ Γᴾ Aᴾ Bᴾ {t} tᴾ           = appR t _ Γᴾ _ Aᴾ _ Bᴾ _ tᴾ
  methods .Methods.Σᴹ Γᴾ {A} Aᴾ {B} Bᴾ            = ΣR A B _ Γᴾ _ Aᴾ _ Bᴾ
  methods .Methods.pairᴹ Γᴾ Aᴾ Bᴾ {a} aᴾ {b} bᴾ   = pairR a b _ Γᴾ _ Aᴾ _ Bᴾ _ aᴾ _ bᴾ
  methods .Methods.π₁ᴹ Γᴾ Aᴾ Bᴾ {t} tᴾ            = πR t _ Γᴾ _ Aᴾ _ Bᴾ _ tᴾ .fst
  methods .Methods.π₂ᴹ Γᴾ Aᴾ Bᴾ {t} tᴾ            = πR t _ Γᴾ _ Aᴾ _ Bᴾ _ tᴾ .snd
  methods .Methods.Eqᴹ Γᴾ w {A} Aᴾ {a} {b} aᴾ bᴾ  = EqR w A a b _ Γᴾ _ Aᴾ _ aᴾ _ bᴾ
  methods .Methods.reflEqᴹ Γᴾ {w} Aᴾ {a} aᴾ       = reflEqR w a _ Γᴾ _ Aᴾ _ aᴾ
  methods .Methods.Idᴹ Γᴾ w {A} Aᴾ {a} {b} aᴾ bᴾ  = IdR w A a b _ Γᴾ _ Aᴾ _ aᴾ _ bᴾ
  methods .Methods.reflIdᴹ Γᴾ {w} Aᴾ {a} aᴾ       = reflIdR w a _ Γᴾ _ Aᴾ _ aᴾ .fst
  methods .Methods.reflId'ᴹ Γᴾ {w} Aᴾ {a} aᴾ      = reflIdR w a _ Γᴾ _ Aᴾ _ aᴾ .snd
  methods .Methods.qIdᴹ Δᴾ Γᴾ {w} Aᴾ {a} aᴾ {σ} σᴾ =
    qVar (▹R Δᴾ ([]TyR Aᴾ σᴾ)) (IdFromR w Δᴾ ([]TyR Aᴾ σᴾ) ([]TmR aᴾ σᴾ))
         (Id-Structure.qId≡q (SynId w) a σ) (Id-Structure.qId≡q (MI w) _ _)
  methods .Methods.Id-elimᴹ Γᴾ {w} Aᴾ {a} aᴾ {P} Pᴾ {d} dᴾ =
    Id-elimR w a P d _ Γᴾ _ Aᴾ _ aᴾ (IdFromR w Γᴾ Aᴾ aᴾ) _ Pᴾ _ dᴾ

  open Elim motive methods renaming (elimC to obP; elimS to subP; elimT to tyP; elimt to tmE)

  -- | The path from `F` to the interpretation

  private
    tmP : {A : Ty Γ} (a : Tm Γ A)
        → PathP (λ i → M.Tm (obP Γ i) (tyP A i)) (F.tmMorph a) ⟦ a ⟧t'
    tmP {Γ = Γ} {A = A} a =
      subst (λ S → PathP (λ i → M.Tm (obP Γ i) (S i)) (F.tmMorph a) ⟦ a ⟧t')
            (isOfHLevelPathP' 1 (M.isSetTy _) _ _ _ _)
            (tmE a .snd)

  -- A path of morphisms of CwFs is determined by its action on contexts,
  -- substitutions, types and terms, and by the two paths for the empty
  -- context and for context extension.  (Opaque, so that its end points are
  -- read off its type and not computed.)
  opaque
    unique : F ≡ ⟦⟧-morphism N
    unique =
      CwFMorphism≡ F (⟦⟧-morphism N)
        (Functor≡ obP subP) tyP tmP
        (λ i j → F.preserves⟨⟩ (i ∨ j))
        (λ Γ A i j → compPath-filler' (F.preserves▹ Γ A) (λ k → obP Γ k M.▹ tyP A k) (~ j) i)
