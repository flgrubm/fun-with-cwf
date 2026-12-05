-- The syntactic model is initial
open import ACwF.Models using (Theory; HasId; HasEq)

module Syntax.Initial (t : Theory) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (isProp→SquareP)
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

-- | Transport morphisms

-- A path between two objects gives a morphism between them, and a path over
-- it in any of the families of a CwF is the same thing as an equation
-- involving that morphism.  The equations live in sets, so they are the
-- convenient form for proofs; the paths are what a path of morphisms of
-- CwFs is made of.
module Coe (N : Structures) where

  open Structures N using (C) renaming (cwf to M)

  private
    module C = Category C
    module M = Algebraic.CwF M

  coe : {x y : C.ob} → x ≡ y → C [ x , y ]
  coe {x} d = subst (λ z → C [ x , z ]) d C.id

  coe-refl : {x : C.ob} → coe (refl {x = x}) ≡ C.id
  coe-refl = transportRefl C.id

  coe∙ : {x y z : C.ob} (d : x ≡ y) (e : y ≡ z) → coe (d ∙ e) ≡ coe e C.∘ coe d
  coe∙ d =
    J (λ z e → coe (d ∙ e) ≡ coe e C.∘ coe d)
      (cong coe (sym (rUnit d)) ∙ sym (C.⋆IdR (coe d)) ∙ cong (C._∘ coe d) (sym coe-refl))

  -- substitutions
  Hom→ : {a a' u u' : C.ob} (d : a ≡ a') (e : u ≡ u') {x : C [ a , u ]} {z : C [ a' , u' ]}
       → PathP (λ i → C [ d i , e i ]) x z → coe e C.∘ x ≡ z C.∘ coe d
  Hom→ {a} {u = u} d e {x} =
    J (λ a' d → {u' : C.ob} (e : u ≡ u') {z : C [ a' , u' ]}
              → PathP (λ i → C [ d i , e i ]) x z → coe e C.∘ x ≡ z C.∘ coe d)
      (λ e → J (λ u' e → {z : C [ a , u' ]}
                       → PathP (λ i → C [ a , e i ]) x z → coe e C.∘ x ≡ z C.∘ coe refl)
               (λ {z} h → cong (C._∘ x) coe-refl ∙ C.⋆IdR x ∙ h
                        ∙ sym (C.⋆IdL z) ∙ cong (z C.∘_) (sym coe-refl))
               e)
      d e

  Hom← : {a a' u u' : C.ob} (d : a ≡ a') (e : u ≡ u') {x : C [ a , u ]} {z : C [ a' , u' ]}
       → coe e C.∘ x ≡ z C.∘ coe d → PathP (λ i → C [ d i , e i ]) x z
  Hom← {a} {u = u} d e {x} =
    J (λ a' d → {u' : C.ob} (e : u ≡ u') {z : C [ a' , u' ]}
              → coe e C.∘ x ≡ z C.∘ coe d → PathP (λ i → C [ d i , e i ]) x z)
      (λ e → J (λ u' e → {z : C [ a , u' ]}
                       → coe e C.∘ x ≡ z C.∘ coe refl → PathP (λ i → C [ a , e i ]) x z)
               (λ {z} h → sym (C.⋆IdR x) ∙ cong (C._∘ x) (sym coe-refl) ∙ h
                        ∙ cong (z C.∘_) coe-refl ∙ C.⋆IdL z)
               e)
      d e

  -- types
  Ty→ : {a a' : C.ob} (d : a ≡ a') {A : M.Ty a} {B : M.Ty a'}
      → PathP (λ i → M.Ty (d i)) A B → A ≡ B M.[ coe d ]Ty
  Ty→ {a} d {A} =
    J (λ a' d → {B : M.Ty a'} → PathP (λ i → M.Ty (d i)) A B → A ≡ B M.[ coe d ]Ty)
      (λ {B} h → h ∙ sym (M.[id]Ty B) ∙ cong (B M.[_]Ty) (sym coe-refl))
      d

  Ty← : {a a' : C.ob} (d : a ≡ a') {A : M.Ty a} {B : M.Ty a'}
      → A ≡ B M.[ coe d ]Ty → PathP (λ i → M.Ty (d i)) A B
  Ty← {a} d {A} =
    J (λ a' d → {B : M.Ty a'} → A ≡ B M.[ coe d ]Ty → PathP (λ i → M.Ty (d i)) A B)
      (λ {B} h → h ∙ cong (B M.[_]Ty) coe-refl ∙ M.[id]Ty B)
      d

  -- terms
  Tm→ : {a a' : C.ob} (d : a ≡ a') {A : M.Ty a} {B : M.Ty a'} {x : M.Tm a A} {y : M.Tm a' B}
      → x M.≡Tm[ d ] y → x M.≡Tm y M.[ coe d ]Tm
  Tm→ {a} d {A} {x = x} =
    J (λ a' d → {B : M.Ty a'} {y : M.Tm a' B} → x M.≡Tm[ d ] y → x M.≡Tm y M.[ coe d ]Tm)
      (λ {B} {y} h → h M.∙Tm M.symTm (M.[id]Tm y) M.∙Tm M.cong[]Tm M.reflTm (sym coe-refl))
      d

  Tm← : {a a' : C.ob} (d : a ≡ a') {A : M.Ty a} {B : M.Ty a'} {x : M.Tm a A} {y : M.Tm a' B}
      → x M.≡Tm y M.[ coe d ]Tm → x M.≡Tm[ d ] y
  Tm← {a} d {A} {x = x} =
    J (λ a' d → {B : M.Ty a'} {y : M.Tm a' B} → x M.≡Tm y M.[ coe d ]Tm → x M.≡Tm[ d ] y)
      (λ {B} {y} h → h M.∙Tm M.cong[]Tm M.reflTm coe-refl M.∙Tm M.[id]Tm y)
      d

  -- context extension: the transport morphism between two extended contexts
  -- commutes with the projections
  coe▹ : {a a' : C.ob} (d : a ≡ a') {A : M.Ty a} {B : M.Ty a'}
         (T : PathP (λ i → M.Ty (d i)) A B)
       → (M.p C.∘ coe (λ i → d i M.▹ T i) ≡ coe d C.∘ M.p)
       × (M.q M.[ coe (λ i → d i M.▹ T i) ]Tm M.≡Tm M.q)
  coe▹ {a} d {A} =
    J (λ a' d → {B : M.Ty a'} (T : PathP (λ i → M.Ty (d i)) A B)
              → (M.p C.∘ coe (λ i → d i M.▹ T i) ≡ coe d C.∘ M.p)
              × (M.q M.[ coe (λ i → d i M.▹ T i) ]Tm M.≡Tm M.q))
      (λ T → J (λ B T → (M.p C.∘ coe (λ i → a M.▹ T i) ≡ coe refl C.∘ M.p)
                      × (M.q M.[ coe (λ i → a M.▹ T i) ]Tm M.≡Tm M.q))
               ( cong (M.p C.∘_) coe-refl ∙ C.⋆IdL M.p
                 ∙ sym (C.⋆IdR M.p) ∙ cong (C._∘ M.p) (sym coe-refl)
               , M.cong[]Tm M.reflTm coe-refl M.∙Tm M.[id]Tm M.q)
               T)
      d

-- | Every morphism out of the syntax is the interpretation

-- A morphism of CwFs from the syntax that preserves the structure for each
-- type former, as one record (for the same reason as `Structures`)
record Morphism (N : Structures)
       : Type (ℓ-max (ℓ-max (Structures.ℓOb N) (Structures.ℓHom N))
                     (ℓ-max (Structures.ℓTy N) (Structures.ℓTm N))) where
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

module Uniqueness (N : Structures) (K : Morphism N) where

  open Structures N using (ℓOb; ℓHom; ℓTy; ℓTm; C)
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

  open Coe N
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

  -- That `F` and the interpretation agree is a path for contexts.  For
  -- everything else it is an equation involving the transport morphisms along
  -- those paths, and a proposition.  The statements are over arbitrary paths
  -- `Γᴾ`, so that the cases of the induction below can be proved beforehand.
  -- They are opaque: nothing below needs to look inside them except the
  -- proofs of the cases, and comparing two of them is then a comparison of
  -- their arguments.
  opaque
    TyE : (Γᴾ : F₀ Γ ≡ G) (A : Ty Γ) (AM : M.Ty G) → Type ℓTy
    TyE Γᴾ A AM = F.tyMorph A ≡ AM M.[ coe Γᴾ ]Ty

    SubE : (Δᴾ : F₀ Δ ≡ GΔ) (Γᴾ : F₀ Γ ≡ G) (σ : Subst Δ Γ) (σM : C [ GΔ , G ]) → Type ℓHom
    SubE Δᴾ Γᴾ σ σM = coe Γᴾ C.∘ F₁ σ ≡ σM C.∘ coe Δᴾ

    TmE : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} (a : Tm Γ A) {AM : M.Ty G} (aM : M.Tm G AM)
        → Type (ℓ-max ℓTy ℓTm)
    TmE Γᴾ a aM = F.tmMorph a M.≡Tm aM M.[ coe Γᴾ ]Tm

    isPropTyE : {Γᴾ : F₀ Γ ≡ G} {A : Ty Γ} {AM : M.Ty G} → isProp (TyE Γᴾ A AM)
    isPropTyE = M.isSetTy _ _ _

    isPropSubE : {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G} {σ : Subst Δ Γ} {σM : C [ GΔ , G ]}
               → isProp (SubE Δᴾ Γᴾ σ σM)
    isPropSubE = C.isSetHom _ _

    isPropTmE : {Γᴾ : F₀ Γ ≡ G} {A : Ty Γ} {a : Tm Γ A} {AM : M.Ty G} {aM : M.Tm G AM}
              → isProp (TmE Γᴾ a aM)
    isPropTmE = M.isProp≡Tm _ _

    -- the equations
    TyE→ : {Γᴾ : F₀ Γ ≡ G} {A : Ty Γ} {AM : M.Ty G}
         → TyE Γᴾ A AM → F.tyMorph A ≡ AM M.[ coe Γᴾ ]Ty
    TyE→ e = e

    SubE→ : {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G} {σ : Subst Δ Γ} {σM : C [ GΔ , G ]}
          → SubE Δᴾ Γᴾ σ σM → coe Γᴾ C.∘ F₁ σ ≡ σM C.∘ coe Δᴾ
    SubE→ e = e

    TmE→ : {Γᴾ : F₀ Γ ≡ G} {A : Ty Γ} {a : Tm Γ A} {AM : M.Ty G} {aM : M.Tm G AM}
         → TmE Γᴾ a aM → F.tmMorph a M.≡Tm aM M.[ coe Γᴾ ]Tm
    TmE→ e = e

  -- | The cases for the constructors

  module _ (Γᴾ : F₀ Γ ≡ G) where

    opaque
      unfolding TyE
      idᴾ : SubE Γᴾ Γᴾ id C.id
      idᴾ = cong (coe Γᴾ C.∘_) (F.ctxMorph .F-id) ∙ C.⋆IdL (coe Γᴾ) ∙ sym (C.⋆IdR (coe Γᴾ))

      !P : SubE Γᴾ F.preserves⟨⟩ ! (M.⟨⟩ .snd G .fst)
      !P = isContr→isProp (M.⟨⟩ .snd _) _ _

  module _ {Θᴾ : F₀ Θ ≡ GΘ} {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G}
           {σ : Subst Δ Γ} {σM : C [ GΔ , G ]} {σ' : Subst Θ Δ} {σ'M : C [ GΘ , GΔ ]} where

    opaque
      unfolding TyE
      ∘P : SubE Δᴾ Γᴾ σ σM → SubE Θᴾ Δᴾ σ' σ'M → SubE Θᴾ Γᴾ (σ ∘ σ') (σM C.∘ σ'M)
      ∘P σᴾ σ'ᴾ =
          cong (coe Γᴾ C.∘_) (F.ctxMorph .F-seq σ' σ)
        ∙ C.⋆Assoc (F₁ σ') (F₁ σ) (coe Γᴾ)
        ∙ cong (C._∘ F₁ σ') σᴾ
        ∙ sym (C.⋆Assoc (F₁ σ') (coe Δᴾ) σM)
        ∙ cong (σM C.∘_) σ'ᴾ
        ∙ C.⋆Assoc (coe Θᴾ) σ'M σM

  module _ {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G} {σ : Subst Δ Γ} {σM : C [ GΔ , G ]} where

    opaque
      unfolding TyE
      []TyP : {A : Ty Γ} {AM : M.Ty G}
            → TyE Γᴾ A AM → SubE Δᴾ Γᴾ σ σM → TyE Δᴾ (A [ σ ]Ty) (AM M.[ σM ]Ty)
      []TyP {AM = AM} Aᴾ σᴾ =
          F.preserves[]Ty σ
        ∙ cong (M._[ F₁ σ ]Ty) Aᴾ
        ∙ sym (M.[][]Ty AM (F₁ σ) (coe Γᴾ))
        ∙ cong (AM M.[_]Ty) σᴾ
        ∙ M.[][]Ty AM (coe Δᴾ) σM

      []TmP : {A : Ty Γ} {a : Tm Γ A} {AM : M.Ty G} {aM : M.Tm G AM}
            → TmE Γᴾ a aM → SubE Δᴾ Γᴾ σ σM → TmE Δᴾ (a [ σ ]Tm) (aM M.[ σM ]Tm)
      []TmP {a = a} {aM = aM} aᴾ σᴾ =
              F[]Tm a σ
        M.∙Tm M.cong[]Tm aᴾ refl
        M.∙Tm M.symTm (M.[][]Tm aM (F₁ σ) (coe Γᴾ))
        M.∙Tm M.cong[]Tm M.reflTm σᴾ
        M.∙Tm M.[][]Tm aM (coe Δᴾ) σM

  -- context extension
  module _ (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM) where

    private
      pres : F₀ (Γ ▹ A) ≡ F₀ Γ M.▹ F.tyMorph A
      pres = F.preserves▹ Γ A

      step : F₀ Γ M.▹ F.tyMorph A ≡ G M.▹ AM
      step i = Γᴾ i M.▹ Ty← Γᴾ (TyE→ Aᴾ) i

      presp' : M.p C.∘ coe pres ≡ F₁ p
      presp' = sym (Hom→ pres refl F.preservesp) ∙ cong (C._∘ F₁ p) coe-refl ∙ C.⋆IdR (F₁ p)

    opaque
      unfolding TyE
      ▹P : F₀ (Γ ▹ A) ≡ G M.▹ AM
      ▹P = pres ∙ step

      -- it differs from its second step by the first one
      ▹P-sq : PathP (λ i → ▹P i ≡ Γᴾ i M.▹ Ty← Γᴾ (TyE→ Aᴾ) i) pres refl
      ▹P-sq i j = compPath-filler' pres step (~ j) i

    opaque
      unfolding ▹P TyE
      pP : SubE ▹P Γᴾ p M.p
      pP = sym ( cong (M.p C.∘_) (coe∙ pres step)
               ∙ C.⋆Assoc (coe pres) (coe step) M.p
               ∙ cong (C._∘ coe pres) (coe▹ Γᴾ (Ty← Γᴾ Aᴾ) .fst)
               ∙ sym (C.⋆Assoc (coe pres) M.p (coe Γᴾ))
               ∙ cong (coe Γᴾ C.∘_) presp')

      qP : TmE ▹P q M.q
      qP =       Tm→ pres (_ , F.preservesq)
           M.∙Tm M.cong[]Tm (M.symTm (coe▹ Γᴾ (Ty← Γᴾ Aᴾ) .snd)) refl
           M.∙Tm M.symTm (M.[][]Tm M.q (coe pres) (coe step))
           M.∙Tm M.cong[]Tm M.reflTm (sym (coe∙ pres step))

      ⟨⟩P : {a : Tm Γ A} {aM : M.Tm G AM} → TmE Γᴾ a aM → SubE Γᴾ ▹P ⟨ a ⟩ M.⟨ aM ⟩
      ⟨⟩P {a} {aM} aᴾ = M.⟪⟫-ext e1 e2
        where
          e1 : M.p C.∘ (coe ▹P C.∘ F₁ ⟨ a ⟩) ≡ M.p C.∘ (M.⟨ aM ⟩ C.∘ coe Γᴾ)
          e1 = C.⋆Assoc (F₁ ⟨ a ⟩) (coe ▹P) M.p
             ∙ cong (C._∘ F₁ ⟨ a ⟩) (sym pP)
             ∙ sym (C.⋆Assoc (F₁ ⟨ a ⟩) (F₁ p) (coe Γᴾ))
             ∙ cong (coe Γᴾ C.∘_) ( sym (F.ctxMorph .F-seq ⟨ a ⟩ p)
                                  ∙ cong F₁ (p∘⟨⟩≡id a)
                                  ∙ F.ctxMorph .F-id)
             ∙ C.⋆IdL (coe Γᴾ)
             ∙ sym (C.⋆IdR (coe Γᴾ))
             ∙ cong (C._∘ coe Γᴾ) (sym (M.p∘⟨⟩≡id aM))
             ∙ sym (C.⋆Assoc (coe Γᴾ) M.⟨ aM ⟩ M.p)

          e2 : M.q M.[ coe ▹P C.∘ F₁ ⟨ a ⟩ ]Tm M.≡Tm M.q M.[ M.⟨ aM ⟩ C.∘ coe Γᴾ ]Tm
          e2 =       M.[][]Tm M.q (F₁ ⟨ a ⟩) (coe ▹P)
               M.∙Tm M.cong[]Tm (M.symTm qP) refl
               M.∙Tm M.symTm (F[]Tm q ⟨ a ⟩)
               M.∙Tm F.tmMorph≡Tm (S.q[⟨⟩]Tm a)
               M.∙Tm aᴾ
               M.∙Tm M.cong[]Tm (M.symTm (M.q[⟨⟩]Tm aM)) refl
               M.∙Tm M.symTm (M.[][]Tm M.q (coe Γᴾ) M.⟨ aM ⟩)

  opaque
    unfolding TyE
    ⁺P : (Δᴾ : F₀ Δ ≡ GΔ) (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
         {σ : Subst Δ Γ} {σM : C [ GΔ , G ]} (σᴾ : SubE Δᴾ Γᴾ σ σM)
       → SubE (▹P Δᴾ ([]TyP Aᴾ σᴾ)) (▹P Γᴾ Aᴾ) (σ ⁺) (σM M.⁺)
    ⁺P {Δ = Δ} {GΔ = GΔ} {Γ = Γ} {G = G} Δᴾ Γᴾ {A} {AM} Aᴾ {σ} {σM} σᴾ = M.⟪⟫-ext e1 e2
      where
        θ' : C [ F₀ (Γ ▹ A) , G M.▹ AM ]
        θ' = coe (▹P Γᴾ Aᴾ)

        θ'' : C [ F₀ (Δ ▹ A [ σ ]Ty) , GΔ M.▹ AM M.[ σM ]Ty ]
        θ'' = coe (▹P Δᴾ ([]TyP Aᴾ σᴾ))

        σ⁺ : Subst (Δ ▹ A [ σ ]Ty) (Γ ▹ A)
        σ⁺ = σ ⁺

        σM⁺ : C [ GΔ M.▹ AM M.[ σM ]Ty , G M.▹ AM ]
        σM⁺ = σM M.⁺

        e1 : M.p C.∘ (θ' C.∘ F₁ σ⁺) ≡ M.p C.∘ (σM⁺ C.∘ θ'')
        e1 = C.⋆Assoc (F₁ σ⁺) θ' M.p
           ∙ cong (C._∘ F₁ σ⁺) (sym (pP Γᴾ Aᴾ))
           ∙ sym (C.⋆Assoc (F₁ σ⁺) (F₁ p) (coe Γᴾ))
           ∙ cong (coe Γᴾ C.∘_) ( sym (F.ctxMorph .F-seq σ⁺ p)
                                ∙ cong F₁ (p∘⁺ σ)
                                ∙ F.ctxMorph .F-seq p σ)
           ∙ C.⋆Assoc (F₁ p) (F₁ σ) (coe Γᴾ)
           ∙ cong (C._∘ F₁ p) σᴾ
           ∙ sym (C.⋆Assoc (F₁ p) (coe Δᴾ) σM)
           ∙ cong (σM C.∘_) (pP Δᴾ ([]TyP Aᴾ σᴾ))
           ∙ C.⋆Assoc θ'' M.p σM
           ∙ cong (C._∘ θ'') (sym (M.p∘⁺ σM))
           ∙ sym (C.⋆Assoc θ'' σM⁺ M.p)

        e2 : M.q M.[ θ' C.∘ F₁ σ⁺ ]Tm M.≡Tm M.q M.[ σM⁺ C.∘ θ'' ]Tm
        e2 =       M.[][]Tm M.q (F₁ σ⁺) θ'
             M.∙Tm M.cong[]Tm (M.symTm (qP Γᴾ Aᴾ)) refl
             M.∙Tm M.symTm (F[]Tm q σ⁺)
             M.∙Tm F.tmMorph≡Tm (S.q[⁺]Tm σ)
             M.∙Tm qP Δᴾ ([]TyP Aᴾ σᴾ)
             M.∙Tm M.cong[]Tm (M.symTm (M.q[⁺]Tm σM)) refl
             M.∙Tm M.symTm (M.[][]Tm M.q θ'' σM⁺)

  -- a factorisation of a transport morphism extends to the extended contexts
  opaque
    unfolding TyE
    ▹split : (Xᴾ : F₀ Γ ≡ GΔ) (Yᴾ : F₀ Γ ≡ G) {w : C [ GΔ , G ]} (e : coe Yᴾ ≡ w C.∘ coe Xᴾ)
             {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Yᴾ A AM) (Aᴾ' : TyE Xᴾ A (AM M.[ w ]Ty))
           → coe (▹P Yᴾ Aᴾ) ≡ w M.⁺ C.∘ coe (▹P Xᴾ Aᴾ')
    ▹split {Γ = Γ} {GΔ = GΔ} {G = G} Xᴾ Yᴾ {w} e {A} {AM} Aᴾ Aᴾ' = M.⟪⟫-ext e1 e2
      where
        θ : C [ F₀ (Γ ▹ A) , GΔ M.▹ AM M.[ w ]Ty ]
        θ = coe (▹P Xᴾ Aᴾ')

        e1 : M.p C.∘ coe (▹P Yᴾ Aᴾ) ≡ M.p C.∘ (w M.⁺ C.∘ θ)
        e1 = sym (pP Yᴾ Aᴾ)
           ∙ cong (C._∘ F₁ p) e
           ∙ sym (C.⋆Assoc (F₁ p) (coe Xᴾ) w)
           ∙ cong (w C.∘_) (pP Xᴾ Aᴾ')
           ∙ C.⋆Assoc θ M.p w
           ∙ cong (C._∘ θ) (sym (M.p∘⁺ w))
           ∙ sym (C.⋆Assoc θ (w M.⁺) M.p)

        e2 : M.q M.[ coe (▹P Yᴾ Aᴾ) ]Tm M.≡Tm M.q M.[ w M.⁺ C.∘ θ ]Tm
        e2 =       M.symTm (qP Yᴾ Aᴾ)
             M.∙Tm qP Xᴾ Aᴾ'
             M.∙Tm M.cong[]Tm (M.symTm (M.q[⁺]Tm w)) refl
             M.∙Tm M.symTm (M.[][]Tm M.q θ (w M.⁺))

  -- the two laws of types that contexts depend on
  opaque
    unfolding TyE
    [id]TyP : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
            → PathP (λ i → TyE Γᴾ ([id]Ty A i) (M.[id]Ty AM i)) ([]TyP Aᴾ (idᴾ Γᴾ)) Aᴾ
    [id]TyP Γᴾ Aᴾ = isProp→PathP (λ i → M.isSetTy _ _ _) _ _

    [][]TyP : {Θᴾ : F₀ Θ ≡ GΘ} {Δᴾ : F₀ Δ ≡ GΔ} {Γᴾ : F₀ Γ ≡ G}
              {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
              {σ' : Subst Θ Δ} {σ'M : C [ GΘ , GΔ ]} (σ'ᴾ : SubE Θᴾ Δᴾ σ' σ'M)
              {σ : Subst Δ Γ} {σM : C [ GΔ , G ]} (σᴾ : SubE Δᴾ Γᴾ σ σM)
            → PathP (λ i → TyE Θᴾ ([][]Ty A σ' σ i) (M.[][]Ty AM σ'M σM i))
                    ([]TyP Aᴾ (∘P σᴾ σ'ᴾ)) ([]TyP ([]TyP Aᴾ σᴾ) σ'ᴾ)
    [][]TyP Aᴾ σ'ᴾ σᴾ = isProp→PathP (λ i → M.isSetTy _ _ _) _ _

  -- the unit type
  module _ (Γᴾ : F₀ Γ ≡ G) where

    opaque
      unfolding TyE
      UnitTyP : TyE Γᴾ UnitTy MU.UnitTy
      UnitTyP = FU.preservesUnitTy ∙ sym (MU.Unit[]Ty (coe Γᴾ))

      -- both sides are terms of (a type equal to) the unit type
      unitP : TmE Γᴾ unit MU.unit
      unitP =       M.symTm (M.subst≡Tm FU.preservesUnitTy (F.tmMorph unit))
              M.∙Tm M.≡→≡Tm (MU.Unitη _)
              M.∙Tm M.symTm (MU.unit[]Tm (coe Γᴾ))

  -- Π-types
  module _ (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM) where

    private
      pres : F₀ (Γ ▹ A) ≡ F₀ Γ M.▹ F.tyMorph A
      pres = F.preserves▹ Γ A

      step : F₀ Γ M.▹ F.tyMorph A ≡ G M.▹ AM
      step i = Γᴾ i M.▹ Ty← Γᴾ (TyE→ Aᴾ) i

      -- `F A` and `AM [ coe Γᴾ ]` are equal by `Aᴾ`; this is the transport
      -- morphism between the two extensions of `F₀ Γ`
      w : C [ F₀ Γ M.▹ F.tyMorph A , F₀ Γ M.▹ AM M.[ coe Γᴾ ]Ty ]
      w = coe (λ i → F₀ Γ M.▹ TyE→ Aᴾ i)

      Γᴾ⁺ : C [ F₀ Γ M.▹ AM M.[ coe Γᴾ ]Ty , G M.▹ AM ]
      Γᴾ⁺ = coe Γᴾ M.⁺

    opaque
      unfolding ▹P TyE
      -- The lemma for binders: the transport morphism between the extended
      -- contexts is the weakening of the one between the contexts
      step≡ : coe step ≡ Γᴾ⁺ C.∘ w
      step≡ = M.⟪⟫-ext e1 e2
        where
          e1 : M.p C.∘ coe step ≡ M.p C.∘ (Γᴾ⁺ C.∘ w)
          e1 = coe▹ Γᴾ (Ty← Γᴾ Aᴾ) .fst
             ∙ cong (coe Γᴾ C.∘_) ( sym (C.⋆IdR M.p) ∙ cong (C._∘ M.p) (sym coe-refl)
                                  ∙ sym (coe▹ refl Aᴾ .fst))
             ∙ C.⋆Assoc w M.p (coe Γᴾ)
             ∙ cong (C._∘ w) (sym (M.p∘⁺ (coe Γᴾ)))
             ∙ sym (C.⋆Assoc w Γᴾ⁺ M.p)

          e2 : M.q M.[ coe step ]Tm M.≡Tm M.q M.[ Γᴾ⁺ C.∘ w ]Tm
          e2 =       coe▹ Γᴾ (Ty← Γᴾ Aᴾ) .snd
               M.∙Tm M.symTm (coe▹ refl Aᴾ .snd)
               M.∙Tm M.cong[]Tm (M.symTm (M.q[⁺]Tm (coe Γᴾ))) refl
               M.∙Tm M.symTm (M.[][]Tm M.q w Γᴾ⁺)

      -- the transport morphism of an extended context, in three steps
      ▹P≡ : coe (▹P Γᴾ Aᴾ) ≡ (Γᴾ⁺ C.∘ w) C.∘ coe pres
      ▹P≡ = coe∙ pres step ∙ cong (C._∘ coe pres) step≡

      -- so things over `G ▹ AM` can be moved to `F₀ Γ` either way
      underTy : (X : M.Ty (G M.▹ AM))
              → PathP (λ i → M.Ty (F₀ Γ M.▹ TyE→ Aᴾ i)) (X M.[ coe step ]Ty) (X M.[ Γᴾ⁺ ]Ty)
      underTy X = Ty← (λ i → F₀ Γ M.▹ TyE→ Aᴾ i) (cong (X M.[_]Ty) step≡ ∙ M.[][]Ty X w Γᴾ⁺)

      underTm : {X : M.Ty (G M.▹ AM)} (x : M.Tm (G M.▹ AM) X)
              → x M.[ coe step ]Tm M.≡Tm[ (λ i → F₀ Γ M.▹ TyE→ Aᴾ i) ] x M.[ Γᴾ⁺ ]Tm
      underTm x = Tm← (λ i → F₀ Γ M.▹ TyE→ Aᴾ i)
                      (M.cong[]Tm M.reflTm step≡ M.∙Tm M.[][]Tm x w Γᴾ⁺)

      -- splitting an equation over `▹P Γᴾ Aᴾ` into the part over `preserves▹`
      splitTy : {B : Ty (Γ ▹ A)} {BM : M.Ty (G M.▹ AM)}
              → TyE (▹P Γᴾ Aᴾ) B BM
              → PathP (λ i → M.Ty (pres i)) (F.tyMorph B) (BM M.[ coe step ]Ty)
      splitTy {BM = BM} Bᴾ =
        Ty← pres (Bᴾ ∙ cong (BM M.[_]Ty) (coe∙ pres step) ∙ M.[][]Ty BM (coe pres) (coe step))

      splitTm : {B : Ty (Γ ▹ A)} {f : Tm (Γ ▹ A) B} {BM : M.Ty (G M.▹ AM)} {fM : M.Tm (G M.▹ AM) BM}
              → TmE (▹P Γᴾ Aᴾ) f fM
              → F.tmMorph f M.≡Tm[ pres ] fM M.[ coe step ]Tm
      splitTm {fM = fM} fᴾ =
        Tm← pres (      fᴾ
                  M.∙Tm M.cong[]Tm M.reflTm (coe∙ pres step)
                  M.∙Tm M.[][]Tm fM (coe pres) (coe step))

      -- `lam` under the binder lemma
      lamUnder : {X : M.Ty (G M.▹ AM)} (x : M.Tm (G M.▹ AM) X)
               → MΠ.lam (x M.[ coe step ]Tm) M.≡Tm MΠ.lam (x M.[ Γᴾ⁺ ]Tm)
      lamUnder x = (λ i → MΠ.ΠTy (TyE→ Aᴾ i) (underTm x .fst i)) , (λ i → MΠ.lam (underTm x .snd i))

      ΠTyP : {B : Ty (Γ ▹ A)} {BM : M.Ty (G M.▹ AM)}
           → TyE (▹P Γᴾ Aᴾ) B BM → TyE Γᴾ (ΠTy A B) (MΠ.ΠTy AM BM)
      ΠTyP {B} {BM} Bᴾ =
          FΠ.preservesΠTy A B (splitTy Bᴾ)
        ∙ (λ i → MΠ.ΠTy (TyE→ Aᴾ i) (underTy BM i))
        ∙ sym (MΠ.Π[]Ty AM BM (coe Γᴾ))

      lamP : {B : Ty (Γ ▹ A)} {f : Tm (Γ ▹ A) B} {BM : M.Ty (G M.▹ AM)} {fM : M.Tm (G M.▹ AM) BM}
           → TmE (▹P Γᴾ Aᴾ) f fM → TmE Γᴾ (lam f) (MΠ.lam fM)
      lamP {f = f} {fM = fM} fᴾ =
              FΠ.preserves-lam f (splitTm fᴾ .fst) (splitTm fᴾ .snd)
        M.∙Tm lamUnder fM
        M.∙Tm M.symTm (MΠ.lam[]Tm fM (coe Γᴾ))

      -- `app` is preserved because `lam` is, and they are inverse
      appP : {B : Ty (Γ ▹ A)} {BM : M.Ty (G M.▹ AM)} (Bᴾ : TyE (▹P Γᴾ Aᴾ) B BM)
             {t : Tm Γ (ΠTy A B)} {tM : M.Tm G (MΠ.ΠTy AM BM)}
           → TmE Γᴾ t tM → TmE (▹P Γᴾ Aᴾ) (app t) (MΠ.app tM)
      appP {B} {BM} Bᴾ {t} {tM} tᴾ =
              Tm→ pres (pB , pf)
        M.∙Tm M.cong[]Tm (M.≡→≡Tm f'≡) refl
        M.∙Tm M.symTm (M.[][]Tm uM (coe pres) (coe step))
        M.∙Tm M.cong[]Tm M.reflTm (sym (coe∙ pres step))
        where
          uM : M.Tm (G M.▹ AM) BM
          uM = MΠ.app tM

          pB : PathP (λ i → M.Ty (pres i)) (F.tyMorph B) (BM M.[ coe step ]Ty)
          pB = splitTy Bᴾ

          -- the image of `app t`, moved along `preserves▹`
          f' : M.Tm (F₀ Γ M.▹ F.tyMorph A) (BM M.[ coe step ]Ty)
          f' = transport (λ i → M.Tm (pres i) (pB i)) (F.tmMorph (app t))

          pf : PathP (λ i → M.Tm (pres i) (pB i)) (F.tmMorph (app t)) f'
          pf = transport-filler (λ i → M.Tm (pres i) (pB i)) (F.tmMorph (app t))

          lam≡ : MΠ.lam f' ≡ MΠ.lam (uM M.[ coe step ]Tm)
          lam≡ = M.≡Tm→≡ (      M.symTm (FΠ.preserves-lam (app t) pB pf)
                          M.∙Tm F.tmMorph≡Tm (S.≡→≡Tm (Πη t))
                          M.∙Tm tᴾ
                          M.∙Tm M.cong[]Tm (M.≡→≡Tm (sym (MΠ.Πη tM))) refl
                          M.∙Tm MΠ.lam[]Tm uM (coe Γᴾ)
                          M.∙Tm M.symTm (lamUnder uM))

          f'≡ : f' ≡ uM M.[ coe step ]Tm
          f'≡ = sym (MΠ.Πβ f') ∙ cong MΠ.app lam≡ ∙ MΠ.Πβ (uM M.[ coe step ]Tm)

    -- Σ-types

    private
      -- a pair over `G`, as a pair over `F₀ Γ` equal to the pair of its
      -- transported components
      PairUnder : {BM : M.Ty (G M.▹ AM)} (aM : M.Tm G AM) (bM : M.Tm G (BM M.[ M.⟨ aM ⟩ ]Ty))
                → Type (ℓ-max ℓTy ℓTm)
      PairUnder {BM} aM bM =
        Σ[ a1 ∈ M.Tm (F₀ Γ) (F.tyMorph A) ]
        Σ[ b1 ∈ M.Tm (F₀ Γ) (BM M.[ coe step ]Ty M.[ M.⟨ a1 ⟩ ]Ty) ]
          (a1 M.≡Tm aM M.[ coe Γᴾ ]Tm)
        × (b1 M.≡Tm bM M.[ coe Γᴾ ]Tm)
        × (MΣ.pair a1 b1 M.≡Tm MΣ.pair aM bM M.[ coe Γᴾ ]Tm)

    opaque
      unfolding TyE
      ΣTyP : {B : Ty (Γ ▹ A)} {BM : M.Ty (G M.▹ AM)}
           → TyE (▹P Γᴾ Aᴾ) B BM → TyE Γᴾ (ΣTy A B) (MΣ.ΣTy AM BM)
      ΣTyP {B} {BM} Bᴾ =
          FΣ.preservesΣTy A B (splitTy Bᴾ)
        ∙ (λ i → MΣ.ΣTy (TyE→ Aᴾ i) (underTy BM i))
        ∙ sym (MΣ.Σ[]Ty AM BM (coe Γᴾ))

      pairUnder : {BM : M.Ty (G M.▹ AM)} (aM : M.Tm G AM) (bM : M.Tm G (BM M.[ M.⟨ aM ⟩ ]Ty))
                → PairUnder aM bM
      pairUnder {BM} aM bM = a1 , b1 , (TyE→ Aᴾ , pa) , (((λ i → T i) , pb) M.∙Tm M.symTm b≡2) , pp
        where
          a2 : M.Tm (F₀ Γ) (AM M.[ coe Γᴾ ]Ty)
          a2 = aM M.[ coe Γᴾ ]Tm

          a1 : M.Tm (F₀ Γ) (F.tyMorph A)
          a1 = transport (λ i → M.Tm (F₀ Γ) (TyE→ Aᴾ (~ i))) a2

          pa : PathP (λ i → M.Tm (F₀ Γ) (TyE→ Aᴾ i)) a1 a2
          pa = symP (transport-filler (λ i → M.Tm (F₀ Γ) (TyE→ Aᴾ (~ i))) a2)

          b2 : M.Tm (F₀ Γ) (BM M.[ Γᴾ⁺ ]Ty M.[ M.⟨ a2 ⟩ ]Ty)
          b2 = subst (M.Tm (F₀ Γ)) (M.[⟨⟩][]Ty BM aM (coe Γᴾ)) (bM M.[ coe Γᴾ ]Tm)

          b≡2 : bM M.[ coe Γᴾ ]Tm M.≡Tm b2
          b≡2 = M.symTm (M.subst≡Tm _ _)

          T : I → M.Ty (F₀ Γ)
          T i = underTy BM i M.[ M.⟨ pa i ⟩ ]Ty

          b1 : M.Tm (F₀ Γ) (BM M.[ coe step ]Ty M.[ M.⟨ a1 ⟩ ]Ty)
          b1 = transport (λ i → M.Tm (F₀ Γ) (T (~ i))) b2

          pb : PathP (λ i → M.Tm (F₀ Γ) (T i)) b1 b2
          pb = symP (transport-filler (λ i → M.Tm (F₀ Γ) (T (~ i))) b2)

          pp : MΣ.pair a1 b1 M.≡Tm MΣ.pair aM bM M.[ coe Γᴾ ]Tm
          pp =       ( (λ i → MΣ.ΣTy (TyE→ Aᴾ i) (underTy BM i))
                     , (λ i → MΣ.pair {A = TyE→ Aᴾ i} {B = underTy BM i} (pa i) (pb i)))
               M.∙Tm M.symTm (MΣ.pair[]Tm aM bM (coe Γᴾ) {b' = b2} b≡2)

      -- the two components of a pair are determined by the pair
      pairInj : {X : M.Ty (F₀ Γ)} {Y : M.Ty (F₀ Γ M.▹ X)}
                {a a' : M.Tm (F₀ Γ) X} {b : M.Tm (F₀ Γ) (Y M.[ M.⟨ a ⟩ ]Ty)}
                {b' : M.Tm (F₀ Γ) (Y M.[ M.⟨ a' ⟩ ]Ty)}
              → MΣ.pair a b M.≡Tm MΣ.pair a' b'
              → (a ≡ a') × (b M.≡Tm b')
      pairInj {Y = Y} {a} {a'} {b} {b'} e =
        cong fst r , ((λ i → Y M.[ M.⟨ r i .fst ⟩ ]Ty) , cong snd r)
        where
          r : Path (Σ[ x ∈ M.Tm (F₀ Γ) _ ] M.Tm (F₀ Γ) (Y M.[ M.⟨ x ⟩ ]Ty)) (a , b) (a' , b')
          r = sym (MΣ.Σβ a b) ∙ cong (Iso.fun (MΣ.ΣTmIso _ Y)) (M.≡Tm→≡ e) ∙ MΣ.Σβ a' b'

      pairP : {B : Ty (Γ ▹ A)} {BM : M.Ty (G M.▹ AM)} (Bᴾ : TyE (▹P Γᴾ Aᴾ) B BM)
              {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM)
              {b : Tm Γ (B [ ⟨ a ⟩ ]Ty)} {bM : M.Tm G (BM M.[ M.⟨ aM ⟩ ]Ty)}
            → TmE Γᴾ b bM → TmE Γᴾ (pair a b) (MΣ.pair aM bM)
      pairP {B} {BM} Bᴾ {a} {aM} aᴾ {b} {bM} bᴾ =
              FΣ.preserves-pair a b (splitTy Bᴾ) {b' = b0} (M.symTm (M.subst≡Tm _ _))
        M.∙Tm ((λ i → MΣ.ΣTy (F.tyMorph A) (BM M.[ coe step ]Ty))
              , (λ i → MΣ.pair {B = BM M.[ coe step ]Ty} (a≡ i) (b≡ i)))
        M.∙Tm U .snd .snd .snd .snd
        where
          U : PairUnder aM bM
          U = pairUnder aM bM

          a≡ : F.tmMorph a ≡ U .fst
          a≡ = M.≡Tm→≡ (aᴾ M.∙Tm M.symTm (U .snd .snd .fst))

          -- the type of the image of `b`
          tyb : F.tyMorph (B [ ⟨ a ⟩ ]Ty) ≡ BM M.[ coe step ]Ty M.[ M.⟨ F.tmMorph a ⟩ ]Ty
          tyb = F.preserves[]Ty ⟨ a ⟩ ∙ (λ i → splitTy Bᴾ i M.[ F.preserves⟨_⟩ a i ]Ty)

          b0 : M.Tm (F₀ Γ) (BM M.[ coe step ]Ty M.[ M.⟨ F.tmMorph a ⟩ ]Ty)
          b0 = subst (M.Tm (F₀ Γ)) tyb (F.tmMorph b)

          b≡ : PathP (λ i → M.Tm (F₀ Γ) (BM M.[ coe step ]Ty M.[ M.⟨ a≡ i ⟩ ]Ty)) b0 (U .snd .fst)
          b≡ = M.≡Tm→PathP (M.subst≡Tm _ _ M.∙Tm bᴾ M.∙Tm M.symTm (U .snd .snd .snd .fst)) _

      -- the projections are preserved because pairing is
      πP : {B : Ty (Γ ▹ A)} {BM : M.Ty (G M.▹ AM)} (Bᴾ : TyE (▹P Γᴾ Aᴾ) B BM)
           {t : Tm Γ (ΣTy A B)} {tM : M.Tm G (MΣ.ΣTy AM BM)}
         → TmE Γᴾ t tM
         → TmE Γᴾ (π₁ t) (MΣ.π₁ tM) × TmE Γᴾ (π₂ t) (MΣ.π₂ tM)
      πP {B} {BM} Bᴾ {t} {tM} tᴾ =
          (M.≡→≡Tm (inj .fst) M.∙Tm U .snd .snd .fst)
        , (M.symTm (M.subst≡Tm _ _) M.∙Tm inj .snd M.∙Tm U .snd .snd .snd .fst)
        where
          U : PairUnder (MΣ.π₁ tM) (MΣ.π₂ tM)
          U = pairUnder (MΣ.π₁ tM) (MΣ.π₂ tM)

          tyb : F.tyMorph (B [ ⟨ π₁ t ⟩ ]Ty) ≡ BM M.[ coe step ]Ty M.[ M.⟨ F.tmMorph (π₁ t) ⟩ ]Ty
          tyb = F.preserves[]Ty ⟨ π₁ t ⟩ ∙ (λ i → splitTy Bᴾ i M.[ F.preserves⟨_⟩ (π₁ t) i ]Ty)

          b0 : M.Tm (F₀ Γ) (BM M.[ coe step ]Ty M.[ M.⟨ F.tmMorph (π₁ t) ⟩ ]Ty)
          b0 = subst (M.Tm (F₀ Γ)) tyb (F.tmMorph (π₂ t))

          inj : (F.tmMorph (π₁ t) ≡ U .fst) × (b0 M.≡Tm U .snd .fst)
          inj = pairInj (      M.symTm (FΣ.preserves-pair (π₁ t) (π₂ t) (splitTy Bᴾ) {b' = b0}
                                                          (M.symTm (M.subst≡Tm _ _)))
                         M.∙Tm F.tmMorph≡Tm (S.≡→≡Tm (Ση t))
                         M.∙Tm tᴾ
                         M.∙Tm M.cong[]Tm (M.≡→≡Tm (sym (MΣ.Ση tM))) refl
                         M.∙Tm M.symTm (U .snd .snd .snd .snd))

      π₁P : {B : Ty (Γ ▹ A)} {BM : M.Ty (G M.▹ AM)} (Bᴾ : TyE (▹P Γᴾ Aᴾ) B BM)
            {t : Tm Γ (ΣTy A B)} {tM : M.Tm G (MΣ.ΣTy AM BM)}
          → TmE Γᴾ t tM → TmE Γᴾ (π₁ t) (MΣ.π₁ tM)
      π₁P Bᴾ tᴾ = πP Bᴾ tᴾ .fst

      π₂P : {B : Ty (Γ ▹ A)} {BM : M.Ty (G M.▹ AM)} (Bᴾ : TyE (▹P Γᴾ Aᴾ) B BM)
            {t : Tm Γ (ΣTy A B)} {tM : M.Tm G (MΣ.ΣTy AM BM)}
          → TmE Γᴾ t tM → TmE Γᴾ (π₂ t) (MΣ.π₂ tM)
      π₂P Bᴾ tᴾ = πP Bᴾ tᴾ .snd

  -- | Types that do not depend on the context (⊥, Bool, Nat)

  -- Such a type `T` is preserved by `F`, is stable under substitution in `M`,
  -- and comes with a retyped variable for weakening into `G ▹ TM`.  The image
  -- of `Γ ▹ T` is then related to `G ▹ TM` in two ways: by `▹P`, as for any
  -- type, and by the path `pres▹T` that the preservation laws of the
  -- eliminators are stated over, followed by the weakening `wkT`.  They agree.
  module ConstTy (T : {Γ : Con} → Ty Γ) (TM : {G : C.ob} → M.Ty G)
                 (presT : {Γ : Con} → F.tyMorph (T {Γ}) ≡ TM)
                 (TM[] : {G G' : C.ob} (σ : C [ G' , G ]) → TM M.[ σ ]Ty ≡ TM)
                 (qT : {G G' : C.ob} (σ : C [ G' , G ]) → M.Tm (G' M.▹ TM) (TM M.[ σ C.∘ M.p ]Ty))
                 (qT≡q : {G G' : C.ob} (σ : C [ G' , G ]) → qT σ M.≡Tm M.q) where

    module _ (Γᴾ : F₀ Γ ≡ G) where

      opaque
        unfolding TyE
        Tᴾ : TyE Γᴾ T TM
        Tᴾ = presT ∙ sym (TM[] (coe Γᴾ))

      pres▹T : F₀ (Γ ▹ T) ≡ F₀ Γ M.▹ TM
      pres▹T = F.preserves▹ Γ T ∙ cong (F₀ Γ M.▹_) presT

      wkT : C [ F₀ Γ M.▹ TM , G M.▹ TM ]
      wkT = M.⟪_,_⟫ (coe Γᴾ C.∘ M.p) (qT (coe Γᴾ))

      private
        -- the projection and the variable along `pres▹T`
        pp : PathP (λ i → C [ pres▹T i , F₀ Γ ]) (F₁ p) M.p
        pp = compPathP' {B = λ x → C [ x , F₀ Γ ]} F.preservesp (λ i → M.p {A = presT i})

        qstep : M.q {A = F.tyMorph (T {Γ})} M.≡Tm[ cong (F₀ Γ M.▹_) presT ] M.q {A = TM}
        qstep = (λ i → presT i M.[ M.p ]Ty) , (λ i → M.q {A = presT i})

        qq : F.tmMorph (q {A = T {Γ}}) M.≡Tm[ pres▹T ] M.q
        qq = (_ , F.preservesq) M.∙Tm[] qstep

      opaque
        unfolding TyE
        splitᵀ : coe (▹P Γᴾ Tᴾ) ≡ wkT C.∘ coe pres▹T
        splitᵀ = M.⟪⟫-ext e1 e2
          where
            p∘ : M.p C.∘ coe pres▹T ≡ F₁ p
            p∘ = sym (Hom→ pres▹T refl pp) ∙ cong (C._∘ F₁ p) coe-refl ∙ C.⋆IdR (F₁ p)

            e1 : M.p C.∘ coe (▹P Γᴾ Tᴾ) ≡ M.p C.∘ (wkT C.∘ coe pres▹T)
            e1 = sym (pP Γᴾ Tᴾ)
               ∙ cong (coe Γᴾ C.∘_) (sym p∘)
               ∙ C.⋆Assoc (coe pres▹T) M.p (coe Γᴾ)
               ∙ cong (C._∘ coe pres▹T) (sym (M.p⟪⟫ (coe Γᴾ C.∘ M.p) (qT (coe Γᴾ))))
               ∙ sym (C.⋆Assoc (coe pres▹T) wkT M.p)

            e2 : M.q M.[ coe (▹P Γᴾ Tᴾ) ]Tm M.≡Tm M.q M.[ wkT C.∘ coe pres▹T ]Tm
            e2 =       M.symTm (qP Γᴾ Tᴾ)
                 M.∙Tm Tm→ pres▹T qq
                 M.∙Tm M.cong[]Tm (M.symTm (qT≡q (coe Γᴾ))) refl
                 M.∙Tm M.cong[]Tm (M.symTm (M.q⟪⟫ (coe Γᴾ C.∘ M.p) (qT (coe Γᴾ)))) refl
                 M.∙Tm M.symTm (M.[][]Tm M.q (coe pres▹T) wkT)

        -- a motive over `▹P` is one over `pres▹T`
        motiveE : {A : Ty (Γ ▹ T)} {AM : M.Ty (G M.▹ TM)}
                → TyE (▹P Γᴾ Tᴾ) A AM
                → TyE pres▹T A (AM M.[ wkT ]Ty)
        motiveE {AM = AM} Aᴾ = Aᴾ ∙ cong (AM M.[_]Ty) splitᵀ ∙ M.[][]Ty AM (coe pres▹T) wkT

        -- instantiating a motive at an element of `TM` commutes with the transport
        inst : {b : M.Tm G TM} {b' : M.Tm (F₀ Γ) TM}
             → b M.[ coe Γᴾ ]Tm M.≡Tm b'
             → (AM : M.Ty (G M.▹ TM))
             → AM M.[ M.⟨ b ⟩ ]Ty M.[ coe Γᴾ ]Ty ≡ AM M.[ wkT ]Ty M.[ M.⟨ b' ⟩ ]Ty
        inst {b} {b'} e AM =
            sym (M.[][]Ty AM (coe Γᴾ) M.⟨ b ⟩)
          ∙ cong (AM M.[_]Ty) (M.⟨⟩∘⟪⟫ b (coe Γᴾ) (qT (coe Γᴾ)) b' (qT≡q (coe Γᴾ)) e)
          ∙ M.[][]Ty AM M.⟨ b' ⟩ wkT

      -- ... as a path
      motiveᵀ : {A : Ty (Γ ▹ T)} {AM : M.Ty (G M.▹ TM)}
              → TyE (▹P Γᴾ Tᴾ) A AM
              → PathP (λ i → M.Ty (pres▹T i)) (F.tyMorph A) (AM M.[ wkT ]Ty)
      motiveᵀ Aᴾ = Ty← pres▹T (TyE→ (motiveE Aᴾ))

      opaque
        unfolding TyE
        -- and back, for terms
        unsplitᵀ : {X : M.Ty (G M.▹ TM)} (x : M.Tm (G M.▹ TM) X)
                → x M.[ wkT ]Tm M.[ coe pres▹T ]Tm M.≡Tm x M.[ coe (▹P Γᴾ Tᴾ) ]Tm
        unsplitᵀ x =       M.symTm (M.[][]Tm x (coe pres▹T) wkT)
                    M.∙Tm M.cong[]Tm M.reflTm (sym splitᵀ)

        -- the retyped variable
        qTᴾ : {X : Ty (Γ ▹ T)} {t : Tm (Γ ▹ T) X} {GΔ : C.ob} {σM : C [ G , GΔ ]}
            → F.tmMorph t M.≡Tm F.tmMorph (q {A = T {Γ}})
            → TmE (▹P Γᴾ Tᴾ) t (qT σM)
        qTᴾ {σM = σM} e =       e
                          M.∙Tm qP Γᴾ Tᴾ
                          M.∙Tm M.cong[]Tm (M.symTm (qT≡q σM)) refl

  -- the empty type
  module C⊥ = ConstTy ⊥Ty M⊥.⊥Ty F⊥.preserves⊥Ty M⊥.⊥[]Ty M⊥.q⊥ M⊥.q⊥≡q

  module _ (Γᴾ : F₀ Γ ≡ G) where

    opaque
      unfolding TyE
      ⊥-elimP : {A : Ty (Γ ▹ ⊥Ty)} {AM : M.Ty (G M.▹ M⊥.⊥Ty)}
              → TyE (▹P Γᴾ (C⊥.Tᴾ Γᴾ)) A AM
              → TmE (▹P Γᴾ (C⊥.Tᴾ Γᴾ)) (⊥-elim A) (M⊥.⊥-elim AM)
      ⊥-elimP {A} {AM} Aᴾ =
              Tm→ (C⊥.pres▹T Γᴾ) (C⊥.motiveᵀ Γᴾ Aᴾ , F⊥.preserves-⊥-elim A (C⊥.motiveᵀ Γᴾ Aᴾ))
        M.∙Tm M.cong[]Tm (M.≡→≡Tm (sym (M⊥.⊥-elim[]Tm AM (coe Γᴾ)))) refl
        M.∙Tm C⊥.unsplitᵀ Γᴾ (M⊥.⊥-elim AM)

  -- the booleans
  module CB = ConstTy BoolTy MB.BoolTy FB.preservesBoolTy MB.Bool[]Ty MB.qBool MB.qBool≡q

  module _ (Γᴾ : F₀ Γ ≡ G) where

    opaque
      unfolding TyE
      BtrueP : TmE Γᴾ Btrue MB.Btrue
      BtrueP = FB.preserves-Btrue M.∙Tm M.symTm (MB.Btrue[]Tm (coe Γᴾ))

      BfalseP : TmE Γᴾ Bfalse MB.Bfalse
      BfalseP = FB.preserves-Bfalse M.∙Tm M.symTm (MB.Bfalse[]Tm (coe Γᴾ))

      Bool-elimP : {A : Ty (Γ ▹ BoolTy)} {AM : M.Ty (G M.▹ MB.BoolTy)}
                 → TyE (▹P Γᴾ (CB.Tᴾ Γᴾ)) A AM
                 → {t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)} {tM : M.Tm G (AM M.[ M.⟨ MB.Btrue ⟩ ]Ty)}
                 → TmE Γᴾ t tM
                 → {f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty)} {fM : M.Tm G (AM M.[ M.⟨ MB.Bfalse ⟩ ]Ty)}
                 → TmE Γᴾ f fM
                 → TmE (▹P Γᴾ (CB.Tᴾ Γᴾ)) (Bool-elim A t f) (MB.Bool-elim AM (tM , fM))
      Bool-elimP {A} {AM} Aᴾ {t} {tM} tᴾ {f} {fM} fᴾ =
              Tm→ (CB.pres▹T Γᴾ)
                  ( CB.motiveᵀ Γᴾ Aᴾ
                  , FB.preserves-Bool-elim A (t , f) (CB.motiveᵀ Γᴾ Aᴾ) {tf' = t' , f'}
                                           (tᴾ M.∙Tm t≡) (fᴾ M.∙Tm f≡))
        M.∙Tm M.cong[]Tm (M.≡→≡Tm (sym (MB.Bool-elim[]Tm AM (tM , fM) (coe Γᴾ) {tf' = t' , f'} t≡ f≡))) refl
        M.∙Tm CB.unsplitᵀ Γᴾ (MB.Bool-elim AM (tM , fM))
        where
          -- the cases, in the context `F₀ Γ`
          t' : M.Tm (F₀ Γ) (AM M.[ CB.wkT Γᴾ ]Ty M.[ M.⟨ MB.Btrue ⟩ ]Ty)
          t' = subst (M.Tm (F₀ Γ)) (CB.inst Γᴾ (MB.Btrue[]Tm (coe Γᴾ)) AM) (tM M.[ coe Γᴾ ]Tm)

          f' : M.Tm (F₀ Γ) (AM M.[ CB.wkT Γᴾ ]Ty M.[ M.⟨ MB.Bfalse ⟩ ]Ty)
          f' = subst (M.Tm (F₀ Γ)) (CB.inst Γᴾ (MB.Bfalse[]Tm (coe Γᴾ)) AM) (fM M.[ coe Γᴾ ]Tm)

          t≡ : tM M.[ coe Γᴾ ]Tm M.≡Tm t'
          t≡ = M.symTm (M.subst≡Tm _ _)

          f≡ : fM M.[ coe Γᴾ ]Tm M.≡Tm f'
          f≡ = M.symTm (M.subst≡Tm _ _)

  -- the natural numbers
  module CN = ConstTy NatTy MN.NatTy FN.preservesNatTy MN.Nat[]Ty MN.qNat MN.qNat≡q

  module _ (Γᴾ : F₀ Γ ≡ G) where

    private
      ΓN : F₀ (Γ ▹ NatTy) ≡ G M.▹ MN.NatTy
      ΓN = ▹P Γᴾ (CN.Tᴾ Γᴾ)

      X : F₀ (Γ ▹ NatTy) ≡ F₀ Γ M.▹ MN.NatTy
      X = CN.pres▹T Γᴾ

      wk : C [ F₀ Γ M.▹ MN.NatTy , G M.▹ MN.NatTy ]
      wk = CN.wkT Γᴾ

    opaque
      unfolding ▹P TyE
      NzeroP : TmE Γᴾ Nzero MN.Nzero
      NzeroP = FN.preserves-Nzero M.∙Tm M.symTm (MN.Nzero[]Tm (coe Γᴾ))

      NsucP : TmE ΓN Nsuc MN.Nsuc
      NsucP =       Tm→ X (e , FN.preserves-Nsuc e)
              M.∙Tm M.cong[]Tm (M.symTm (MN.Nsuc[]Tm (coe Γᴾ))) refl
              M.∙Tm CN.unsplitᵀ Γᴾ MN.Nsuc
        where
          e : PathP (λ i → M.Ty (X i)) (F.tyMorph (NatTy [ p ]Ty)) (MN.NatTy M.[ M.p ]Ty)
          e = Ty← X ( F.preserves[]Ty p
                    ∙ cong (λ T → T M.[ F₁ p ]Ty) FN.preservesNatTy
                    ∙ MN.Nat[]Ty (F₁ p)
                    ∙ sym (cong (λ T → T M.[ coe X ]Ty) (MN.Nat[]Ty M.p) ∙ MN.Nat[]Ty (coe X)))

      Nat-elimP : {A : Ty (Γ ▹ NatTy)} {AM : M.Ty (G M.▹ MN.NatTy)}
                  (Aᴾ : TyE ΓN A AM)
                  {Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty)} {AzM : M.Tm G (AM M.[ M.⟨ MN.Nzero ⟩ ]Ty)}
                → TmE Γᴾ Az AzM
                → {As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty)}
                  {AsM : M.Tm (G M.▹ MN.NatTy M.▹ AM) (AM M.[ NS.sucS C.∘ M.p ]Ty)}
                → TmE (▹P ΓN Aᴾ) As AsM
                → TmE ΓN (Nat-elim A Az As) (NS.Nat-elimS AM AzM AsM)
      Nat-elimP {A} {AM} Aᴾ {Az} {AzM} zᴾ {As} {AsM} sᴾ =
              Tm→ X ( CN.motiveᵀ Γᴾ Aᴾ
                    , FN.preserves-Nat-elim A Az As (CN.motiveᵀ Γᴾ Aᴾ) {Az' = z'} (zᴾ M.∙Tm z≡)
                                            {As' = s'} (sp .fst) (sp .snd))
        M.∙Tm M.cong[]Tm (M.≡→≡Tm (sym (MN.Nat-elim[]Tm AM AzM (NS.As← AsM) (coe Γᴾ)
                                                        {Az' = z'} z≡ {As' = s'} s≡))) refl
        M.∙Tm CN.unsplitᵀ Γᴾ (MN.Nat-elim AM AzM (NS.As← AsM))
        where
          motE : TyE X A (AM M.[ wk ]Ty)
          motE = CN.motiveE Γᴾ Aᴾ

          -- the two cases, in the contexts over `F₀ Γ`
          z' : M.Tm (F₀ Γ) (AM M.[ wk ]Ty M.[ M.⟨ MN.Nzero ⟩ ]Ty)
          z' = subst (M.Tm (F₀ Γ)) (CN.inst Γᴾ (MN.Nzero[]Tm (coe Γᴾ)) AM) (AzM M.[ coe Γᴾ ]Tm)

          z≡ : AzM M.[ coe Γᴾ ]Tm M.≡Tm z'
          z≡ = M.symTm (M.subst≡Tm _ _)

          s' : M.Tm (F₀ Γ M.▹ MN.NatTy M.▹ AM M.[ wk ]Ty) (AM M.[ wk ]Ty M.[ MN.sucσ ]Ty)
          s' = subst (M.Tm _)
                     ( sym (M.[][]Ty AM (wk M.⁺) (MN.sucσ {A = AM}))
                     ∙ cong (AM M.[_]Ty) (NS.sucσ-nat (coe Γᴾ) AM)
                     ∙ M.[][]Ty AM MN.sucσ wk)
                     (NS.As← AsM M.[ wk M.⁺ ]Tm)

          s≡ : NS.As← AsM M.[ wk M.⁺ ]Tm M.≡Tm s'
          s≡ = M.symTm (M.subst≡Tm _ _)

          sp : F.tmMorph As M.≡Tm[ ▹P X motE ] s'
          sp = Tm← (▹P X motE)
                   (      sᴾ
                    M.∙Tm M.cong[]Tm M.reflTm (▹split X ΓN (CN.splitᵀ Γᴾ) Aᴾ motE)
                    M.∙Tm M.[][]Tm AsM (coe (▹P X motE)) (wk M.⁺)
                    M.∙Tm M.cong[]Tm (M.cong[]Tm (M.symTm (NS.As←≡ AsM)) refl M.∙Tm s≡) refl)

  -- equality types
  module _ (w : HasEq t) (Γᴾ : F₀ Γ ≡ G) where

    private
      module E   = Eq-Structure (ME w)
      module FEq = Eq-Morphism (FE w)

    opaque
      unfolding TyE
      EqTyP : {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
              {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM)
              {b : Tm Γ A} {bM : M.Tm G AM} (bᴾ : TmE Γᴾ b bM)
            → TyE Γᴾ (EqTy w A a b) (E.EqTy AM aM bM)
      EqTyP {A} {AM} Aᴾ {a} {aM} aᴾ {b} {bM} bᴾ =
          FEq.preservesEqTy A a b
        ∙ (λ i → E.EqTy (Aᴾ i) (M.≡Tm→PathP aᴾ Aᴾ i) (M.≡Tm→PathP bᴾ Aᴾ i))
        ∙ sym (E.Eq[]Ty AM aM bM (coe Γᴾ))

      reflEqP : {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
                {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM)
              → TmE Γᴾ (reflEq {w = w} a) (E.eqIntro {a = aM} refl)
      reflEqP {A} {AM} Aᴾ {a} {aM} aᴾ =
              F.tmMorph≡Tm (S.symTm (eqIntroS≡ w {a = a} refl))
        M.∙Tm FEq.preserves-eqIntro {a = a} refl
        M.∙Tm ( (λ i → E.EqTy (Aᴾ i) (M.≡Tm→PathP aᴾ Aᴾ i) (M.≡Tm→PathP aᴾ Aᴾ i))
              , (λ i → E.eqIntro {A = Aᴾ i} {a = M.≡Tm→PathP aᴾ Aᴾ i} refl))
        M.∙Tm M.symTm (E.eqIntro[]Tm refl (coe Γᴾ))

  -- identity types
  module _ (w : HasId t) where

    private
      module I   = Id-Structure (MI w)
      module FId = Id-Morphism (FI w)
      module SI  = Id-Structure (SynId w)
      module IS  = IdSingle M (MI w)

    module _ (Γᴾ : F₀ Γ ≡ G) where

      opaque
        unfolding TyE
        IdTyP : {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
                {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM)
                {b : Tm Γ A} {bM : M.Tm G AM} (bᴾ : TmE Γᴾ b bM)
              → TyE Γᴾ (IdTy w A a b) (I.IdTy AM aM bM)
        IdTyP {A} {AM} Aᴾ {a} {aM} aᴾ {b} {bM} bᴾ =
            FId.preservesIdTy A a b
          ∙ (λ i → I.IdTy (Aᴾ i) (M.≡Tm→PathP aᴾ Aᴾ i) (M.≡Tm→PathP bᴾ Aᴾ i))
          ∙ sym (I.Id[]Ty AM aM bM (coe Γᴾ))

        reflIdP : {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
                  {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM)
                → TmE Γᴾ (reflId {w = w} a) (I.reflId aM)
        reflIdP {A} {AM} Aᴾ {a} {aM} aᴾ =
                FId.preserves-reflId a
          M.∙Tm ( (λ i → I.IdTy (Aᴾ i) (M.≡Tm→PathP aᴾ Aᴾ i) (M.≡Tm→PathP aᴾ Aᴾ i))
                , (λ i → I.reflId {A = Aᴾ i} (M.≡Tm→PathP aᴾ Aᴾ i)))
          M.∙Tm M.symTm (I.reflId[]Tm aM (coe Γᴾ))

        reflId'P : {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
                   {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM)
                 → TmE Γᴾ (reflId' {w = w} a) (I.reflId' aM)
        reflId'P Aᴾ {a} {aM} aᴾ =
                F.tmMorph≡Tm (S.symTm (SI.reflId≡reflId' a))
          M.∙Tm reflIdP Aᴾ aᴾ
          M.∙Tm M.cong[]Tm (I.reflId≡reflId' aM) refl

    -- the context of the motive
    IdXP : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
           {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM)
         → TyE (▹P Γᴾ Aᴾ) (IdFrom w a) (I.IdTy (AM M.[ M.p ]Ty) (aM M.[ M.p ]Tm) M.q)
    IdXP Γᴾ Aᴾ aᴾ = IdTyP (▹P Γᴾ Aᴾ) ([]TyP Aᴾ (pP Γᴾ Aᴾ)) ([]TmP aᴾ (pP Γᴾ Aᴾ)) (qP Γᴾ Aᴾ)

    IdCtxP : (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
             {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM)
           → F₀ (IdCtx w A a) ≡ I.IdCtx AM aM
    IdCtxP Γᴾ Aᴾ aᴾ = ▹P (▹P Γᴾ Aᴾ) (IdXP Γᴾ Aᴾ aᴾ)

    opaque
      unfolding TyE
      qIdP : (Δᴾ : F₀ Δ ≡ GΔ) (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
             {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM)
             {σ : Subst Δ Γ} {σM : C [ GΔ , G ]} (σᴾ : SubE Δᴾ Γᴾ σ σM)
           → TmE (IdCtxP Δᴾ ([]TyP Aᴾ σᴾ) ([]TmP aᴾ σᴾ)) (qId {w = w} a σ) (I.qId aM σM)
      qIdP Δᴾ Γᴾ Aᴾ {a} {aM} aᴾ {σ} {σM} σᴾ =
              F.tmMorph≡Tm (SI.qId≡q a σ)
        M.∙Tm qP (▹P Δᴾ ([]TyP Aᴾ σᴾ)) (IdXP Δᴾ ([]TyP Aᴾ σᴾ) ([]TmP aᴾ σᴾ))
        M.∙Tm M.cong[]Tm (M.symTm (I.qId≡q aM σM)) refl

    -- the eliminator
    module _ (Γᴾ : F₀ Γ ≡ G) {A : Ty Γ} {AM : M.Ty G} (Aᴾ : TyE Γᴾ A AM)
             {a : Tm Γ A} {aM : M.Tm G AM} (aᴾ : TmE Γᴾ a aM) where

      private
        c : C [ F₀ Γ , G ]
        c = coe Γᴾ

        -- the images of `A` and `a` under `F`, and what the interpretation
        -- gives over `F₀ Γ`
        A₀ A₁ : M.Ty (F₀ Γ)
        A₀ = F.tyMorph A
        A₁ = AM M.[ c ]Ty

        a₀ : M.Tm (F₀ Γ) A₀
        a₀ = F.tmMorph a

        a₁ : M.Tm (F₀ Γ) A₁
        a₁ = aM M.[ c ]Tm

        Al : A₀ ≡ A₁
        Al = TyE→ Aᴾ

        al : PathP (λ i → M.Tm (F₀ Γ) (Al i)) a₀ a₁
        al = M.≡Tm→PathP (TmE→ aᴾ) Al

        -- the path between the two contexts for the motive over `F₀ Γ`
        XQ : PathP (λ i → M.Ty (F₀ Γ M.▹ Al i))
                   (I.IdTy (A₀ M.[ M.p ]Ty) (a₀ M.[ M.p ]Tm) M.q)
                   (I.IdTy (A₁ M.[ M.p ]Ty) (a₁ M.[ M.p ]Tm) M.q)
        XQ i = I.IdTy (Al i M.[ M.p ]Ty) (al i M.[ M.p ]Tm) M.q

        Q : I.IdCtx A₀ a₀ ≡ I.IdCtx A₁ a₁
        Q i = F₀ Γ M.▹ Al i M.▹ XQ i

        wk : C [ I.IdCtx A₁ a₁ , I.IdCtx AM aM ]
        wk = I._⁺Id {a = aM} c

        Y1 : F₀ (Γ ▹ A) ≡ F₀ Γ M.▹ A₀
        Y1 = F.preserves▹ Γ A

        Y3 : F₀ (Γ ▹ A) ≡ G M.▹ AM
        Y3 = ▹P Γᴾ Aᴾ

        Ξ3 : F₀ (IdCtx w A a) ≡ I.IdCtx AM aM
        Ξ3 = IdCtxP Γᴾ Aᴾ aᴾ

      private opaque
        unfolding TyE
        -- the type of paths from the image of `a`, over `preserves▹`
        X1ᴾ : TyE Y1 (IdFrom w a) (I.IdTy (A₀ M.[ M.p ]Ty) (a₀ M.[ M.p ]Tm) M.q)
        X1ᴾ = IdTyP Y1 α' x' (Tm→ Y1 (_ , F.preservesq))
          where
            presp' : M.p C.∘ coe Y1 ≡ F₁ p
            presp' = sym (Hom→ Y1 refl F.preservesp) ∙ cong (C._∘ F₁ p) coe-refl ∙ C.⋆IdR (F₁ p)

            α' : TyE Y1 (A [ p ]Ty) (A₀ M.[ M.p ]Ty)
            α' = F.preserves[]Ty p ∙ cong (A₀ M.[_]Ty) (sym presp') ∙ M.[][]Ty A₀ (coe Y1) M.p

            x' : TmE Y1 (a [ p ]Tm) (a₀ M.[ M.p ]Tm)
            x' =       F[]Tm a p
                 M.∙Tm M.cong[]Tm M.reflTm (sym presp')
                 M.∙Tm M.[][]Tm a₀ (coe Y1) M.p

      private
        Ξ1 : F₀ (IdCtx w A a) ≡ I.IdCtx A₀ a₀
        Ξ1 = ▹P Y1 X1ᴾ

      opaque
        unfolding ▹P TyE
        private
          -- the transport morphism for the context of the motive, in three steps
          split : coe Ξ3 ≡ (wk C.∘ coe Q) C.∘ coe Ξ1
          split = M.⟪⟫-ext e1 e2
            where
              c⁺w : C [ F₀ Γ M.▹ A₀ , G M.▹ AM ]
              c⁺w = c M.⁺ C.∘ coe (λ i → F₀ Γ M.▹ Al i)

              e1 : M.p C.∘ coe Ξ3 ≡ M.p C.∘ ((wk C.∘ coe Q) C.∘ coe Ξ1)
              e1 = sym (pP Y3 (IdXP Γᴾ Aᴾ aᴾ))
                 ∙ cong (C._∘ F₁ p) (▹P≡ Γᴾ Aᴾ)
                 ∙ sym (C.⋆Assoc (F₁ p) (coe Y1) c⁺w)
                 ∙ cong (c⁺w C.∘_) (pP Y1 X1ᴾ)
                 ∙ C.⋆Assoc (coe Ξ1) M.p c⁺w
                 ∙ cong (C._∘ coe Ξ1) (sym (C.⋆Assoc M.p (coe (λ i → F₀ Γ M.▹ Al i)) (c M.⁺)))
                 ∙ cong (λ z → (c M.⁺ C.∘ z) C.∘ coe Ξ1) (sym (coe▹ (λ i → F₀ Γ M.▹ Al i) XQ .fst))
                 ∙ cong (C._∘ coe Ξ1) (C.⋆Assoc (coe Q) M.p (c M.⁺))
                 ∙ cong (λ z → (z C.∘ coe Q) C.∘ coe Ξ1) (sym (M.p⟪⟫ (c M.⁺ C.∘ M.p) (I.qId aM c)))
                 ∙ cong (C._∘ coe Ξ1) (sym (C.⋆Assoc (coe Q) wk M.p))
                 ∙ sym (C.⋆Assoc (coe Ξ1) (wk C.∘ coe Q) M.p)

              e2 : M.q M.[ coe Ξ3 ]Tm M.≡Tm M.q M.[ (wk C.∘ coe Q) C.∘ coe Ξ1 ]Tm
              e2 =       M.symTm (qP Y3 (IdXP Γᴾ Aᴾ aᴾ))
                   M.∙Tm qP Y1 X1ᴾ
                   M.∙Tm M.cong[]Tm (M.symTm (coe▹ (λ i → F₀ Γ M.▹ Al i) XQ .snd)) refl
                   M.∙Tm M.cong[]Tm (M.cong[]Tm (M.symTm (      M.q⟪⟫ (c M.⁺ C.∘ M.p) (I.qId aM c)
                                                          M.∙Tm I.qId≡q aM c)) refl) refl
                   M.∙Tm M.cong[]Tm (M.symTm (M.[][]Tm M.q (coe Q) wk)) refl
                   M.∙Tm M.symTm (M.[][]Tm M.q (coe Ξ1) (wk C.∘ coe Q))

        Id-elimP : {P : Ty (IdCtx w A a)} {PM : M.Ty (I.IdCtx AM aM)}
                   (Pᴾ : TyE Ξ3 P PM)
                   {d : Tm Γ (P [ reflSub a ]Ty)} {dM : M.Tm G (PM M.[ IS.reflS aM ]Ty)}
                 → TmE Γᴾ d dM
                 → TmE Ξ3 (Id-elim a P d) (IS.Id-elimS aM PM dM)
        Id-elimP {P} {PM} Pᴾ {d} {dM} dᴾ =
                Tm→ Ξ1 (pP' , FId.preserves-Id-elim a P d e pP' {d' = d₀} pd)
          M.∙Tm M.cong[]Tm (Tm→ Q ((λ i → Pl i) , (λ i → I.Id-elim (al i) (Pl i) (dl i)))) refl
          M.∙Tm M.cong[]Tm (M.cong[]Tm (M.≡→≡Tm (sym (I.Id-elim[]Tm aM PM (IS.d← dM) c {d' = d₁} pd₁))) refl) refl
          M.∙Tm M.cong[]Tm (M.symTm (M.[][]Tm EM (coe Q) wk)) refl
          M.∙Tm M.symTm (M.[][]Tm EM (coe Ξ1) (wk C.∘ coe Q))
          M.∙Tm M.cong[]Tm M.reflTm (sym split)
          where
            EM : M.Tm (I.IdCtx AM aM) PM
            EM = I.Id-elim aM PM (IS.d← dM)

            e : PathP (λ i → M.Ty (Y1 i)) (F.tyMorph (IdFrom w a))
                      (I.IdTy (A₀ M.[ M.p ]Ty) (a₀ M.[ M.p ]Tm) M.q)
            e = Ty← Y1 X1ᴾ

            -- the motive over `F₀ Γ`, at both ends of `Q`
            P₁ : M.Ty (I.IdCtx A₁ a₁)
            P₁ = PM M.[ wk ]Ty

            P₀ : M.Ty (I.IdCtx A₀ a₀)
            P₀ = transport (λ i → M.Ty (Q (~ i))) P₁

            Pl : PathP (λ i → M.Ty (Q i)) P₀ P₁
            Pl = symP (transport-filler (λ i → M.Ty (Q (~ i))) P₁)

            -- the method, likewise
            d₁ : M.Tm (F₀ Γ) (P₁ M.[ I.reflSub a₁ ]Ty)
            d₁ = subst (M.Tm (F₀ Γ))
                       ( sym (M.[][]Ty PM c (I.reflSub aM))
                       ∙ cong (PM M.[_]Ty) (IS.reflSub-nat aM c)
                       ∙ M.[][]Ty PM (I.reflSub a₁) wk)
                       (IS.d← dM M.[ c ]Tm)

            pd₁ : IS.d← dM M.[ c ]Tm M.≡Tm d₁
            pd₁ = M.symTm (M.subst≡Tm _ _)

            Tl : I → M.Ty (F₀ Γ)
            Tl i = Pl i M.[ I.reflSub (al i) ]Ty

            d₀ : M.Tm (F₀ Γ) (P₀ M.[ I.reflSub a₀ ]Ty)
            d₀ = transport (λ i → M.Tm (F₀ Γ) (Tl (~ i))) d₁

            dl : PathP (λ i → M.Tm (F₀ Γ) (Tl i)) d₀ d₁
            dl = symP (transport-filler (λ i → M.Tm (F₀ Γ) (Tl (~ i))) d₁)

            pP' : PathP (λ i → M.Ty (Ξ1 i)) (F.tyMorph P) P₀
            pP' = Ty← Ξ1 ( Pᴾ
                         ∙ cong (PM M.[_]Ty) split
                         ∙ M.[][]Ty PM (coe Ξ1) (wk C.∘ coe Q)
                         ∙ cong (λ T → T M.[ coe Ξ1 ]Ty) (M.[][]Ty PM (coe Q) wk ∙ sym (Ty→ Q Pl)))

            pd : F.tmMorph d M.≡Tm d₀
            pd =       dᴾ
                 M.∙Tm M.cong[]Tm (M.symTm (IS.d←≡ dM)) refl
                 M.∙Tm pd₁
                 M.∙Tm M.symTm ((λ i → Tl i) , dl)

  -- | The induction

  -- The statements with the interpretation filled in form a motive for the
  -- induction principle of the syntax, and the cases above are its methods.
  private
    ⟦_⟧C' = ⟦_⟧C N
    ⟦_⟧S' = ⟦_⟧S N
    ⟦_⟧T' = ⟦_⟧T N
    ⟦_⟧t' = ⟦_⟧t N

  motive : Motive
  motive .Motive.ℓC       = ℓOb
  motive .Motive.ℓS       = ℓHom
  motive .Motive.ℓT       = ℓTy
  motive .Motive.ℓt       = ℓ-max ℓTy ℓTm
  motive .Motive.PC       Γ       = F₀ Γ ≡ ⟦ Γ ⟧C'
  motive .Motive.PS       Δᴾ Γᴾ σ = SubE Δᴾ Γᴾ σ ⟦ σ ⟧S'
  motive .Motive.PT       Γᴾ A    = TyE Γᴾ A ⟦ A ⟧T'
  motive .Motive.Pt       Γᴾ a    = TmE Γᴾ a ⟦ a ⟧t'
  motive .Motive.isPropPS = isPropSubE
  motive .Motive.isPropPT = isPropTyE
  motive .Motive.isPropPt = isPropTmE

  methods : Methods motive
  methods .Methods.εᴹ                          = F.preserves⟨⟩
  methods .Methods.▹ᴹ Γᴾ Aᴾ                    = ▹P Γᴾ Aᴾ
  methods .Methods.idᴹ Γᴾ                      = idᴾ Γᴾ
  methods .Methods.∘ᴹ Θᴾ Δᴾ Γᴾ σᴾ σ'ᴾ          = ∘P σᴾ σ'ᴾ
  methods .Methods.!ᴹ Γᴾ                       = !P Γᴾ
  methods .Methods.pᴹ Γᴾ Aᴾ                    = pP Γᴾ Aᴾ
  methods .Methods.[]Tyᴹ Δᴾ Γᴾ Aᴾ σᴾ           = []TyP Aᴾ σᴾ
  methods .Methods.⁺ᴹ Δᴾ Γᴾ Aᴾ σᴾ              = ⁺P Δᴾ Γᴾ Aᴾ σᴾ
  methods .Methods.[]Tmᴹ Δᴾ Γᴾ aᴾ σᴾ           = []TmP aᴾ σᴾ
  methods .Methods.qᴹ Γᴾ Aᴾ                    = qP Γᴾ Aᴾ
  methods .Methods.⟨⟩ᴹ Γᴾ Aᴾ aᴾ                = ⟨⟩P Γᴾ Aᴾ aᴾ
  methods .Methods.Unitᴹ Γᴾ                    = UnitTyP Γᴾ
  methods .Methods.unitᴹ Γᴾ                    = unitP Γᴾ
  methods .Methods.⊥ᴹ Γᴾ                       = C⊥.Tᴾ Γᴾ
  methods .Methods.q⊥ᴹ Δᴾ σ                    = C⊥.qTᴾ Δᴾ (F.tmMorph≡Tm (S⊥.q⊥≡q σ))
  methods .Methods.⊥-elimᴹ Γᴾ Aᴾ               = ⊥-elimP Γᴾ Aᴾ
  methods .Methods.Boolᴹ Γᴾ                    = CB.Tᴾ Γᴾ
  methods .Methods.trueᴹ Γᴾ                    = BtrueP Γᴾ
  methods .Methods.falseᴹ Γᴾ                   = BfalseP Γᴾ
  methods .Methods.qBoolᴹ Δᴾ σ                 = CB.qTᴾ Δᴾ (F.tmMorph≡Tm (SB.qBool≡q σ))
  methods .Methods.Bool-elimᴹ Γᴾ Aᴾ tᴾ fᴾ      = Bool-elimP Γᴾ Aᴾ tᴾ fᴾ
  methods .Methods.Natᴹ Γᴾ                     = CN.Tᴾ Γᴾ
  methods .Methods.zeroᴹ Γᴾ                    = NzeroP Γᴾ
  methods .Methods.qNatᴹ Δᴾ σ                  = CN.qTᴾ Δᴾ (F.tmMorph≡Tm (SN.qNat≡q σ))
  methods .Methods.sucᴹ Γᴾ                     = NsucP Γᴾ
  methods .Methods.Nat-elimᴹ Γᴾ Aᴾ zᴾ sᴾ       = Nat-elimP Γᴾ Aᴾ zᴾ sᴾ
  methods .Methods.Πᴹ Γᴾ Aᴾ Bᴾ                 = ΠTyP Γᴾ Aᴾ Bᴾ
  methods .Methods.lamᴹ Γᴾ Aᴾ fᴾ               = lamP Γᴾ Aᴾ fᴾ
  methods .Methods.appᴹ Γᴾ Aᴾ Bᴾ tᴾ            = appP Γᴾ Aᴾ Bᴾ tᴾ
  methods .Methods.Σᴹ Γᴾ Aᴾ Bᴾ                 = ΣTyP Γᴾ Aᴾ Bᴾ
  methods .Methods.pairᴹ Γᴾ Aᴾ Bᴾ aᴾ bᴾ        = pairP Γᴾ Aᴾ Bᴾ aᴾ bᴾ
  methods .Methods.π₁ᴹ Γᴾ Aᴾ Bᴾ tᴾ             = π₁P Γᴾ Aᴾ Bᴾ tᴾ
  methods .Methods.π₂ᴹ Γᴾ Aᴾ Bᴾ tᴾ             = π₂P Γᴾ Aᴾ Bᴾ tᴾ
  methods .Methods.Eqᴹ Γᴾ w Aᴾ aᴾ bᴾ           = EqTyP w Γᴾ Aᴾ aᴾ bᴾ
  methods .Methods.reflEqᴹ Γᴾ {w} Aᴾ aᴾ        = reflEqP w Γᴾ Aᴾ aᴾ
  methods .Methods.Idᴹ Γᴾ w Aᴾ aᴾ bᴾ           = IdTyP w Γᴾ Aᴾ aᴾ bᴾ
  methods .Methods.reflIdᴹ Γᴾ {w} Aᴾ aᴾ        = reflIdP w Γᴾ Aᴾ aᴾ
  methods .Methods.reflId'ᴹ Γᴾ {w} Aᴾ aᴾ       = reflId'P w Γᴾ Aᴾ aᴾ
  methods .Methods.qIdᴹ Δᴾ Γᴾ {w} Aᴾ aᴾ σᴾ     = qIdP w Δᴾ Γᴾ Aᴾ aᴾ σᴾ
  methods .Methods.Id-elimᴹ Γᴾ {w} Aᴾ aᴾ Pᴾ dᴾ = Id-elimP w Γᴾ Aᴾ aᴾ Pᴾ dᴾ

  open Elim motive methods renaming (elimC to obP; elimS to subE; elimT to tyE; elimt to tmE)

  -- | The path from `F` to the interpretation

  private
    tyPath : (A : Ty Γ) → PathP (λ i → M.Ty (obP Γ i)) (F.tyMorph A) ⟦ A ⟧T'
    tyPath {Γ = Γ} A = Ty← (obP Γ) (TyE→ (tyE A))

    subPath : (σ : Subst Δ Γ) → PathP (λ i → C [ obP Δ i , obP Γ i ]) (F₁ σ) ⟦ σ ⟧S'
    subPath {Δ = Δ} {Γ = Γ} σ = Hom← (obP Δ) (obP Γ) (SubE→ (subE σ))

    tmPath : {A : Ty Γ} (a : Tm Γ A)
           → PathP (λ i → M.Tm (obP Γ i) (tyPath A i)) (F.tmMorph a) ⟦ a ⟧t'
    tmPath {Γ = Γ} {A = A} a =
      subst (λ S → PathP (λ i → M.Tm (obP Γ i) (S i)) (F.tmMorph a) ⟦ a ⟧t')
            (isOfHLevelPathP' 1 (M.isSetTy _) _ _ _ _)
            (Tm← (obP Γ) (TmE→ (tmE a)) .snd)

  -- A path of morphisms of CwFs is determined by its action on contexts,
  -- substitutions, types and terms, and by the two paths for the empty
  -- context and for context extension.  (Opaque, so that its end points are
  -- read off its type and not computed.)
  opaque
    unique : F ≡ ⟦⟧-morphism N
    unique =
      CwFMorphism≡ F (⟦⟧-morphism N)
        (Functor≡ obP subPath) tyPath tmPath
        (λ i j → F.preserves⟨⟩ (i ∨ j))
        (λ Γ A → ▹P-sq (obP Γ) (tyE A))
