-- The interpretation of the syntax in an arbitrary model
--
-- For a model N, the four functions ⟦_⟧C, ⟦_⟧S, ⟦_⟧T, ⟦_⟧t are
-- defined by pattern matching. Every operation of a model is a constructor of
-- the syntax, so a point constructor is sent to the operation of N, a path
-- constructor to the corresponding law of N and a set-truncation constructor
-- to the fact that N has sets of substitutions, types and terms.
--
-- The interpretation is a morphism of models (⟦⟧-model). It preserves
-- everything by refl, except that the laws for the eliminators are stated
-- over paths of contexts that are here only equal to refl.
--
open import ACwF.Models using (Theory; HasId; HasEq)

module Syntax.Recursor (t : Theory) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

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
open import ACwF.StrictMorphism.Base
open import ACwF.StrictMorphism.Models
open import ACwF.StrictMorphism.Empty
open import ACwF.StrictMorphism.Bool
open import ACwF.StrictMorphism.Nat
open import ACwF.StrictMorphism.Eq
open import ACwF.StrictMorphism.Id
open import ACwF.StrictMorphism.Unit
open import ACwF.StrictMorphism.Pi
open import ACwF.StrictMorphism.Sigma
open import ACwF.Instances.Syn t

open import Syntax.Base t

-- The interpretation of the syntax in a model N
module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (N : Model C t ℓTy ℓTm) where

  open Model N
    renaming ( cwf to M ; Units to MU ; Πs to MΠ ; ⊥s to M⊥ ; Bools to MB ; Nats to MN
             ; Σs to MΣ ; Eqs to ME ; Ids to MI )

  private
    module C = Category C
    module M = Algebraic.CwF M
    module MU = Unit-Structure MU
    module MΠ = Π-Structure MΠ
    module M⊥ = ⊥-Structure M⊥
    module MB = Bool-Structure MB
    module MN = Nat-Structure MN
    module MΣ = Σ-Structure MΣ
    module ME (w : HasEq t) = Eq-Structure (ME w)
    module MI (w : HasId t) = Id-Structure (MI w)

  private
    -- uniqueness of equality proofs in the form of the syntax
    Eqη' : (w : HasEq t) {G : C.ob} {A : M.Ty G} {a b : M.Tm G A} (x : M.Tm G (ME.EqTy w A a b))
         → PathP (λ i → M.Tm G (ME.EqTy w A a (ME.eqElim w x i))) (ME.eqIntro w refl) x
    Eqη' w x = (λ i → ME.eqIntro w (λ j → ME.eqElim w x (i ∧ j))) ▷ ME.Eqη w x

  -- The laws of the model that carry a path between types, in the form in
  -- which the helpers below use them, with every argument explicit. In the
  -- definitions of the helpers, an inferred argument is a term that mentions
  -- the four functions and Agda checks each of those against everything
  -- defined so far in the mutual block; hence are also the implicit arguments
  -- given by hand there.
  private
    q[⁺]M : (G D : C.ob) (AM : M.Ty G) (σM : C [ D , G ])
            (eM : AM M.[ M.p ]Ty M.[ σM M.⁺ ]Ty ≡ AM M.[ σM ]Ty M.[ M.p ]Ty)
          → PathP (λ i → M.Tm (D M.▹ AM M.[ σM ]Ty) (eM i)) (M.q M.[ σM M.⁺ ]Tm) M.q
    q[⁺]M G D AM σM eM = M.≡Tm→PathP (M.q[⁺]Tm σM) eM

    lam[]M : (G D : C.ob) (AM : M.Ty G) (BM : M.Ty (G M.▹ AM)) (fM : M.Tm (G M.▹ AM) BM)
             (σM : C [ D , G ])
             (eM : MΠ.ΠTy AM BM M.[ σM ]Ty ≡ MΠ.ΠTy (AM M.[ σM ]Ty) (BM M.[ σM M.⁺ ]Ty))
           → PathP (λ i → M.Tm D (eM i)) (MΠ.lam fM M.[ σM ]Tm) (MΠ.lam (fM M.[ σM M.⁺ ]Tm))
    lam[]M G D AM BM fM σM eM = M.≡Tm→PathP (MΠ.lam[]Tm fM σM) eM

    pair[]M : (G D : C.ob) (AM : M.Ty G) (BM : M.Ty (G M.▹ AM)) (aM : M.Tm G AM)
              (bM : M.Tm G (BM M.[ M.⟨ aM ⟩ ]Ty)) (σM : C [ D , G ])
              (b'M : M.Tm D (BM M.[ σM M.⁺ ]Ty M.[ M.⟨ aM M.[ σM ]Tm ⟩ ]Ty))
              (ebM : BM M.[ M.⟨ aM ⟩ ]Ty M.[ σM ]Ty ≡ BM M.[ σM M.⁺ ]Ty M.[ M.⟨ aM M.[ σM ]Tm ⟩ ]Ty)
              (pbM : PathP (λ i → M.Tm D (ebM i)) (bM M.[ σM ]Tm) b'M)
              (eM : MΣ.ΣTy AM BM M.[ σM ]Ty ≡ MΣ.ΣTy (AM M.[ σM ]Ty) (BM M.[ σM M.⁺ ]Ty))
            → PathP (λ i → M.Tm D (eM i)) (MΣ.pair aM bM M.[ σM ]Tm) (MΣ.pair (aM M.[ σM ]Tm) b'M)
    pair[]M G D AM BM aM bM σM b'M ebM pbM eM =
      M.≡Tm→PathP (MΣ.pair[]Tm aM bM σM (ebM , pbM)) eM

    Nsuc[]M : (G D : C.ob) (σM : C [ D , G ])
              (eM : MN.NatTy M.[ M.p ]Ty M.[ σM MN.⁺Nat ]Ty ≡ MN.NatTy M.[ M.p ]Ty)
            → PathP (λ i → M.Tm (D M.▹ MN.NatTy) (eM i)) (MN.Nsuc M.[ σM MN.⁺Nat ]Tm) MN.Nsuc
    Nsuc[]M G D σM eM = M.≡Tm→PathP (MN.Nsuc[]Tm σM) eM

    Nat-elimβ-sM : (G : C.ob) (AM : M.Ty (G M.▹ MN.NatTy))
                   (AzM : M.Tm G (AM M.[ M.⟨ MN.Nzero ⟩ ]Ty))
                   (AsM : M.Tm (G M.▹ MN.NatTy M.▹ AM) (AM M.[ MN.sucσ ]Ty))
                   (nM : M.Tm G MN.NatTy)
                   (eM : AM M.[ MN.sucσ ]Ty
                            M.[ M.⟪_,_⟫ M.⟨ nM ⟩ (MN.Nat-elim AM AzM AsM M.[ M.⟨ nM ⟩ ]Tm) ]Ty
                       ≡ AM M.[ MN.suc⁺ C.∘ M.⟨ nM ⟩ ]Ty)
                 → PathP (λ i → M.Tm G (eM i))
                         (AsM M.[ M.⟪_,_⟫ M.⟨ nM ⟩ (MN.Nat-elim AM AzM AsM M.[ M.⟨ nM ⟩ ]Tm) ]Tm)
                         (MN.Nat-elim AM AzM AsM M.[ MN.suc⁺ C.∘ M.⟨ nM ⟩ ]Tm)
    Nat-elimβ-sM G AM AzM AsM nM eM = M.≡Tm→PathP (MN.Nat-elimβ-s AM AzM AsM nM) eM

    qId≡qM : (w : HasId t) (G D : C.ob) (AM : M.Ty G) (aM : M.Tm G AM) (σM : C [ D , G ])
             (eM : MI.IdTy w (AM M.[ M.p ]Ty) (aM M.[ M.p ]Tm) M.q M.[ σM M.⁺ C.∘ M.p ]Ty
                 ≡ MI.IdTy w (AM M.[ σM ]Ty M.[ M.p ]Ty)
                             (aM M.[ σM ]Tm M.[ M.p ]Tm) M.q M.[ M.p ]Ty)
           → PathP (λ i → M.Tm (MI.IdCtx w (AM M.[ σM ]Ty) (aM M.[ σM ]Tm)) (eM i))
                   (MI.qId w aM σM) M.q
    qId≡qM w G D AM aM σM eM = M.≡Tm→PathP (MI.qId≡q w aM σM) eM

  private
    variable
      Γ Δ Θ : Con

  ⟦_⟧C : Con → C.ob
  ⟦_⟧S : Subst Δ Γ → C [ ⟦ Δ ⟧C , ⟦ Γ ⟧C ]
  ⟦_⟧T : Ty Γ → M.Ty ⟦ Γ ⟧C
  ⟦_⟧t : {A : Ty Γ} → Tm Γ A → M.Tm ⟦ Γ ⟧C ⟦ A ⟧T

  -- Agda checks the clauses of the four functions one function at a time,
  -- but the clause for a constructor only typechecks once the interpretation
  -- of everything in its type computes and these dependencies go both ways.
  -- So the clauses that need a later function are given by the helpers
  -- declared here, which are defined after all four.
  private
    ⟦⁺⟧ : (A : Ty Γ) (σ : Subst Δ Γ) → C [ ⟦ Δ ▹ A [ σ ]Ty ⟧C , ⟦ Γ ▹ A ⟧C ]

    ⟦⟪⟫⟧ : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty)) → C [ ⟦ Δ ⟧C , ⟦ Γ ▹ A ⟧C ]
    ⟦⟪⟫≡⁺∘⟨⟩⟧ : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty))
              → ⟦ ⟪ σ , a ⟫ ⟧S ≡ ⟦ σ ⁺ ∘ ⟨ a ⟩ ⟧S
    ⟦⟨⟩∘⟧ : {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
          → ⟦ ⟨ a ⟩ ∘ σ ⟧S ≡ ⟦ σ ⁺ ∘ ⟨ a [ σ ]Tm ⟩ ⟧S
    ⟦p⁺∘⟨q⟩≡id⟧ : {A : Ty Γ} → ⟦ p ⁺ ∘ ⟨ q ⟩ ⟧S ≡ ⟦ id {Γ ▹ A} ⟧S
    ⟦∘⁺⟧ : {A : Ty Γ} (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
         → PathP (λ i → C [ ⟦ Θ ▹ [][]Ty A σ' σ i ⟧C , ⟦ Γ ▹ A ⟧C ])
                 ⟦ (σ ∘ σ') ⁺ ⟧S ⟦ σ ⁺ ∘ σ' ⁺ ⟧S
    ⟦id⁺⟧ : {A : Ty Γ}
          → PathP (λ i → C [ ⟦ Γ ▹ [id]Ty A i ⟧C , ⟦ Γ ▹ A ⟧C ]) ⟦ id ⁺ ⟧S ⟦ id ⟧S
    ⟦p∘⁺⟧ : {A : Ty Γ} (σ : Subst Δ Γ)
          → ⟦ p {A = A} ∘ σ ⁺ ⟧S ≡ ⟦ σ ∘ p ⟧S
    ⟦q[⁺]Tm⟧ : {A : Ty Γ} (σ : Subst Δ Γ)
               (e : A [ p ]Ty [ σ ⁺ ]Ty ≡ A [ σ ]Ty [ p ]Ty)
             → PathP (λ i → M.Tm ⟦ Δ ▹ A [ σ ]Ty ⟧C ⟦ e i ⟧T) ⟦ q [ σ ⁺ ]Tm ⟧t ⟦ q ⟧t
    ⟦Π[]Ty⟧ : (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
            → ⟦ ΠTy A B [ σ ]Ty ⟧T ≡ ⟦ ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty) ⟧T
    ⟦Id[]Ty⟧ : (w : HasId t) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
             → ⟦ IdTy w A a b [ σ ]Ty ⟧T ≡ ⟦ IdTy w (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm) ⟧T
    ⟦qId⟧ : (w : HasId t) {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
          → M.Tm ⟦ IdCtx w (A [ σ ]Ty) (a [ σ ]Tm) ⟧C ⟦ IdFrom w a [ σ ⁺ ∘ p ]Ty ⟧T
    ⟦qId≡q⟧ : (w : HasId t) {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
              (e : IdFrom w a [ σ ⁺ ∘ p ]Ty ≡ IdFrom w (a [ σ ]Tm) [ p ]Ty)
            → PathP (λ i → M.Tm ⟦ IdCtx w (A [ σ ]Ty) (a [ σ ]Tm) ⟧C ⟦ e i ⟧T) ⟦ qId a σ ⟧t ⟦ q ⟧t
    ⟦Id-elim⟧ : (w : HasId t) {A : Ty Γ} (a : Tm Γ A)
                    (P : Ty (IdCtx w A a))
                    (d : Tm Γ (P [ reflSub a ]Ty))
              → M.Tm ⟦ IdCtx w A a ⟧C ⟦ P ⟧T
    ⟦Id-elimβ⟧ : (w : HasId t) {A : Ty Γ} (a : Tm Γ A)
                    (P : Ty (IdCtx w A a))
                    (d : Tm Γ (P [ reflSub a ]Ty))
               → ⟦ Id-elim a P d [ reflSub a ]Tm ⟧t ≡ ⟦ d ⟧t
    ⟦Id-elim[]Tm⟧ : (w : HasId t) {A : Ty Γ} (a : Tm Γ A)
                    (P : Ty (IdCtx w A a))
                    (d : Tm Γ (P [ reflSub a ]Ty))
                    (σ : Subst Δ Γ)
                    {d' : Tm Δ (P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm) ]Ty)}
                    (ed : P [ reflSub a ]Ty [ σ ]Ty ≡ P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm) ]Ty)
                    (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
                  → ⟦ Id-elim a P d [ σ ⁺Id ]Tm ⟧t ≡ ⟦ Id-elim (a [ σ ]Tm) (P [ σ ⁺Id ]Ty) d' ⟧t
    ⟦Eq[]Ty⟧ : (w : HasEq t) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
             → ⟦ EqTy w A a b [ σ ]Ty ⟧T ≡ ⟦ EqTy w (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm) ⟧T
    ⟦Σ[]Ty⟧ : (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
            → ⟦ ΣTy A B [ σ ]Ty ⟧T ≡ ⟦ ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty) ⟧T
    ⟦pair[]Tm⟧ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A) (b : Tm Γ (B [ ⟨ a ⟩ ]Ty))
                 (σ : Subst Δ Γ)
                 {b' : Tm Δ (B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)}
                 (eb : B [ ⟨ a ⟩ ]Ty [ σ ]Ty ≡ B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)
                 (pb : PathP (λ i → Tm Δ (eb i)) (b [ σ ]Tm) b')
                 (e : ΣTy A B [ σ ]Ty ≡ ΣTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
               → PathP (λ i → M.Tm ⟦ Δ ⟧C ⟦ e i ⟧T) ⟦ pair a b [ σ ]Tm ⟧t ⟦ pair (a [ σ ]Tm) b' ⟧t
    ⟦lam[]Tm⟧ : {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (σ : Subst Δ Γ)
                (e : ΠTy A B [ σ ]Ty ≡ ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
              → PathP (λ i → M.Tm ⟦ Δ ⟧C ⟦ e i ⟧T) ⟦ lam f [ σ ]Tm ⟧t ⟦ lam (f [ σ ⁺ ]Tm) ⟧t
    ⟦Bool-elim[]Tm⟧ : (A : Ty (Γ ▹ BoolTy))
                      (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty)) (σ : Subst Δ Γ)
                      {t' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)}
                      {f' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)}
                      (et : A [ ⟨ Btrue ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)
                      (pt : PathP (λ i → Tm Δ (et i)) (t [ σ ]Tm) t')
                      (ef : A [ ⟨ Bfalse ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)
                      (pf : PathP (λ i → Tm Δ (ef i)) (f [ σ ]Tm) f')
                    → ⟦ Bool-elim A t f [ σ ⁺Bool ]Tm ⟧t ≡ ⟦ Bool-elim (A [ σ ⁺Bool ]Ty) t' f' ⟧t
    ⟦Nsuc[]Tm⟧ : (σ : Subst Δ Γ) (e : NatTy [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy [ p ]Ty)
               → PathP (λ i → M.Tm ⟦ Δ ▹ NatTy ⟧C ⟦ e i ⟧T) ⟦ Nsuc [ σ ⁺Nat ]Tm ⟧t ⟦ Nsuc ⟧t
    ⟦Nat-elim⟧ : (A : Ty (Γ ▹ NatTy))
                 (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                 (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
               → M.Tm ⟦ Γ ▹ NatTy ⟧C ⟦ A ⟧T
    ⟦Nat-elimβ-z⟧ : (A : Ty (Γ ▹ NatTy))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                  → ⟦ Nat-elim A Az As [ ⟨ Nzero ⟩ ]Tm ⟧t ≡ ⟦ Az ⟧t
    ⟦Nat-elimβ-s⟧ : (A : Ty (Γ ▹ NatTy))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                    (n : Tm Γ NatTy)
                    (e : A [ sucσ ]Ty [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Ty
                       ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty)
                  → PathP (λ i → M.Tm ⟦ Γ ⟧C ⟦ e i ⟧T)
                          ⟦ As [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Tm ⟧t
                          ⟦ Nat-elim A Az As [ suc⁺ ∘ ⟨ n ⟩ ]Tm ⟧t
    ⟦Nat-elim[]Tm⟧ : (A : Ty (Γ ▹ NatTy))
                     (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                     (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                     (σ : Subst Δ Γ)
                     {Az' : Tm Δ (A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)}
                     (ez : A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)
                     (pz : PathP (λ i → Tm Δ (ez i)) (Az [ σ ]Tm) Az')
                     {As' : Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (A [ σ ⁺Nat ]Ty [ sucσ ]Ty)}
                     (es : A [ sucσ ]Ty [ (σ ⁺Nat) ⁺ ]Ty ≡ A [ σ ⁺Nat ]Ty [ sucσ ]Ty)
                     (ps : PathP (λ i → Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (es i))
                                 (As [ (σ ⁺Nat) ⁺ ]Tm) As')
                   → ⟦ Nat-elim A Az As [ σ ⁺Nat ]Tm ⟧t ≡ ⟦ Nat-elim (A [ σ ⁺Nat ]Ty) Az' As' ⟧t
    ⟦⊥-elim[]Tm⟧ : (A : Ty (Γ ▹ ⊥Ty)) (σ : Subst Δ Γ)
                 → ⟦ ⊥-elim A [ σ ⁺⊥ ]Tm ⟧t ≡ ⟦ ⊥-elim (A [ σ ⁺⊥ ]Ty) ⟧t

  -- | Contexts

  ⟦ ε ⟧C     = M.⟨⟩ .fst
  ⟦ Γ ▹ A ⟧C = ⟦ Γ ⟧C M.▹ ⟦ A ⟧T

  -- | Substitutions

  ⟦ id ⟧S                      = C.id
  ⟦ σ ∘ σ' ⟧S                  = ⟦ σ ⟧S C.∘ ⟦ σ' ⟧S
  ⟦ idl σ i ⟧S                 = C.⋆IdR ⟦ σ ⟧S i
  ⟦ idr σ i ⟧S                 = C.⋆IdL ⟦ σ ⟧S i
  ⟦ assoc σ σ' σ'' i ⟧S        = C.⋆Assoc ⟦ σ'' ⟧S ⟦ σ' ⟧S ⟦ σ ⟧S (~ i)
  ⟦ isSetSubst σ τ e e' i j ⟧S =
    C.isSetHom ⟦ σ ⟧S ⟦ τ ⟧S (λ j → ⟦ e j ⟧S) (λ j → ⟦ e' j ⟧S) i j
  ⟦ ! ⟧S                       = M.⟨⟩ .snd _ .fst
  ⟦ !η σ i ⟧S                  = M.⟨⟩ .snd _ .snd ⟦ σ ⟧S (~ i)
  ⟦ p ⟧S                       = M.p
  ⟦ _⁺ {A = A} σ ⟧S            = ⟦⁺⟧ A σ
  ⟦ ⟨ a ⟩ ⟧S                   = M.⟨ ⟦ a ⟧t ⟩
  ⟦ ⟪ σ , a ⟫ ⟧S               = ⟦⟪⟫⟧ σ a
  ⟦ ⟪⟫≡⁺∘⟨⟩ σ a i ⟧S           = ⟦⟪⟫≡⁺∘⟨⟩⟧ σ a i
  ⟦ ⟨⟩∘ a σ i ⟧S               = ⟦⟨⟩∘⟧ a σ i
  ⟦ p⁺∘⟨q⟩≡id i ⟧S             = ⟦p⁺∘⟨q⟩≡id⟧ i
  ⟦ ∘⁺ σ' σ i ⟧S               = ⟦∘⁺⟧ σ' σ i
  ⟦ id⁺ i ⟧S                   = ⟦id⁺⟧ i
  ⟦ p∘⁺ σ i ⟧S                 = ⟦p∘⁺⟧ σ i
  ⟦ p∘⟨⟩≡id a i ⟧S             = M.p∘⟨⟩≡id ⟦ a ⟧t i

  -- | Types

  ⟦ A [ σ ]Ty ⟧T             = ⟦ A ⟧T M.[ ⟦ σ ⟧S ]Ty
  ⟦ [id]Ty A i ⟧T            = M.[id]Ty ⟦ A ⟧T i
  ⟦ [][]Ty A σ' σ i ⟧T       = M.[][]Ty ⟦ A ⟧T ⟦ σ' ⟧S ⟦ σ ⟧S i
  ⟦ isSetTy A B e e' i j ⟧T  =
    M.isSetTy _ ⟦ A ⟧T ⟦ B ⟧T (λ j → ⟦ e j ⟧T) (λ j → ⟦ e' j ⟧T) i j
  ⟦ UnitTy ⟧T                = MU.UnitTy
  ⟦ Unit[]Ty σ i ⟧T          = MU.Unit[]Ty ⟦ σ ⟧S i
  ⟦ ⊥Ty ⟧T                   = M⊥.⊥Ty
  ⟦ ⊥[]Ty σ i ⟧T             = M⊥.⊥[]Ty ⟦ σ ⟧S i
  ⟦ BoolTy ⟧T                = MB.BoolTy
  ⟦ Bool[]Ty σ i ⟧T          = MB.Bool[]Ty ⟦ σ ⟧S i
  ⟦ NatTy ⟧T                 = MN.NatTy
  ⟦ Nat[]Ty σ i ⟧T           = MN.Nat[]Ty ⟦ σ ⟧S i
  ⟦ ΣTy A B ⟧T               = MΣ.ΣTy ⟦ A ⟧T ⟦ B ⟧T
  ⟦ Σ[]Ty A B σ i ⟧T         = ⟦Σ[]Ty⟧ A B σ i
  ⟦ IdTy w A a b ⟧T          = MI.IdTy w ⟦ A ⟧T ⟦ a ⟧t ⟦ b ⟧t
  ⟦ Id[]Ty w A a b σ i ⟧T    = ⟦Id[]Ty⟧ w A a b σ i
  ⟦ EqTy w A a b ⟧T          = ME.EqTy w ⟦ A ⟧T ⟦ a ⟧t ⟦ b ⟧t
  ⟦ Eq[]Ty w A a b σ i ⟧T    = ⟦Eq[]Ty⟧ w A a b σ i
  ⟦ ΠTy A B ⟧T               = MΠ.ΠTy ⟦ A ⟧T ⟦ B ⟧T
  ⟦ Π[]Ty A B σ i ⟧T         = ⟦Π[]Ty⟧ A B σ i

  -- | Terms

  ⟦ a [ σ ]Tm ⟧t             = ⟦ a ⟧t M.[ ⟦ σ ⟧S ]Tm
  ⟦ [id]Tm a i ⟧t            = M.≡Tm→PathP (M.[id]Tm ⟦ a ⟧t) (M.[id]Ty _) i
  ⟦ [][]Tm a σ' σ i ⟧t       = M.≡Tm→PathP (M.[][]Tm ⟦ a ⟧t ⟦ σ' ⟧S ⟦ σ ⟧S) (M.[][]Ty _ _ _) i
  ⟦ isSetTm a b e e' i j ⟧t  =
    M.isSetTm _ _ ⟦ a ⟧t ⟦ b ⟧t (λ j → ⟦ e j ⟧t) (λ j → ⟦ e' j ⟧t) i j
  ⟦ q ⟧t                     = M.q
  ⟦ q[⁺]Tm σ e i ⟧t          = ⟦q[⁺]Tm⟧ σ e i
  ⟦ q[⟨⟩]Tm a e i ⟧t         = M.≡Tm→PathP (M.q[⟨⟩]Tm ⟦ a ⟧t) (λ i → ⟦ e i ⟧T) i
  ⟦ unit ⟧t                  = MU.unit
  ⟦ Unitη t i ⟧t             = MU.Unitη ⟦ t ⟧t i
  ⟦ unit[]Tm σ e i ⟧t        = M.≡Tm→PathP (MU.unit[]Tm ⟦ σ ⟧S) (λ i → ⟦ e i ⟧T) i
  ⟦ q⊥ σ ⟧t                  = M⊥.q⊥ ⟦ σ ⟧S
  ⟦ q⊥≡q σ e i ⟧t            = M.≡Tm→PathP (M⊥.q⊥≡q ⟦ σ ⟧S) (λ i → ⟦ e i ⟧T) i
  ⟦ ⊥-elim A ⟧t              = M⊥.⊥-elim ⟦ A ⟧T
  ⟦ ⊥-elim[]Tm A σ i ⟧t      = ⟦⊥-elim[]Tm⟧ A σ i
  ⟦ Btrue ⟧t                 = MB.Btrue
  ⟦ Bfalse ⟧t                = MB.Bfalse
  ⟦ Btrue[]Tm σ e i ⟧t       = M.≡Tm→PathP (MB.Btrue[]Tm ⟦ σ ⟧S) (λ i → ⟦ e i ⟧T) i
  ⟦ Bfalse[]Tm σ e i ⟧t      = M.≡Tm→PathP (MB.Bfalse[]Tm ⟦ σ ⟧S) (λ i → ⟦ e i ⟧T) i
  ⟦ qBool σ ⟧t               = MB.qBool ⟦ σ ⟧S
  ⟦ qBool≡q σ e i ⟧t         = M.≡Tm→PathP (MB.qBool≡q ⟦ σ ⟧S) (λ i → ⟦ e i ⟧T) i
  ⟦ Bool-elim A t f ⟧t       = MB.Bool-elim ⟦ A ⟧T (⟦ t ⟧t , ⟦ f ⟧t)
  ⟦ Bool-elimβ-t A t f i ⟧t  = MB.Bool-elimβ ⟦ A ⟧T (⟦ t ⟧t , ⟦ f ⟧t) i .fst
  ⟦ Bool-elimβ-f A t f i ⟧t  = MB.Bool-elimβ ⟦ A ⟧T (⟦ t ⟧t , ⟦ f ⟧t) i .snd
  ⟦ Bool-elim[]Tm A t f σ et pt ef pf i ⟧t = ⟦Bool-elim[]Tm⟧ A t f σ et pt ef pf i
  ⟦ Nzero ⟧t                 = MN.Nzero
  ⟦ Nzero[]Tm σ e i ⟧t       = M.≡Tm→PathP (MN.Nzero[]Tm ⟦ σ ⟧S) (λ i → ⟦ e i ⟧T) i
  ⟦ qNat σ ⟧t                = MN.qNat ⟦ σ ⟧S
  ⟦ qNat≡q σ e i ⟧t          = M.≡Tm→PathP (MN.qNat≡q ⟦ σ ⟧S) (λ i → ⟦ e i ⟧T) i
  ⟦ Nsuc ⟧t                  = MN.Nsuc
  ⟦ Nsuc[]Tm σ e i ⟧t        = ⟦Nsuc[]Tm⟧ σ e i
  ⟦ Nat-elim A Az As ⟧t      = ⟦Nat-elim⟧ A Az As
  ⟦ Nat-elimβ-z A Az As i ⟧t = ⟦Nat-elimβ-z⟧ A Az As i
  ⟦ Nat-elimβ-s A Az As n e i ⟧t = ⟦Nat-elimβ-s⟧ A Az As n e i
  ⟦ Nat-elim[]Tm A Az As σ ez pz es ps i ⟧t = ⟦Nat-elim[]Tm⟧ A Az As σ ez pz es ps i
  ⟦ lam f ⟧t                 = MΠ.lam ⟦ f ⟧t
  ⟦ app F ⟧t                 = MΠ.app ⟦ F ⟧t
  ⟦ Πβ f i ⟧t                = MΠ.Πβ ⟦ f ⟧t i
  ⟦ Πη F i ⟧t                = MΠ.Πη ⟦ F ⟧t i
  ⟦ lam[]Tm f σ e i ⟧t       = ⟦lam[]Tm⟧ f σ e i
  ⟦ pair a b ⟧t              = MΣ.pair ⟦ a ⟧t ⟦ b ⟧t
  ⟦ π₁ t ⟧t                  = MΣ.π₁ ⟦ t ⟧t
  ⟦ π₂ t ⟧t                  = MΣ.π₂ ⟦ t ⟧t
  ⟦ Σβ₁ a b i ⟧t             = MΣ.Σβ ⟦ a ⟧t ⟦ b ⟧t i .fst
  ⟦ Σβ₂ a b i ⟧t             = MΣ.Σβ ⟦ a ⟧t ⟦ b ⟧t i .snd
  ⟦ Ση t i ⟧t                = MΣ.Ση ⟦ t ⟧t i
  ⟦ pair[]Tm a b σ eb pb e i ⟧t = ⟦pair[]Tm⟧ a b σ eb pb e i
  ⟦ reflId {w = w} a ⟧t      = MI.reflId w ⟦ a ⟧t
  ⟦ reflId[]Tm {w = w} a σ e i ⟧t =
    M.≡Tm→PathP (MI.reflId[]Tm w ⟦ a ⟧t ⟦ σ ⟧S) (λ i → ⟦ e i ⟧T) i
  ⟦ reflId' {w = w} a ⟧t     = MI.reflId' w ⟦ a ⟧t
  ⟦ reflId≡reflId' {w = w} a e i ⟧t =
    M.≡Tm→PathP (MI.reflId≡reflId' w ⟦ a ⟧t) (λ i → ⟦ e i ⟧T) i
  ⟦ qId {w = w} a σ ⟧t       = ⟦qId⟧ w a σ
  ⟦ qId≡q {w = w} a σ e i ⟧t = ⟦qId≡q⟧ w a σ e i
  ⟦ Id-elim {w = w} a P d ⟧t = ⟦Id-elim⟧ w a P d
  ⟦ Id-elimβ {w = w} a P d i ⟧t = ⟦Id-elimβ⟧ w a P d i
  ⟦ Id-elim[]Tm {w = w} a P d σ ed pd i ⟧t = ⟦Id-elim[]Tm⟧ w a P d σ ed pd i
  ⟦ reflEq {w = w} a ⟧t      = ME.eqIntro w refl
  ⟦ reflect {w = w} e i ⟧t   = ME.eqElim w ⟦ e ⟧t i
  ⟦ Eqη {w = w} e i ⟧t       = Eqη' w ⟦ e ⟧t i
  ⟦ reflEq[]Tm {w = w} a σ e i ⟧t =
    M.≡Tm→PathP (ME.eqIntro[]Tm w refl ⟦ σ ⟧S) (λ i → ⟦ e i ⟧T) i

  -- | The helpers

  ⟦⁺⟧ {Γ} {Δ} A σ          = M._⁺ {Γ = ⟦ Γ ⟧C} {Δ = ⟦ Δ ⟧C} {A = ⟦ A ⟧T} ⟦ σ ⟧S
  ⟦⟪⟫⟧ σ a                 = M.⟪_,_⟫ ⟦ σ ⟧S ⟦ a ⟧t
  ⟦⟪⟫≡⁺∘⟨⟩⟧ σ a            = M.⟪⟫≡⁺∘⟨⟩ ⟦ σ ⟧S ⟦ a ⟧t
  ⟦⟨⟩∘⟧ {Γ} {Δ} {A} a σ    = M.⟨⟩∘ {Γ = ⟦ Γ ⟧C} {Δ = ⟦ Δ ⟧C} {A = ⟦ A ⟧T} ⟦ a ⟧t ⟦ σ ⟧S
  ⟦p⁺∘⟨q⟩≡id⟧ {Γ} {A}      = M.p⁺∘⟨q⟩≡id {Γ = ⟦ Γ ⟧C} {A = ⟦ A ⟧T}
  ⟦∘⁺⟧ {Γ} {Θ} {Δ} {A} σ' σ =
    M.∘⁺ {Γ = ⟦ Γ ⟧C} {Θ = ⟦ Θ ⟧C} {Δ = ⟦ Δ ⟧C} {A = ⟦ A ⟧T} ⟦ σ' ⟧S ⟦ σ ⟧S
  ⟦id⁺⟧ {Γ} {A}            = M.id⁺ {Γ = ⟦ Γ ⟧C} {A = ⟦ A ⟧T}
  ⟦p∘⁺⟧ {Γ} {Δ} {A} σ      = M.p∘⁺ {Γ = ⟦ Γ ⟧C} {Δ = ⟦ Δ ⟧C} {A = ⟦ A ⟧T} ⟦ σ ⟧S
  ⟦q[⁺]Tm⟧ {Γ} {Δ} {A} σ e = q[⁺]M ⟦ Γ ⟧C ⟦ Δ ⟧C ⟦ A ⟧T ⟦ σ ⟧S (λ i → ⟦ e i ⟧T)
  ⟦Π[]Ty⟧ {Γ} {Δ} A B σ    = MΠ.Π[]Ty {Γ = ⟦ Γ ⟧C} {Δ = ⟦ Δ ⟧C} ⟦ A ⟧T ⟦ B ⟧T ⟦ σ ⟧S
  ⟦lam[]Tm⟧ {Γ} {Δ} {A} {B} f σ e =
    lam[]M ⟦ Γ ⟧C ⟦ Δ ⟧C ⟦ A ⟧T ⟦ B ⟧T ⟦ f ⟧t ⟦ σ ⟧S (λ i → ⟦ e i ⟧T)
  ⟦Eq[]Ty⟧ {Γ} {Δ} w A a b σ =
    ME.Eq[]Ty w {Γ = ⟦ Γ ⟧C} {Δ = ⟦ Δ ⟧C} ⟦ A ⟧T ⟦ a ⟧t ⟦ b ⟧t ⟦ σ ⟧S
  ⟦Id[]Ty⟧ {Γ} {Δ} w A a b σ =
    MI.Id[]Ty w {Γ = ⟦ Γ ⟧C} {Δ = ⟦ Δ ⟧C} ⟦ A ⟧T ⟦ a ⟧t ⟦ b ⟧t ⟦ σ ⟧S
  ⟦qId⟧ {Γ} {Δ} w {A} a σ  = MI.qId w {Γ = ⟦ Γ ⟧C} {Δ = ⟦ Δ ⟧C} {A = ⟦ A ⟧T} ⟦ a ⟧t ⟦ σ ⟧S
  ⟦qId≡q⟧ {Γ} {Δ} w {A} a σ e =
    qId≡qM w ⟦ Γ ⟧C ⟦ Δ ⟧C ⟦ A ⟧T ⟦ a ⟧t ⟦ σ ⟧S (λ i → ⟦ e i ⟧T)
  ⟦Id-elim⟧ {Γ} w {A} a P d  = MI.Id-elim w {⟦ Γ ⟧C} {⟦ A ⟧T} ⟦ a ⟧t ⟦ P ⟧T ⟦ d ⟧t
  ⟦Id-elimβ⟧ {Γ} w {A} a P d = MI.Id-elimβ w {⟦ Γ ⟧C} {⟦ A ⟧T} ⟦ a ⟧t ⟦ P ⟧T ⟦ d ⟧t
  ⟦Id-elim[]Tm⟧ {Γ} {Δ} w {A} a P d σ {d'} ed pd =
    MI.Id-elim[]Tm w {⟦ Γ ⟧C} {⟦ Δ ⟧C} {⟦ A ⟧T} ⟦ a ⟧t ⟦ P ⟧T ⟦ d ⟧t ⟦ σ ⟧S {⟦ d' ⟧t}
                  ((λ i → ⟦ ed i ⟧T) , (λ i → ⟦ pd i ⟧t))
  ⟦Σ[]Ty⟧ {Γ} {Δ} A B σ    = MΣ.Σ[]Ty {Γ = ⟦ Γ ⟧C} {Δ = ⟦ Δ ⟧C} ⟦ A ⟧T ⟦ B ⟧T ⟦ σ ⟧S
  ⟦pair[]Tm⟧ {Γ} {Δ} {A} {B} a b σ {b'} eb pb e =
    pair[]M ⟦ Γ ⟧C ⟦ Δ ⟧C ⟦ A ⟧T ⟦ B ⟧T ⟦ a ⟧t ⟦ b ⟧t ⟦ σ ⟧S ⟦ b' ⟧t
            (λ i → ⟦ eb i ⟧T) (λ i → ⟦ pb i ⟧t) (λ i → ⟦ e i ⟧T)
  ⟦⊥-elim[]Tm⟧ {Γ} {Δ} A σ = M⊥.⊥-elim[]Tm {⟦ Γ ⟧C} {⟦ Δ ⟧C} ⟦ A ⟧T ⟦ σ ⟧S
  ⟦Nsuc[]Tm⟧ {Δ} {Γ} σ e   = Nsuc[]M ⟦ Γ ⟧C ⟦ Δ ⟧C ⟦ σ ⟧S (λ i → ⟦ e i ⟧T)
  ⟦Nat-elim⟧ {Γ} A Az As    = MN.Nat-elim {⟦ Γ ⟧C} ⟦ A ⟧T ⟦ Az ⟧t ⟦ As ⟧t
  ⟦Nat-elimβ-z⟧ {Γ} A Az As = MN.Nat-elimβ-z {⟦ Γ ⟧C} ⟦ A ⟧T ⟦ Az ⟧t ⟦ As ⟧t
  ⟦Nat-elimβ-s⟧ {Γ} A Az As n e =
    Nat-elimβ-sM ⟦ Γ ⟧C ⟦ A ⟧T ⟦ Az ⟧t ⟦ As ⟧t ⟦ n ⟧t (λ i → ⟦ e i ⟧T)
  ⟦Nat-elim[]Tm⟧ {Γ} {Δ} A Az As σ {Az'} ez pz {As'} es ps =
    MN.Nat-elim[]Tm {⟦ Γ ⟧C} {⟦ Δ ⟧C} ⟦ A ⟧T ⟦ Az ⟧t ⟦ As ⟧t ⟦ σ ⟧S
                   {⟦ Az' ⟧t} ((λ i → ⟦ ez i ⟧T) , (λ i → ⟦ pz i ⟧t))
                   {⟦ As' ⟧t} ((λ i → ⟦ es i ⟧T) , (λ i → ⟦ ps i ⟧t))
  ⟦Bool-elim[]Tm⟧ {Γ} {Δ} A t f σ {t'} {f'} et pt ef pf =
    MB.Bool-elim[]Tm {⟦ Γ ⟧C} {⟦ Δ ⟧C} ⟦ A ⟧T (⟦ t ⟧t , ⟦ f ⟧t) ⟦ σ ⟧S {⟦ t' ⟧t , ⟦ f' ⟧t}
                 ((λ i → ⟦ et i ⟧T) , (λ i → ⟦ pt i ⟧t)) ((λ i → ⟦ ef i ⟧T) , (λ i → ⟦ pf i ⟧t))


  -- | The interpretation is a morphism of CwFs and it preserves everything on the nose
  open Functor
  open CwFMorphism

  ⟦⟧-functor : Functor SynCat C
  ⟦⟧-functor .F-ob      = ⟦_⟧C
  ⟦⟧-functor .F-hom     = ⟦_⟧S
  ⟦⟧-functor .F-id      = refl
  ⟦⟧-functor .F-seq _ _ = refl

  ⟦⟧-morphism : CwFMorphism SynCat C SynCwF M
  ⟦⟧-morphism .ctxMorph        = ⟦⟧-functor
  ⟦⟧-morphism .tyMorph         = ⟦_⟧T
  ⟦⟧-morphism .tmMorph         = ⟦_⟧t
  ⟦⟧-morphism .preserves⟨⟩     = refl
  ⟦⟧-morphism .preserves[]Ty _ = refl
  ⟦⟧-morphism .preserves[]Tm _ = refl
  ⟦⟧-morphism .preserves▹ _ _  = refl
  ⟦⟧-morphism .preservesp      = refl
  ⟦⟧-morphism .preservesq      = M.reindex {e = refl} refl

  -- ... and of the type formers
  ⟦⟧-Unit : Unit-Morphism ⟦⟧-morphism SynUnit MU
  ⟦⟧-Unit .Unit-Morphism.preservesUnitTy = refl

  ⟦⟧-Π : Π-Morphism ⟦⟧-morphism SynΠ MΠ
  ⟦⟧-Π .Π-Morphism.preservesΠTy A B pB        = cong (MΠ.ΠTy ⟦ A ⟧T) pB
  ⟦⟧-Π .Π-Morphism.preserves-lam {A = A} f pB pf =
    cong (MΠ.ΠTy ⟦ A ⟧T) pB , (λ i → MΠ.lam (pf i))

  ⟦⟧-Σ : Σ-Morphism ⟦⟧-morphism SynΣ MΣ
  ⟦⟧-Σ .Σ-Morphism.preservesΣTy A B pB = cong (MΣ.ΣTy ⟦ A ⟧T) pB
  ⟦⟧-Σ .Σ-Morphism.preserves-pair {A = A} a b pB pb =
      cong (MΣ.ΣTy ⟦ A ⟧T) pB
    , (λ i → MΣ.pair {B = pB i} ⟦ a ⟧t (M.≡Tm→PathP pb (λ i → pB i M.[ M.⟨ ⟦ a ⟧t ⟩ ]Ty) i))

  private
    -- In the preservation laws for the eliminators the path of contexts is
    -- refl ∙ cong (G M.▹_) e for a path e from a type to itself
    ▹loop : {G : C.ob} {T : M.Ty G} (e : T ≡ T) → refl ≡ refl ∙ cong (G M.▹_) e
    ▹loop {G} e = rUnit refl ∙ cong (λ e → refl ∙ cong (G M.▹_) e) (M.isSetTy _ _ _ refl e)

  ⟦⟧-⊥ : ⊥-Morphism ⟦⟧-morphism Syn⊥ M⊥
  ⟦⟧-⊥ .⊥-Morphism.preserves⊥Ty = refl
  ⟦⟧-⊥ .⊥-Morphism.preserves-⊥-elim {Γ} A e {A'} =
    J (λ d _ → (pA : PathP (λ i → M.Ty (d i)) ⟦ A ⟧T A')
             → PathP (λ i → M.Tm (d i) (pA i)) (M⊥.⊥-elim ⟦ A ⟧T) (M⊥.⊥-elim A'))
      (λ pA i → M⊥.⊥-elim (pA i))
      (▹loop e)

  ⟦⟧-Bool : Bool-Morphism ⟦⟧-morphism SynBool MB
  ⟦⟧-Bool .Bool-Morphism.preservesBoolTy  = refl
  ⟦⟧-Bool .Bool-Morphism.preserves-Btrue  = M.reflTm
  ⟦⟧-Bool .Bool-Morphism.preserves-Bfalse = M.reflTm
  ⟦⟧-Bool .Bool-Morphism.preserves-Bool-elim {Γ} A tf e {A'} pA {tf'} =
    J (λ d _ → (pA : PathP (λ i → M.Ty (d i)) ⟦ A ⟧T A')
             → ⟦ tf .fst ⟧t M.≡Tm tf' .fst
             → ⟦ tf .snd ⟧t M.≡Tm tf' .snd
             → PathP (λ i → M.Tm (d i) (pA i))
                     (MB.Bool-elim ⟦ A ⟧T (⟦ tf .fst ⟧t , ⟦ tf .snd ⟧t)) (MB.Bool-elim A' tf'))
      (λ pA pt pf i → MB.Bool-elim (pA i)
                        ( M.≡Tm→PathP pt (λ i → pA i M.[ M.⟨ MB.Btrue ⟩ ]Ty) i
                        , M.≡Tm→PathP pf (λ i → pA i M.[ M.⟨ MB.Bfalse ⟩ ]Ty) i))
      (▹loop e) pA

  private
    Nat-elim-pres : {G : C.ob} (A : M.Ty (G M.▹ MN.NatTy))
                    (Az : M.Tm G (A M.[ M.⟨ MN.Nzero ⟩ ]Ty))
                    (As : M.Tm (G M.▹ MN.NatTy M.▹ A) (A M.[ MN.sucσ ]Ty))
                    (d : G M.▹ MN.NatTy ≡ G M.▹ MN.NatTy) (hd : refl ≡ d)
                    (A' : M.Ty (G M.▹ MN.NatTy)) (pA : PathP (λ i → M.Ty (d i)) A A')
                    (D : G M.▹ MN.NatTy M.▹ A ≡ G M.▹ MN.NatTy M.▹ A')
                    (hD : (λ i → d i M.▹ pA i) ≡ D)
                    {Az' : M.Tm G (A' M.[ M.⟨ MN.Nzero ⟩ ]Ty)}
                  → Az M.≡Tm Az'
                  → {As' : M.Tm (G M.▹ MN.NatTy M.▹ A') (A' M.[ MN.sucσ ]Ty)}
                    (es : PathP (λ i → M.Ty (D i)) (A M.[ MN.sucσ ]Ty) (A' M.[ MN.sucσ ]Ty))
                    (ps : PathP (λ i → M.Tm (D i) (es i)) As As')
                  → PathP (λ i → M.Tm (d i) (pA i)) (MN.Nat-elim A Az As) (MN.Nat-elim A' Az' As')
    Nat-elim-pres A Az As =
      J> (J> (J> λ pz es ps →
        cong₂ (MN.Nat-elim A) (M.≡Tm→≡ pz) (M.≡Tm→≡ (es , ps))))

  ⟦⟧-Nat : Nat-Morphism ⟦⟧-morphism SynNat MN
  ⟦⟧-Nat .Nat-Morphism.preservesNatTy  = refl
  ⟦⟧-Nat .Nat-Morphism.preserves-Nzero = M.reflTm
  ⟦⟧-Nat .Nat-Morphism.preserves-Nsuc {Γ} e =
    J (λ d _ → (es : PathP (λ i → M.Ty (d i)) (MN.NatTy M.[ M.p ]Ty) (MN.NatTy M.[ M.p ]Ty))
             → PathP (λ i → M.Tm (d i) (es i)) MN.Nsuc MN.Nsuc)
      (λ es → M.≡Tm→PathP M.reflTm es)
      (▹loop e)
  ⟦⟧-Nat .Nat-Morphism.preserves-Nat-elim {Γ} A Az As e {A'} pA pz es ps =
    Nat-elim-pres ⟦ A ⟧T ⟦ Az ⟧t ⟦ As ⟧t _ (▹loop e) A' pA _ (lUnit _) pz es ps

  ⟦⟧-Eq : (w : HasEq t) → Eq-Morphism ⟦⟧-morphism (SynEq w) (ME w)
  ⟦⟧-Eq w .Eq-Morphism.preservesEqTy A a b = refl
  ⟦⟧-Eq w .Eq-Morphism.preserves-eqIntro {A = A} {a} {b} e =
          CwFMorphism.tmMorph≡Tm ⟦⟧-morphism (eqIntroS≡ w e)
    M.∙Tm ( (λ i → ME.EqTy w ⟦ A ⟧T ⟦ a ⟧t ⟦ e i ⟧t)
          , (λ i → ME.eqIntro w (λ j → ⟦ e (i ∧ j) ⟧t)))

  private
    -- the path of contexts in the preservation law for the eliminator of
    -- identity types is refl ∙ _, over a loop of types
    Id-elim-pres : (w : HasId t) {G : C.ob} {A : M.Ty G} (a : M.Tm G A)
                   (P : M.Ty (MI.IdCtx w A a)) (d : M.Tm G (P M.[ MI.reflSub w a ]Ty))
                   (e : MI.IdTy w (A M.[ M.p ]Ty) (a M.[ M.p ]Tm) M.q
                      ≡ MI.IdTy w (A M.[ M.p ]Ty) (a M.[ M.p ]Tm) M.q)
                   (he : refl ≡ e)
                   (D : MI.IdCtx w A a ≡ MI.IdCtx w A a) (hD : (λ i → G M.▹ A M.▹ e i) ≡ D)
                   (P' : M.Ty (MI.IdCtx w A a)) (pP : PathP (λ i → M.Ty (D i)) P P')
                   {d' : M.Tm G (P' M.[ MI.reflSub w a ]Ty)}
                 → d M.≡Tm d'
                 → PathP (λ i → M.Tm (D i) (pP i)) (MI.Id-elim w a P d) (MI.Id-elim w a P' d')
    Id-elim-pres w a P d =
      J> (J> (J> λ pd → cong (MI.Id-elim w a P) (M.≡Tm→≡ pd)))

  ⟦⟧-Id : (w : HasId t) → Id-Morphism ⟦⟧-morphism (SynId w) (MI w)
  ⟦⟧-Id w .Id-Morphism.preservesIdTy A a b = refl
  ⟦⟧-Id w .Id-Morphism.preserves-reflId a  = M.reflTm
  ⟦⟧-Id w .Id-Morphism.preserves-Id-elim a P d e {P'} pP pd =
    Id-elim-pres w ⟦ a ⟧t ⟦ P ⟧T ⟦ d ⟧t e (M.isSetTy _ _ _ refl e) _ (lUnit _) P' pP pd

  -- | The interpretation, as a morphism of models

  ⟦⟧-model : Model-Morphism t Syn N
  ⟦⟧-model .Model-Morphism.cwfMor  = ⟦⟧-morphism
  ⟦⟧-model .Model-Morphism.Unitmor = ⟦⟧-Unit
  ⟦⟧-model .Model-Morphism.Πmor    = ⟦⟧-Π
  ⟦⟧-model .Model-Morphism.⊥mor    = ⟦⟧-⊥
  ⟦⟧-model .Model-Morphism.Boolmor = ⟦⟧-Bool
  ⟦⟧-model .Model-Morphism.Natmor  = ⟦⟧-Nat
  ⟦⟧-model .Model-Morphism.Σmor    = ⟦⟧-Σ
  ⟦⟧-model .Model-Morphism.Eqmor   = ⟦⟧-Eq
  ⟦⟧-model .Model-Morphism.Idmor   = ⟦⟧-Id
