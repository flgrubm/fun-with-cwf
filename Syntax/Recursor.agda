-- The interpretation of the syntax in an arbitrary model
--
-- For a model N, the four functions ⟦_⟧Con, ⟦_⟧Subst, ⟦_⟧Ty, ⟦_⟧Tm are
-- defined by pattern matching. Every operation of a model is a constructor of
-- the syntax, so a point constructor is sent to the operation of N, a path
-- constructor to the corresponding law of N and a set-truncation constructor
-- to the fact that N has sets of substitutions, types and terms.
--
-- The interpretation is a morphism of models (⟦⟧-model). It preserves
-- everything by refl, except that the laws for the eliminators are stated
-- over paths of contexts that are here only equal to refl.
--
open import CwF.Models using (TypeFormers)

module Syntax.Recursor (fs : TypeFormers) where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor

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
open import CwF.StrictMorphism.Models
open import CwF.StrictMorphism.Pi
open import CwF.StrictMorphism.PiWithoutEta
open import CwF.StrictMorphism.Sigma
open import CwF.StrictMorphism.Empty
open import CwF.StrictMorphism.Unit
open import CwF.StrictMorphism.Bool
open import CwF.StrictMorphism.Nat
open import CwF.StrictMorphism.Eq
open import CwF.StrictMorphism.Id
open import CwF.Instances.Syn fs

open import Syntax.Base fs

-- The interpretation of the syntax in a model N
module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (N : Model C fs ℓTy ℓTm) where

  open Model N renaming (cwf to M)

  private
    module C = Category C
    module M = Algebraic.CwF M
    module MΠ (w : has Π-types) = Π-Structure (str Π-types w)
    module MΣ (w : has Σ-types) = Σ-Structure (str Σ-types w)
    module M⊥ (w : has ⊥-type) = ⊥-Structure (str ⊥-type w)
    module MU (w : has Unit-type) = Unit-Structure (str Unit-type w)
    module MB (w : has Bool-type) = Bool-Structure (str Bool-type w)
    module MN (w : has Nat-type) = Nat-Structure (str Nat-type w)
    module ME (w : has Eq-types) = Eq-Structure (str Eq-types w)
    module MI (w : has Id-types) = Id-Structure (str Id-types w)
    module MP (w : has Π-types-without-η) = ΠWithoutEta-Structure (str Π-types-without-η w)

  private
    -- uniqueness of equality proofs in the form of the syntax
    Eqη' : (w : has Eq-types) {G : C.ob} {A : M.Ty G} {a b : M.Tm G A}
           (x : M.Tm G (ME.EqTy w A a b))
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

    lam[]M : (w : has Π-types) (G D : C.ob) (AM : M.Ty G) (BM : M.Ty (G M.▹ AM))
             (fM : M.Tm (G M.▹ AM) BM) (σM : C [ D , G ])
             (eM : MΠ.ΠTy w AM BM M.[ σM ]Ty ≡ MΠ.ΠTy w (AM M.[ σM ]Ty) (BM M.[ σM M.⁺ ]Ty))
           → PathP (λ i → M.Tm D (eM i)) (MΠ.lam w fM M.[ σM ]Tm) (MΠ.lam w (fM M.[ σM M.⁺ ]Tm))
    lam[]M w G D AM BM fM σM eM = M.≡Tm→PathP (MΠ.lam[]Tm w fM σM) eM

    lam⁻[]M : (w : has Π-types-without-η) (G D : C.ob) (AM : M.Ty G) (BM : M.Ty (G M.▹ AM))
              (fM : M.Tm (G M.▹ AM) BM) (σM : C [ D , G ])
              (eM : MP.ΠTy w AM BM M.[ σM ]Ty ≡ MP.ΠTy w (AM M.[ σM ]Ty) (BM M.[ σM M.⁺ ]Ty))
            → PathP (λ i → M.Tm D (eM i)) (MP.lam w fM M.[ σM ]Tm) (MP.lam w (fM M.[ σM M.⁺ ]Tm))
    lam⁻[]M w G D AM BM fM σM eM = M.≡Tm→PathP (MP.lam[]Tm w fM σM) eM

    app⁻[]M : (w : has Π-types-without-η) (G D : C.ob) (AM : M.Ty G) (BM : M.Ty (G M.▹ AM))
              (FM : M.Tm G (MP.ΠTy w AM BM)) (σM : C [ D , G ])
              (F'M : M.Tm D (MP.ΠTy w (AM M.[ σM ]Ty) (BM M.[ σM M.⁺ ]Ty)))
              (eM : MP.ΠTy w AM BM M.[ σM ]Ty ≡ MP.ΠTy w (AM M.[ σM ]Ty) (BM M.[ σM M.⁺ ]Ty))
              (pM : PathP (λ i → M.Tm D (eM i)) (FM M.[ σM ]Tm) F'M)
            → MP.app w FM M.[ σM M.⁺ ]Tm ≡ MP.app w F'M
    app⁻[]M w G D AM BM FM σM F'M eM pM = MP.app[]Tm w FM σM (eM , pM)

    pair[]M : (w : has Σ-types) (G D : C.ob) (AM : M.Ty G) (BM : M.Ty (G M.▹ AM)) (aM : M.Tm G AM)
              (bM : M.Tm G (BM M.[ M.⟨ aM ⟩ ]Ty)) (σM : C [ D , G ])
              (b'M : M.Tm D (BM M.[ σM M.⁺ ]Ty M.[ M.⟨ aM M.[ σM ]Tm ⟩ ]Ty))
              (ebM : BM M.[ M.⟨ aM ⟩ ]Ty M.[ σM ]Ty ≡ BM M.[ σM M.⁺ ]Ty M.[ M.⟨ aM M.[ σM ]Tm ⟩ ]Ty)
              (pbM : PathP (λ i → M.Tm D (ebM i)) (bM M.[ σM ]Tm) b'M)
              (eM : MΣ.ΣTy w AM BM M.[ σM ]Ty ≡ MΣ.ΣTy w (AM M.[ σM ]Ty) (BM M.[ σM M.⁺ ]Ty))
            → PathP (λ i → M.Tm D (eM i))
                    (MΣ.pair w aM bM M.[ σM ]Tm) (MΣ.pair w (aM M.[ σM ]Tm) b'M)
    pair[]M w G D AM BM aM bM σM b'M ebM pbM eM =
      M.≡Tm→PathP (MΣ.pair[]Tm w aM bM σM (ebM , pbM)) eM

    Nsuc[]M : (w : has Nat-type) (G D : C.ob) (σM : C [ D , G ])
              (eM : MN.NatTy w M.[ M.p ]Ty M.[ MN._⁺Nat w σM ]Ty ≡ MN.NatTy w M.[ M.p ]Ty)
            → PathP (λ i → M.Tm (D M.▹ MN.NatTy w) (eM i))
                    (MN.Nsuc w M.[ MN._⁺Nat w σM ]Tm) (MN.Nsuc w)
    Nsuc[]M w G D σM eM = M.≡Tm→PathP (MN.Nsuc[]Tm w σM) eM

    Nat-elimβ-sM : (w : has Nat-type) (G : C.ob) (AM : M.Ty (G M.▹ MN.NatTy w))
                   (AzM : M.Tm G (AM M.[ M.⟨ MN.Nzero w ⟩ ]Ty))
                   (AsM : M.Tm (G M.▹ MN.NatTy w M.▹ AM) (AM M.[ MN.sucσ w ]Ty))
                   (nM : M.Tm G (MN.NatTy w))
                   (eM : AM M.[ MN.sucσ w ]Ty
                            M.[ M.⟪_,_⟫ M.⟨ nM ⟩ (MN.Nat-elim w AM AzM AsM M.[ M.⟨ nM ⟩ ]Tm) ]Ty
                       ≡ AM M.[ MN.suc⁺ w C.∘ M.⟨ nM ⟩ ]Ty)
                 → PathP (λ i → M.Tm G (eM i))
                         (AsM M.[ M.⟪_,_⟫ M.⟨ nM ⟩ (MN.Nat-elim w AM AzM AsM M.[ M.⟨ nM ⟩ ]Tm) ]Tm)
                         (MN.Nat-elim w AM AzM AsM M.[ MN.suc⁺ w C.∘ M.⟨ nM ⟩ ]Tm)
    Nat-elimβ-sM w G AM AzM AsM nM eM = M.≡Tm→PathP (MN.Nat-elimβ-s w AM AzM AsM nM) eM

    qId≡qM : (w : has Id-types) (G D : C.ob) (AM : M.Ty G) (aM : M.Tm G AM) (σM : C [ D , G ])
             (eM : MI.IdTy w (AM M.[ M.p ]Ty) (aM M.[ M.p ]Tm) M.q M.[ σM M.⁺ C.∘ M.p ]Ty
                 ≡ MI.IdTy w (AM M.[ σM ]Ty M.[ M.p ]Ty)
                             (aM M.[ σM ]Tm M.[ M.p ]Tm) M.q M.[ M.p ]Ty)
           → PathP (λ i → M.Tm (MI.IdCtx w (AM M.[ σM ]Ty) (aM M.[ σM ]Tm)) (eM i))
                   (MI.qId w aM σM) M.q
    qId≡qM w G D AM aM σM eM = M.≡Tm→PathP (MI.qId≡q w aM σM) eM

  private
    variable
      Γ Δ Θ : Con

  ⟦_⟧Con : Con → C.ob
  ⟦_⟧Subst : Subst Δ Γ → C [ ⟦ Δ ⟧Con , ⟦ Γ ⟧Con ]
  ⟦_⟧Ty : Ty Γ → M.Ty ⟦ Γ ⟧Con
  ⟦_⟧Tm : {A : Ty Γ} → Tm Γ A → M.Tm ⟦ Γ ⟧Con ⟦ A ⟧Ty

  -- Agda checks the clauses of the four functions one function at a time,
  -- but the clause for a constructor only typechecks once the interpretation
  -- of everything in its type computes and these dependencies go both ways.
  -- So the clauses that need a later function are given by the helpers
  -- declared here, which are defined after all four.
  private
    ⟦⁺⟧ : (A : Ty Γ) (σ : Subst Δ Γ) → C [ ⟦ Δ ▹ A [ σ ]Ty ⟧Con , ⟦ Γ ▹ A ⟧Con ]

    ⟦⟪⟫⟧ : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty)) → C [ ⟦ Δ ⟧Con , ⟦ Γ ▹ A ⟧Con ]
    ⟦⟪⟫≡⁺∘⟨⟩⟧ : {A : Ty Γ} (σ : Subst Δ Γ) (a : Tm Δ (A [ σ ]Ty))
              → ⟦ ⟪ σ , a ⟫ ⟧Subst ≡ ⟦ σ ⁺ ∘ ⟨ a ⟩ ⟧Subst
    ⟦⟨⟩∘⟧ : {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
          → ⟦ ⟨ a ⟩ ∘ σ ⟧Subst ≡ ⟦ σ ⁺ ∘ ⟨ a [ σ ]Tm ⟩ ⟧Subst
    ⟦p⁺∘⟨q⟩≡id⟧ : {A : Ty Γ} → ⟦ p ⁺ ∘ ⟨ q ⟩ ⟧Subst ≡ ⟦ id {Γ ▹ A} ⟧Subst
    ⟦∘⁺⟧ : {A : Ty Γ} (σ' : Subst Θ Δ) (σ : Subst Δ Γ)
         → PathP (λ i → C [ ⟦ Θ ▹ [][]Ty A σ' σ i ⟧Con , ⟦ Γ ▹ A ⟧Con ])
                 ⟦ (σ ∘ σ') ⁺ ⟧Subst ⟦ σ ⁺ ∘ σ' ⁺ ⟧Subst
    ⟦id⁺⟧ : {A : Ty Γ}
          → PathP (λ i → C [ ⟦ Γ ▹ [id]Ty A i ⟧Con , ⟦ Γ ▹ A ⟧Con ]) ⟦ id ⁺ ⟧Subst ⟦ id ⟧Subst
    ⟦p∘⁺⟧ : {A : Ty Γ} (σ : Subst Δ Γ)
          → ⟦ p {A = A} ∘ σ ⁺ ⟧Subst ≡ ⟦ σ ∘ p ⟧Subst
    ⟦q[⁺]Tm⟧ : {A : Ty Γ} (σ : Subst Δ Γ)
               (e : A [ p ]Ty [ σ ⁺ ]Ty ≡ A [ σ ]Ty [ p ]Ty)
             → PathP (λ i → M.Tm ⟦ Δ ▹ A [ σ ]Ty ⟧Con ⟦ e i ⟧Ty) ⟦ q [ σ ⁺ ]Tm ⟧Tm ⟦ q ⟧Tm
    ⟦Π[]Ty⟧ : (w : has Π-types) (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
            → ⟦ ΠTy w A B [ σ ]Ty ⟧Ty ≡ ⟦ ΠTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty) ⟧Ty
    ⟦Π⁻[]Ty⟧ : (w : has Π-types-without-η) (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
             → ⟦ Π⁻Ty w A B [ σ ]Ty ⟧Ty ≡ ⟦ Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty) ⟧Ty
    ⟦lam⁻[]Tm⟧ : (w : has Π-types-without-η) {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B)
                 (σ : Subst Δ Γ)
                 (e : Π⁻Ty w A B [ σ ]Ty ≡ Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
               → PathP (λ i → M.Tm ⟦ Δ ⟧Con ⟦ e i ⟧Ty)
                       ⟦ lam⁻ f [ σ ]Tm ⟧Tm ⟦ lam⁻ (f [ σ ⁺ ]Tm) ⟧Tm
    ⟦app⁻[]Tm⟧ : (w : has Π-types-without-η) {A : Ty Γ} {B : Ty (Γ ▹ A)}
                 (F : Tm Γ (Π⁻Ty w A B)) (σ : Subst Δ Γ)
                 {F' : Tm Δ (Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))}
                 (e : Π⁻Ty w A B [ σ ]Ty ≡ Π⁻Ty w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
                 (pF : PathP (λ i → Tm Δ (e i)) (F [ σ ]Tm) F')
               → ⟦ app⁻ F [ σ ⁺ ]Tm ⟧Tm ≡ ⟦ app⁻ F' ⟧Tm
    ⟦Id[]Ty⟧ : (w : has Id-types) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
             → ⟦ IdTy w A a b [ σ ]Ty ⟧Ty ≡ ⟦ IdTy w (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm) ⟧Ty
    ⟦qId⟧ : (w : has Id-types) {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
          → M.Tm ⟦ IdCtx w (A [ σ ]Ty) (a [ σ ]Tm) ⟧Con ⟦ IdFrom w a [ σ ⁺ ∘ p ]Ty ⟧Ty
    ⟦qId≡q⟧ : (w : has Id-types) {A : Ty Γ} (a : Tm Γ A) (σ : Subst Δ Γ)
              (e : IdFrom w a [ σ ⁺ ∘ p ]Ty ≡ IdFrom w (a [ σ ]Tm) [ p ]Ty)
            → PathP (λ i → M.Tm ⟦ IdCtx w (A [ σ ]Ty) (a [ σ ]Tm) ⟧Con ⟦ e i ⟧Ty)
                    ⟦ qId a σ ⟧Tm ⟦ q ⟧Tm
    ⟦Id-elim⟧ : (w : has Id-types) {A : Ty Γ} (a : Tm Γ A)
                    (P : Ty (IdCtx w A a))
                    (d : Tm Γ (P [ reflSub a ]Ty))
              → M.Tm ⟦ IdCtx w A a ⟧Con ⟦ P ⟧Ty
    ⟦Id-elimβ⟧ : (w : has Id-types) {A : Ty Γ} (a : Tm Γ A)
                    (P : Ty (IdCtx w A a))
                    (d : Tm Γ (P [ reflSub a ]Ty))
               → ⟦ Id-elim a P d [ reflSub a ]Tm ⟧Tm ≡ ⟦ d ⟧Tm
    ⟦Id-elim[]Tm⟧ : (w : has Id-types) {A : Ty Γ} (a : Tm Γ A)
                    (P : Ty (IdCtx w A a))
                    (d : Tm Γ (P [ reflSub a ]Ty))
                    (σ : Subst Δ Γ)
                    {d' : Tm Δ (P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm) ]Ty)}
                    (ed : P [ reflSub a ]Ty [ σ ]Ty ≡ P [ σ ⁺Id ]Ty [ reflSub (a [ σ ]Tm) ]Ty)
                    (pd : PathP (λ i → Tm Δ (ed i)) (d [ σ ]Tm) d')
                  → ⟦ Id-elim a P d [ σ ⁺Id ]Tm ⟧Tm ≡ ⟦ Id-elim (a [ σ ]Tm) (P [ σ ⁺Id ]Ty) d' ⟧Tm
    ⟦Eq[]Ty⟧ : (w : has Eq-types) (A : Ty Γ) (a b : Tm Γ A) (σ : Subst Δ Γ)
             → ⟦ EqTy w A a b [ σ ]Ty ⟧Ty ≡ ⟦ EqTy w (A [ σ ]Ty) (a [ σ ]Tm) (b [ σ ]Tm) ⟧Ty
    ⟦Σ[]Ty⟧ : (w : has Σ-types) (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : Subst Δ Γ)
            → ⟦ ΣTy w A B [ σ ]Ty ⟧Ty ≡ ⟦ ΣTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty) ⟧Ty
    ⟦pair[]Tm⟧ : (w : has Σ-types) {A : Ty Γ} {B : Ty (Γ ▹ A)} (a : Tm Γ A)
                 (b : Tm Γ (B [ ⟨ a ⟩ ]Ty)) (σ : Subst Δ Γ)
                 {b' : Tm Δ (B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)}
                 (eb : B [ ⟨ a ⟩ ]Ty [ σ ]Ty ≡ B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty)
                 (pb : PathP (λ i → Tm Δ (eb i)) (b [ σ ]Tm) b')
                 (e : ΣTy w A B [ σ ]Ty ≡ ΣTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
               → PathP (λ i → M.Tm ⟦ Δ ⟧Con ⟦ e i ⟧Ty)
                       ⟦ pair a b [ σ ]Tm ⟧Tm ⟦ pair (a [ σ ]Tm) b' ⟧Tm
    ⟦lam[]Tm⟧ : (w : has Π-types) {A : Ty Γ} {B : Ty (Γ ▹ A)} (f : Tm (Γ ▹ A) B) (σ : Subst Δ Γ)
                (e : ΠTy w A B [ σ ]Ty ≡ ΠTy w (A [ σ ]Ty) (B [ σ ⁺ ]Ty))
              → PathP (λ i → M.Tm ⟦ Δ ⟧Con ⟦ e i ⟧Ty) ⟦ lam f [ σ ]Tm ⟧Tm ⟦ lam (f [ σ ⁺ ]Tm) ⟧Tm
    ⟦Bool-elim[]Tm⟧ : (w : has Bool-type) (A : Ty (Γ ▹ BoolTy w))
                      (t : Tm Γ (A [ ⟨ Btrue ⟩ ]Ty)) (f : Tm Γ (A [ ⟨ Bfalse ⟩ ]Ty)) (σ : Subst Δ Γ)
                      {t' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)}
                      {f' : Tm Δ (A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)}
                      (et : A [ ⟨ Btrue ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Btrue ⟩ ]Ty)
                      (pt : PathP (λ i → Tm Δ (et i)) (t [ σ ]Tm) t')
                      (ef : A [ ⟨ Bfalse ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Bool ]Ty [ ⟨ Bfalse ⟩ ]Ty)
                      (pf : PathP (λ i → Tm Δ (ef i)) (f [ σ ]Tm) f')
                    → ⟦ Bool-elim A t f [ σ ⁺Bool ]Tm ⟧Tm ≡ ⟦ Bool-elim (A [ σ ⁺Bool ]Ty) t' f' ⟧Tm
    ⟦Nsuc[]Tm⟧ : (w : has Nat-type) (σ : Subst Δ Γ)
                 (e : NatTy w [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy w [ p ]Ty)
               → PathP (λ i → M.Tm ⟦ Δ ▹ NatTy w ⟧Con ⟦ e i ⟧Ty) ⟦ Nsuc [ σ ⁺Nat ]Tm ⟧Tm ⟦ Nsuc ⟧Tm
    ⟦Nat-elim⟧ : (w : has Nat-type) (A : Ty (Γ ▹ NatTy w))
                 (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                 (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
               → M.Tm ⟦ Γ ▹ NatTy w ⟧Con ⟦ A ⟧Ty
    ⟦Nat-elimβ-z⟧ : (w : has Nat-type) (A : Ty (Γ ▹ NatTy w))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
                  → ⟦ Nat-elim A Az As [ ⟨ Nzero ⟩ ]Tm ⟧Tm ≡ ⟦ Az ⟧Tm
    ⟦Nat-elimβ-s⟧ : (w : has Nat-type) (A : Ty (Γ ▹ NatTy w))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
                    (n : Tm Γ (NatTy w))
                    (e : A [ sucσ ]Ty [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Ty
                       ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty)
                  → PathP (λ i → M.Tm ⟦ Γ ⟧Con ⟦ e i ⟧Ty)
                          ⟦ As [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Tm ⟧Tm
                          ⟦ Nat-elim A Az As [ suc⁺ ∘ ⟨ n ⟩ ]Tm ⟧Tm
    ⟦Nat-elim[]Tm⟧ : (w : has Nat-type) (A : Ty (Γ ▹ NatTy w))
                     (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                     (As : Tm (Γ ▹ NatTy w ▹ A) (A [ sucσ ]Ty))
                     (σ : Subst Δ Γ)
                     {Az' : Tm Δ (A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)}
                     (ez : A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)
                     (pz : PathP (λ i → Tm Δ (ez i)) (Az [ σ ]Tm) Az')
                     {As' : Tm (Δ ▹ NatTy w ▹ A [ σ ⁺Nat ]Ty) (A [ σ ⁺Nat ]Ty [ sucσ ]Ty)}
                     (es : A [ sucσ ]Ty [ (σ ⁺Nat) ⁺ ]Ty ≡ A [ σ ⁺Nat ]Ty [ sucσ ]Ty)
                     (ps : PathP (λ i → Tm (Δ ▹ NatTy w ▹ A [ σ ⁺Nat ]Ty) (es i))
                                 (As [ (σ ⁺Nat) ⁺ ]Tm) As')
                   → ⟦ Nat-elim A Az As [ σ ⁺Nat ]Tm ⟧Tm ≡ ⟦ Nat-elim (A [ σ ⁺Nat ]Ty) Az' As' ⟧Tm
    ⟦⊥-elim[]Tm⟧ : (w : has ⊥-type) (A : Ty (Γ ▹ ⊥Ty w)) (σ : Subst Δ Γ)
                 → ⟦ ⊥-elim A [ σ ⁺⊥ ]Tm ⟧Tm ≡ ⟦ ⊥-elim (A [ σ ⁺⊥ ]Ty) ⟧Tm

  -- | Contexts

  ⟦ ε ⟧Con     = M.⟨⟩ .fst
  ⟦ Γ ▹ A ⟧Con = ⟦ Γ ⟧Con M.▹ ⟦ A ⟧Ty

  -- | Substitutions

  ⟦ id ⟧Subst                      = C.id
  ⟦ σ ∘ σ' ⟧Subst                  = ⟦ σ ⟧Subst C.∘ ⟦ σ' ⟧Subst
  ⟦ idl σ i ⟧Subst                 = C.⋆IdR ⟦ σ ⟧Subst i
  ⟦ idr σ i ⟧Subst                 = C.⋆IdL ⟦ σ ⟧Subst i
  ⟦ assoc σ σ' σ'' i ⟧Subst        = C.⋆Assoc ⟦ σ'' ⟧Subst ⟦ σ' ⟧Subst ⟦ σ ⟧Subst (~ i)
  ⟦ isSetSubst σ τ e e' i j ⟧Subst =
    C.isSetHom ⟦ σ ⟧Subst ⟦ τ ⟧Subst (λ j → ⟦ e j ⟧Subst) (λ j → ⟦ e' j ⟧Subst) i j
  ⟦ ! ⟧Subst                       = M.⟨⟩ .snd _ .fst
  ⟦ !η σ i ⟧Subst                  = M.⟨⟩ .snd _ .snd ⟦ σ ⟧Subst (~ i)
  ⟦ p ⟧Subst                       = M.p
  ⟦ _⁺ {A = A} σ ⟧Subst            = ⟦⁺⟧ A σ
  ⟦ ⟨ a ⟩ ⟧Subst                   = M.⟨ ⟦ a ⟧Tm ⟩
  ⟦ ⟪ σ , a ⟫ ⟧Subst               = ⟦⟪⟫⟧ σ a
  ⟦ ⟪⟫≡⁺∘⟨⟩ σ a i ⟧Subst           = ⟦⟪⟫≡⁺∘⟨⟩⟧ σ a i
  ⟦ ⟨⟩∘ a σ i ⟧Subst               = ⟦⟨⟩∘⟧ a σ i
  ⟦ p⁺∘⟨q⟩≡id i ⟧Subst             = ⟦p⁺∘⟨q⟩≡id⟧ i
  ⟦ ∘⁺ σ' σ i ⟧Subst               = ⟦∘⁺⟧ σ' σ i
  ⟦ id⁺ i ⟧Subst                   = ⟦id⁺⟧ i
  ⟦ p∘⁺ σ i ⟧Subst                 = ⟦p∘⁺⟧ σ i
  ⟦ p∘⟨⟩≡id a i ⟧Subst             = M.p∘⟨⟩≡id ⟦ a ⟧Tm i

  -- | Types

  ⟦ A [ σ ]Ty ⟧Ty             = ⟦ A ⟧Ty M.[ ⟦ σ ⟧Subst ]Ty
  ⟦ [id]Ty A i ⟧Ty            = M.[id]Ty ⟦ A ⟧Ty i
  ⟦ [][]Ty A σ' σ i ⟧Ty       = M.[][]Ty ⟦ A ⟧Ty ⟦ σ' ⟧Subst ⟦ σ ⟧Subst i
  ⟦ isSetTy A B e e' i j ⟧Ty  =
    M.isSetTy _ ⟦ A ⟧Ty ⟦ B ⟧Ty (λ j → ⟦ e j ⟧Ty) (λ j → ⟦ e' j ⟧Ty) i j
  ⟦ UnitTy w ⟧Ty                = MU.UnitTy w
  ⟦ Unit[]Ty w σ i ⟧Ty          = MU.Unit[]Ty w ⟦ σ ⟧Subst i
  ⟦ ⊥Ty w ⟧Ty                   = M⊥.⊥Ty w
  ⟦ ⊥[]Ty w σ i ⟧Ty             = M⊥.⊥[]Ty w ⟦ σ ⟧Subst i
  ⟦ BoolTy w ⟧Ty                = MB.BoolTy w
  ⟦ Bool[]Ty w σ i ⟧Ty          = MB.Bool[]Ty w ⟦ σ ⟧Subst i
  ⟦ NatTy w ⟧Ty                 = MN.NatTy w
  ⟦ Nat[]Ty w σ i ⟧Ty           = MN.Nat[]Ty w ⟦ σ ⟧Subst i
  ⟦ ΣTy w A B ⟧Ty               = MΣ.ΣTy w ⟦ A ⟧Ty ⟦ B ⟧Ty
  ⟦ Σ[]Ty w A B σ i ⟧Ty         = ⟦Σ[]Ty⟧ w A B σ i
  ⟦ IdTy w A a b ⟧Ty          = MI.IdTy w ⟦ A ⟧Ty ⟦ a ⟧Tm ⟦ b ⟧Tm
  ⟦ Id[]Ty w A a b σ i ⟧Ty    = ⟦Id[]Ty⟧ w A a b σ i
  ⟦ EqTy w A a b ⟧Ty          = ME.EqTy w ⟦ A ⟧Ty ⟦ a ⟧Tm ⟦ b ⟧Tm
  ⟦ Eq[]Ty w A a b σ i ⟧Ty    = ⟦Eq[]Ty⟧ w A a b σ i
  ⟦ ΠTy w A B ⟧Ty               = MΠ.ΠTy w ⟦ A ⟧Ty ⟦ B ⟧Ty
  ⟦ Π[]Ty w A B σ i ⟧Ty         = ⟦Π[]Ty⟧ w A B σ i
  ⟦ Π⁻Ty w A B ⟧Ty              = MP.ΠTy w ⟦ A ⟧Ty ⟦ B ⟧Ty
  ⟦ Π⁻[]Ty w A B σ i ⟧Ty        = ⟦Π⁻[]Ty⟧ w A B σ i

  -- | Terms

  ⟦ a [ σ ]Tm ⟧Tm             = ⟦ a ⟧Tm M.[ ⟦ σ ⟧Subst ]Tm
  ⟦ [id]Tm a i ⟧Tm            = M.≡Tm→PathP (M.[id]Tm ⟦ a ⟧Tm) (M.[id]Ty _) i
  ⟦ [][]Tm a σ' σ i ⟧Tm       =
    M.≡Tm→PathP (M.[][]Tm ⟦ a ⟧Tm ⟦ σ' ⟧Subst ⟦ σ ⟧Subst) (M.[][]Ty _ _ _) i
  ⟦ isSetTm a b e e' i j ⟧Tm  =
    M.isSetTm _ _ ⟦ a ⟧Tm ⟦ b ⟧Tm (λ j → ⟦ e j ⟧Tm) (λ j → ⟦ e' j ⟧Tm) i j
  ⟦ q ⟧Tm                     = M.q
  ⟦ q[⁺]Tm σ e i ⟧Tm          = ⟦q[⁺]Tm⟧ σ e i
  ⟦ q[⟨⟩]Tm a e i ⟧Tm         = M.≡Tm→PathP (M.q[⟨⟩]Tm ⟦ a ⟧Tm) (λ i → ⟦ e i ⟧Ty) i
  ⟦ unit {w = w} ⟧Tm                  = MU.unit w
  ⟦ Unitη {w = w} t i ⟧Tm             = MU.Unitη w ⟦ t ⟧Tm i
  ⟦ unit[]Tm {w = w} σ e i ⟧Tm        = M.≡Tm→PathP (MU.unit[]Tm w ⟦ σ ⟧Subst) (λ i → ⟦ e i ⟧Ty) i
  ⟦ q⊥ {w = w} σ ⟧Tm                  = M⊥.q⊥ w ⟦ σ ⟧Subst
  ⟦ q⊥≡q {w = w} σ e i ⟧Tm            = M.≡Tm→PathP (M⊥.q⊥≡q w ⟦ σ ⟧Subst) (λ i → ⟦ e i ⟧Ty) i
  ⟦ ⊥-elim {w = w} A ⟧Tm              = M⊥.⊥-elim w ⟦ A ⟧Ty
  ⟦ ⊥-elim[]Tm {w = w} A σ i ⟧Tm      = ⟦⊥-elim[]Tm⟧ w A σ i
  ⟦ Btrue {w = w} ⟧Tm                 = MB.Btrue w
  ⟦ Bfalse {w = w} ⟧Tm                = MB.Bfalse w
  ⟦ Btrue[]Tm {w = w} σ e i ⟧Tm       = M.≡Tm→PathP (MB.Btrue[]Tm w ⟦ σ ⟧Subst) (λ i → ⟦ e i ⟧Ty) i
  ⟦ Bfalse[]Tm {w = w} σ e i ⟧Tm      = M.≡Tm→PathP (MB.Bfalse[]Tm w ⟦ σ ⟧Subst) (λ i → ⟦ e i ⟧Ty) i
  ⟦ qBool {w = w} σ ⟧Tm               = MB.qBool w ⟦ σ ⟧Subst
  ⟦ qBool≡q {w = w} σ e i ⟧Tm         = M.≡Tm→PathP (MB.qBool≡q w ⟦ σ ⟧Subst) (λ i → ⟦ e i ⟧Ty) i
  ⟦ Bool-elim {w = w} A t f ⟧Tm       = MB.Bool-elim w ⟦ A ⟧Ty (⟦ t ⟧Tm , ⟦ f ⟧Tm)
  ⟦ Bool-elimβ-t {w = w} A t f i ⟧Tm  = MB.Bool-elimβ w ⟦ A ⟧Ty (⟦ t ⟧Tm , ⟦ f ⟧Tm) i .fst
  ⟦ Bool-elimβ-f {w = w} A t f i ⟧Tm  = MB.Bool-elimβ w ⟦ A ⟧Ty (⟦ t ⟧Tm , ⟦ f ⟧Tm) i .snd
  ⟦ Bool-elim[]Tm {w = w} A t f σ et pt ef pf i ⟧Tm = ⟦Bool-elim[]Tm⟧ w A t f σ et pt ef pf i
  ⟦ Nzero {w = w} ⟧Tm                 = MN.Nzero w
  ⟦ Nzero[]Tm {w = w} σ e i ⟧Tm       = M.≡Tm→PathP (MN.Nzero[]Tm w ⟦ σ ⟧Subst) (λ i → ⟦ e i ⟧Ty) i
  ⟦ qNat {w = w} σ ⟧Tm                = MN.qNat w ⟦ σ ⟧Subst
  ⟦ qNat≡q {w = w} σ e i ⟧Tm          = M.≡Tm→PathP (MN.qNat≡q w ⟦ σ ⟧Subst) (λ i → ⟦ e i ⟧Ty) i
  ⟦ Nsuc {w = w} ⟧Tm                  = MN.Nsuc w
  ⟦ Nsuc[]Tm {w = w} σ e i ⟧Tm        = ⟦Nsuc[]Tm⟧ w σ e i
  ⟦ Nat-elim {w = w} A Az As ⟧Tm      = ⟦Nat-elim⟧ w A Az As
  ⟦ Nat-elimβ-z {w = w} A Az As i ⟧Tm = ⟦Nat-elimβ-z⟧ w A Az As i
  ⟦ Nat-elimβ-s {w = w} A Az As n e i ⟧Tm = ⟦Nat-elimβ-s⟧ w A Az As n e i
  ⟦ Nat-elim[]Tm {w = w} A Az As σ ez pz es ps i ⟧Tm = ⟦Nat-elim[]Tm⟧ w A Az As σ ez pz es ps i
  ⟦ lam {w = w} f ⟧Tm                 = MΠ.lam w ⟦ f ⟧Tm
  ⟦ app {w = w} F ⟧Tm                 = MΠ.app w ⟦ F ⟧Tm
  ⟦ Πβ {w = w} f i ⟧Tm                = MΠ.Πβ w ⟦ f ⟧Tm i
  ⟦ Πη {w = w} F i ⟧Tm                = MΠ.Πη w ⟦ F ⟧Tm i
  ⟦ lam[]Tm {w = w} f σ e i ⟧Tm       = ⟦lam[]Tm⟧ w f σ e i
  ⟦ lam⁻ {w = w} f ⟧Tm                = MP.lam w ⟦ f ⟧Tm
  ⟦ app⁻ {w = w} F ⟧Tm                = MP.app w ⟦ F ⟧Tm
  ⟦ Π⁻β {w = w} f i ⟧Tm               = MP.Πβ w ⟦ f ⟧Tm i
  ⟦ lam⁻[]Tm {w = w} f σ e i ⟧Tm      = ⟦lam⁻[]Tm⟧ w f σ e i
  ⟦ app⁻[]Tm {w = w} F σ e pF i ⟧Tm   = ⟦app⁻[]Tm⟧ w F σ e pF i
  ⟦ pair {w = w} a b ⟧Tm              = MΣ.pair w ⟦ a ⟧Tm ⟦ b ⟧Tm
  ⟦ π₁ {w = w} t ⟧Tm                  = MΣ.π₁ w ⟦ t ⟧Tm
  ⟦ π₂ {w = w} t ⟧Tm                  = MΣ.π₂ w ⟦ t ⟧Tm
  ⟦ Σβ₁ {w = w} a b i ⟧Tm             = MΣ.Σβ w ⟦ a ⟧Tm ⟦ b ⟧Tm i .fst
  ⟦ Σβ₂ {w = w} a b i ⟧Tm             = MΣ.Σβ w ⟦ a ⟧Tm ⟦ b ⟧Tm i .snd
  ⟦ Ση {w = w} t i ⟧Tm                = MΣ.Ση w ⟦ t ⟧Tm i
  ⟦ pair[]Tm {w = w} a b σ eb pb e i ⟧Tm = ⟦pair[]Tm⟧ w a b σ eb pb e i
  ⟦ reflId {w = w} a ⟧Tm      = MI.reflId w ⟦ a ⟧Tm
  ⟦ reflId[]Tm {w = w} a σ e i ⟧Tm =
    M.≡Tm→PathP (MI.reflId[]Tm w ⟦ a ⟧Tm ⟦ σ ⟧Subst) (λ i → ⟦ e i ⟧Ty) i
  ⟦ reflId' {w = w} a ⟧Tm     = MI.reflId' w ⟦ a ⟧Tm
  ⟦ reflId≡reflId' {w = w} a e i ⟧Tm =
    M.≡Tm→PathP (MI.reflId≡reflId' w ⟦ a ⟧Tm) (λ i → ⟦ e i ⟧Ty) i
  ⟦ qId {w = w} a σ ⟧Tm       = ⟦qId⟧ w a σ
  ⟦ qId≡q {w = w} a σ e i ⟧Tm = ⟦qId≡q⟧ w a σ e i
  ⟦ Id-elim {w = w} a P d ⟧Tm = ⟦Id-elim⟧ w a P d
  ⟦ Id-elimβ {w = w} a P d i ⟧Tm = ⟦Id-elimβ⟧ w a P d i
  ⟦ Id-elim[]Tm {w = w} a P d σ ed pd i ⟧Tm = ⟦Id-elim[]Tm⟧ w a P d σ ed pd i
  ⟦ reflEq {w = w} a ⟧Tm      = ME.eqIntro w refl
  ⟦ reflect {w = w} e i ⟧Tm   = ME.eqElim w ⟦ e ⟧Tm i
  ⟦ Eqη {w = w} e i ⟧Tm       = Eqη' w ⟦ e ⟧Tm i
  ⟦ reflEq[]Tm {w = w} a σ e i ⟧Tm =
    M.≡Tm→PathP (ME.eqIntro[]Tm w refl ⟦ σ ⟧Subst) (λ i → ⟦ e i ⟧Ty) i

  -- | The helpers

  ⟦⁺⟧ {Γ} {Δ} A σ          = M._⁺ {Γ = ⟦ Γ ⟧Con} {Δ = ⟦ Δ ⟧Con} {A = ⟦ A ⟧Ty} ⟦ σ ⟧Subst
  ⟦⟪⟫⟧ σ a                 = M.⟪_,_⟫ ⟦ σ ⟧Subst ⟦ a ⟧Tm
  ⟦⟪⟫≡⁺∘⟨⟩⟧ σ a            = M.⟪⟫≡⁺∘⟨⟩ ⟦ σ ⟧Subst ⟦ a ⟧Tm
  ⟦⟨⟩∘⟧ {Γ} {Δ} {A} a σ    = M.⟨⟩∘ {Γ = ⟦ Γ ⟧Con} {Δ = ⟦ Δ ⟧Con} {A = ⟦ A ⟧Ty} ⟦ a ⟧Tm ⟦ σ ⟧Subst
  ⟦p⁺∘⟨q⟩≡id⟧ {Γ} {A}      = M.p⁺∘⟨q⟩≡id {Γ = ⟦ Γ ⟧Con} {A = ⟦ A ⟧Ty}
  ⟦∘⁺⟧ {Γ} {Θ} {Δ} {A} σ' σ =
    M.∘⁺ {Γ = ⟦ Γ ⟧Con} {Θ = ⟦ Θ ⟧Con} {Δ = ⟦ Δ ⟧Con} {A = ⟦ A ⟧Ty} ⟦ σ' ⟧Subst ⟦ σ ⟧Subst
  ⟦id⁺⟧ {Γ} {A}            = M.id⁺ {Γ = ⟦ Γ ⟧Con} {A = ⟦ A ⟧Ty}
  ⟦p∘⁺⟧ {Γ} {Δ} {A} σ      = M.p∘⁺ {Γ = ⟦ Γ ⟧Con} {Δ = ⟦ Δ ⟧Con} {A = ⟦ A ⟧Ty} ⟦ σ ⟧Subst
  ⟦q[⁺]Tm⟧ {Γ} {Δ} {A} σ e = q[⁺]M ⟦ Γ ⟧Con ⟦ Δ ⟧Con ⟦ A ⟧Ty ⟦ σ ⟧Subst (λ i → ⟦ e i ⟧Ty)
  ⟦Π[]Ty⟧ {Γ} {Δ} w A B σ    = MΠ.Π[]Ty w {Γ = ⟦ Γ ⟧Con} {Δ = ⟦ Δ ⟧Con} ⟦ A ⟧Ty ⟦ B ⟧Ty ⟦ σ ⟧Subst
  ⟦lam[]Tm⟧ {Γ} {Δ} w {A} {B} f σ e =
    lam[]M w ⟦ Γ ⟧Con ⟦ Δ ⟧Con ⟦ A ⟧Ty ⟦ B ⟧Ty ⟦ f ⟧Tm ⟦ σ ⟧Subst (λ i → ⟦ e i ⟧Ty)
  ⟦Π⁻[]Ty⟧ {Γ} {Δ} w A B σ   = MP.Π[]Ty w {Γ = ⟦ Γ ⟧Con} {Δ = ⟦ Δ ⟧Con} ⟦ A ⟧Ty ⟦ B ⟧Ty ⟦ σ ⟧Subst
  ⟦lam⁻[]Tm⟧ {Γ} {Δ} w {A} {B} f σ e =
    lam⁻[]M w ⟦ Γ ⟧Con ⟦ Δ ⟧Con ⟦ A ⟧Ty ⟦ B ⟧Ty ⟦ f ⟧Tm ⟦ σ ⟧Subst (λ i → ⟦ e i ⟧Ty)
  ⟦app⁻[]Tm⟧ {Γ} {Δ} w {A} {B} F σ {F'} e pF =
    app⁻[]M w ⟦ Γ ⟧Con ⟦ Δ ⟧Con ⟦ A ⟧Ty ⟦ B ⟧Ty ⟦ F ⟧Tm ⟦ σ ⟧Subst ⟦ F' ⟧Tm
            (λ i → ⟦ e i ⟧Ty) (λ i → ⟦ pF i ⟧Tm)
  ⟦Eq[]Ty⟧ {Γ} {Δ} w A a b σ =
    ME.Eq[]Ty w {Γ = ⟦ Γ ⟧Con} {Δ = ⟦ Δ ⟧Con} ⟦ A ⟧Ty ⟦ a ⟧Tm ⟦ b ⟧Tm ⟦ σ ⟧Subst
  ⟦Id[]Ty⟧ {Γ} {Δ} w A a b σ =
    MI.Id[]Ty w {Γ = ⟦ Γ ⟧Con} {Δ = ⟦ Δ ⟧Con} ⟦ A ⟧Ty ⟦ a ⟧Tm ⟦ b ⟧Tm ⟦ σ ⟧Subst
  ⟦qId⟧ {Γ} {Δ} w {A} a σ  = MI.qId w {Γ = ⟦ Γ ⟧Con} {Δ = ⟦ Δ ⟧Con} {A = ⟦ A ⟧Ty} ⟦ a ⟧Tm ⟦ σ ⟧Subst
  ⟦qId≡q⟧ {Γ} {Δ} w {A} a σ e =
    qId≡qM w ⟦ Γ ⟧Con ⟦ Δ ⟧Con ⟦ A ⟧Ty ⟦ a ⟧Tm ⟦ σ ⟧Subst (λ i → ⟦ e i ⟧Ty)
  ⟦Id-elim⟧ {Γ} w {A} a P d  = MI.Id-elim w {⟦ Γ ⟧Con} {⟦ A ⟧Ty} ⟦ a ⟧Tm ⟦ P ⟧Ty ⟦ d ⟧Tm
  ⟦Id-elimβ⟧ {Γ} w {A} a P d = MI.Id-elimβ w {⟦ Γ ⟧Con} {⟦ A ⟧Ty} ⟦ a ⟧Tm ⟦ P ⟧Ty ⟦ d ⟧Tm
  ⟦Id-elim[]Tm⟧ {Γ} {Δ} w {A} a P d σ {d'} ed pd =
    MI.Id-elim[]Tm w {⟦ Γ ⟧Con} {⟦ Δ ⟧Con} {⟦ A ⟧Ty} ⟦ a ⟧Tm ⟦ P ⟧Ty ⟦ d ⟧Tm ⟦ σ ⟧Subst {⟦ d' ⟧Tm}
                  ((λ i → ⟦ ed i ⟧Ty) , (λ i → ⟦ pd i ⟧Tm))
  ⟦Σ[]Ty⟧ {Γ} {Δ} w A B σ    = MΣ.Σ[]Ty w {Γ = ⟦ Γ ⟧Con} {Δ = ⟦ Δ ⟧Con} ⟦ A ⟧Ty ⟦ B ⟧Ty ⟦ σ ⟧Subst
  ⟦pair[]Tm⟧ {Γ} {Δ} w {A} {B} a b σ {b'} eb pb e =
    pair[]M w ⟦ Γ ⟧Con ⟦ Δ ⟧Con ⟦ A ⟧Ty ⟦ B ⟧Ty ⟦ a ⟧Tm ⟦ b ⟧Tm ⟦ σ ⟧Subst ⟦ b' ⟧Tm
            (λ i → ⟦ eb i ⟧Ty) (λ i → ⟦ pb i ⟧Tm) (λ i → ⟦ e i ⟧Ty)
  ⟦⊥-elim[]Tm⟧ {Γ} {Δ} w A σ = M⊥.⊥-elim[]Tm w {⟦ Γ ⟧Con} {⟦ Δ ⟧Con} ⟦ A ⟧Ty ⟦ σ ⟧Subst
  ⟦Nsuc[]Tm⟧ {Δ} {Γ} w σ e   = Nsuc[]M w ⟦ Γ ⟧Con ⟦ Δ ⟧Con ⟦ σ ⟧Subst (λ i → ⟦ e i ⟧Ty)
  ⟦Nat-elim⟧ {Γ} w A Az As    = MN.Nat-elim w {⟦ Γ ⟧Con} ⟦ A ⟧Ty ⟦ Az ⟧Tm ⟦ As ⟧Tm
  ⟦Nat-elimβ-z⟧ {Γ} w A Az As = MN.Nat-elimβ-z w {⟦ Γ ⟧Con} ⟦ A ⟧Ty ⟦ Az ⟧Tm ⟦ As ⟧Tm
  ⟦Nat-elimβ-s⟧ {Γ} w A Az As n e =
    Nat-elimβ-sM w ⟦ Γ ⟧Con ⟦ A ⟧Ty ⟦ Az ⟧Tm ⟦ As ⟧Tm ⟦ n ⟧Tm (λ i → ⟦ e i ⟧Ty)
  ⟦Nat-elim[]Tm⟧ {Γ} {Δ} w A Az As σ {Az'} ez pz {As'} es ps =
    MN.Nat-elim[]Tm w {⟦ Γ ⟧Con} {⟦ Δ ⟧Con} ⟦ A ⟧Ty ⟦ Az ⟧Tm ⟦ As ⟧Tm ⟦ σ ⟧Subst
                   {⟦ Az' ⟧Tm} ((λ i → ⟦ ez i ⟧Ty) , (λ i → ⟦ pz i ⟧Tm))
                   {⟦ As' ⟧Tm} ((λ i → ⟦ es i ⟧Ty) , (λ i → ⟦ ps i ⟧Tm))
  ⟦Bool-elim[]Tm⟧ {Γ} {Δ} w A t f σ {t'} {f'} et pt ef pf =
    MB.Bool-elim[]Tm w {⟦ Γ ⟧Con} {⟦ Δ ⟧Con} ⟦ A ⟧Ty (⟦ t ⟧Tm , ⟦ f ⟧Tm) ⟦ σ ⟧Subst
                 {⟦ t' ⟧Tm , ⟦ f' ⟧Tm}
                 ((λ i → ⟦ et i ⟧Ty) , (λ i → ⟦ pt i ⟧Tm)) ((λ i → ⟦ ef i ⟧Ty) , (λ i → ⟦ pf i ⟧Tm))


  -- | The interpretation is a morphism of CwFs and it preserves everything on the nose
  open Functor
  open CwFMorphism

  ⟦⟧-functor : Functor SynCat C
  ⟦⟧-functor .F-ob      = ⟦_⟧Con
  ⟦⟧-functor .F-hom     = ⟦_⟧Subst
  ⟦⟧-functor .F-id      = refl
  ⟦⟧-functor .F-seq _ _ = refl

  ⟦⟧-morphism : CwFMorphism SynCat C SynCwF M
  ⟦⟧-morphism .ctxMorph        = ⟦⟧-functor
  ⟦⟧-morphism .tyMorph         = ⟦_⟧Ty
  ⟦⟧-morphism .tmMorph         = ⟦_⟧Tm
  ⟦⟧-morphism .preserves⟨⟩     = refl
  ⟦⟧-morphism .preserves[]Ty _ = refl
  ⟦⟧-morphism .preserves[]Tm _ = refl
  ⟦⟧-morphism .preserves▹ _ _  = refl
  ⟦⟧-morphism .preservesp      = refl
  ⟦⟧-morphism .preservesq      = M.≡Tm→PathP M.reflTm _

  -- ... and of the type formers
  ⟦⟧-Π : (w : has Π-types) → Π-Morphism ⟦⟧-morphism (SynΠ w) (str Π-types w)
  ⟦⟧-Π w .Π-Morphism.preservesΠTy A B pB        = cong (MΠ.ΠTy w ⟦ A ⟧Ty) pB
  ⟦⟧-Π w .Π-Morphism.preserves-lam {A = A} f pB pf =
    cong (MΠ.ΠTy w ⟦ A ⟧Ty) pB , (λ i → MΠ.lam w (pf i))

  ⟦⟧-Π⁻ : (w : has Π-types-without-η)
        → ΠWithoutEta-Morphism ⟦⟧-morphism (SynΠ⁻ w) (str Π-types-without-η w)
  ⟦⟧-Π⁻ w .ΠWithoutEta-Morphism.preservesΠTy A B pB = cong (MP.ΠTy w ⟦ A ⟧Ty) pB
  ⟦⟧-Π⁻ w .ΠWithoutEta-Morphism.preserves-lam {A = A} f pB pf =
    cong (MP.ΠTy w ⟦ A ⟧Ty) pB , (λ i → MP.lam w (pf i))
  ⟦⟧-Π⁻ w .ΠWithoutEta-Morphism.preserves-app {A = A} t pB pt i =
    MP.app w (M.≡Tm→PathP pt (cong (MP.ΠTy w ⟦ A ⟧Ty) pB) i)

  ⟦⟧-Σ : (w : has Σ-types) → Σ-Morphism ⟦⟧-morphism (SynΣ w) (str Σ-types w)
  ⟦⟧-Σ w .Σ-Morphism.preservesΣTy A B pB = cong (MΣ.ΣTy w ⟦ A ⟧Ty) pB
  ⟦⟧-Σ w .Σ-Morphism.preserves-pair {A = A} a b pB pb =
      cong (MΣ.ΣTy w ⟦ A ⟧Ty) pB
    , (λ i → MΣ.pair w {B = pB i} ⟦ a ⟧Tm (M.≡Tm→PathP pb (λ i → pB i M.[ M.⟨ ⟦ a ⟧Tm ⟩ ]Ty) i))

  private
    -- In the preservation laws for the eliminators the path of contexts is
    -- refl ∙ cong (G M.▹_) e for a path e from a type to itself
    ▹loop : {G : C.ob} {T : M.Ty G} (e : T ≡ T) → refl ≡ refl ∙ cong (G M.▹_) e
    ▹loop {G} e = rUnit refl ∙ cong (λ e → refl ∙ cong (G M.▹_) e) (M.isSetTy _ _ _ refl e)

  ⟦⟧-⊥ : (w : has ⊥-type) → ⊥-Morphism ⟦⟧-morphism (Syn⊥ w) (str ⊥-type w)
  ⟦⟧-⊥ w .⊥-Morphism.preserves⊥Ty = refl
  ⟦⟧-⊥ w .⊥-Morphism.preserves-⊥-elim {Γ} A e {A'} =
    J (λ d _ → (pA : PathP (λ i → M.Ty (d i)) ⟦ A ⟧Ty A')
             → PathP (λ i → M.Tm (d i) (pA i)) (M⊥.⊥-elim w ⟦ A ⟧Ty) (M⊥.⊥-elim w A'))
      (λ pA i → M⊥.⊥-elim w (pA i))
      (▹loop e)

  ⟦⟧-Unit : (w : has Unit-type) → Unit-Morphism ⟦⟧-morphism (SynUnit w) (str Unit-type w)
  ⟦⟧-Unit w .Unit-Morphism.preservesUnitTy = refl

  ⟦⟧-Bool : (w : has Bool-type) → Bool-Morphism ⟦⟧-morphism (SynBool w) (str Bool-type w)
  ⟦⟧-Bool w .Bool-Morphism.preservesBoolTy  = refl
  ⟦⟧-Bool w .Bool-Morphism.preserves-Btrue  = M.reflTm
  ⟦⟧-Bool w .Bool-Morphism.preserves-Bfalse = M.reflTm
  ⟦⟧-Bool w .Bool-Morphism.preserves-Bool-elim {Γ} A tf e {A'} pA {tf'} =
    J (λ d _ → (pA : PathP (λ i → M.Ty (d i)) ⟦ A ⟧Ty A')
             → ⟦ tf .fst ⟧Tm M.≡Tm tf' .fst
             → ⟦ tf .snd ⟧Tm M.≡Tm tf' .snd
             → PathP (λ i → M.Tm (d i) (pA i))
                     (MB.Bool-elim w ⟦ A ⟧Ty (⟦ tf .fst ⟧Tm , ⟦ tf .snd ⟧Tm))
                     (MB.Bool-elim w A' tf'))
      (λ pA pt pf i → MB.Bool-elim w (pA i)
                        ( M.≡Tm→PathP pt (λ i → pA i M.[ M.⟨ MB.Btrue w ⟩ ]Ty) i
                        , M.≡Tm→PathP pf (λ i → pA i M.[ M.⟨ MB.Bfalse w ⟩ ]Ty) i))
      (▹loop e) pA

  private
    Nat-elim-pres : (w : has Nat-type) {G : C.ob} (A : M.Ty (G M.▹ MN.NatTy w))
                    (Az : M.Tm G (A M.[ M.⟨ MN.Nzero w ⟩ ]Ty))
                    (As : M.Tm (G M.▹ MN.NatTy w M.▹ A) (A M.[ MN.sucσ w ]Ty))
                    (d : G M.▹ MN.NatTy w ≡ G M.▹ MN.NatTy w) (hd : refl ≡ d)
                    (A' : M.Ty (G M.▹ MN.NatTy w)) (pA : PathP (λ i → M.Ty (d i)) A A')
                    (D : G M.▹ MN.NatTy w M.▹ A ≡ G M.▹ MN.NatTy w M.▹ A')
                    (hD : (λ i → d i M.▹ pA i) ≡ D)
                    {Az' : M.Tm G (A' M.[ M.⟨ MN.Nzero w ⟩ ]Ty)}
                  → Az M.≡Tm Az'
                  → {As' : M.Tm (G M.▹ MN.NatTy w M.▹ A') (A' M.[ MN.sucσ w ]Ty)}
                    (es : PathP (λ i → M.Ty (D i)) (A M.[ MN.sucσ w ]Ty) (A' M.[ MN.sucσ w ]Ty))
                    (ps : PathP (λ i → M.Tm (D i) (es i)) As As')
                  → PathP (λ i → M.Tm (d i) (pA i))
                          (MN.Nat-elim w A Az As) (MN.Nat-elim w A' Az' As')
    Nat-elim-pres w A Az As =
      J> (J> (J> λ pz es ps →
        cong₂ (MN.Nat-elim w A) (M.≡Tm→≡ pz) (M.≡Tm→≡ (es , ps))))

  ⟦⟧-Nat : (w : has Nat-type) → Nat-Morphism ⟦⟧-morphism (SynNat w) (str Nat-type w)
  ⟦⟧-Nat w .Nat-Morphism.preservesNatTy  = refl
  ⟦⟧-Nat w .Nat-Morphism.preserves-Nzero = M.reflTm
  ⟦⟧-Nat w .Nat-Morphism.preserves-Nsuc {Γ} e =
    J (λ d _ → (es : PathP (λ i → M.Ty (d i)) (MN.NatTy w M.[ M.p ]Ty) (MN.NatTy w M.[ M.p ]Ty))
             → PathP (λ i → M.Tm (d i) (es i)) (MN.Nsuc w) (MN.Nsuc w))
      (λ es → M.≡Tm→PathP M.reflTm es)
      (▹loop e)
  ⟦⟧-Nat w .Nat-Morphism.preserves-Nat-elim {Γ} A Az As e {A'} pA pz es ps =
    Nat-elim-pres w ⟦ A ⟧Ty ⟦ Az ⟧Tm ⟦ As ⟧Tm _ (▹loop e) A' pA _ (lUnit _) pz es ps

  ⟦⟧-Eq : (w : has Eq-types) → Eq-Morphism ⟦⟧-morphism (SynEq w) (str Eq-types w)
  ⟦⟧-Eq w .Eq-Morphism.preservesEqTy A a b = refl
  ⟦⟧-Eq w .Eq-Morphism.preserves-eqIntro {A = A} {a} {b} e =
          CwFMorphism.tmMorph≡Tm ⟦⟧-morphism (eqIntroS≡ w e)
    M.∙Tm ( (λ i → ME.EqTy w ⟦ A ⟧Ty ⟦ a ⟧Tm ⟦ e i ⟧Tm)
          , (λ i → ME.eqIntro w (λ j → ⟦ e (i ∧ j) ⟧Tm)))

  private
    -- the path of contexts in the preservation law for the eliminator of
    -- identity types is refl ∙ _, over a loop of types
    Id-elim-pres : (w : has Id-types) {G : C.ob} {A : M.Ty G} (a : M.Tm G A)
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

  ⟦⟧-Id : (w : has Id-types) → Id-Morphism ⟦⟧-morphism (SynId w) (str Id-types w)
  ⟦⟧-Id w .Id-Morphism.preservesIdTy A a b = refl
  ⟦⟧-Id w .Id-Morphism.preserves-reflId a  = M.reflTm
  ⟦⟧-Id w .Id-Morphism.preserves-Id-elim a P d e {P'} pP pd =
    Id-elim-pres w ⟦ a ⟧Tm ⟦ P ⟧Ty ⟦ d ⟧Tm e (M.isSetTy _ _ _ refl e) _ (lUnit _) P' pP pd

  -- | The interpretation, as a morphism of models

  ⟦⟧-model : Model-Morphism fs Syn N
  ⟦⟧-model .Model-Morphism.cwfMor        = ⟦⟧-morphism
  ⟦⟧-model .Model-Morphism.mor Π-types   = ⟦⟧-Π
  ⟦⟧-model .Model-Morphism.mor Σ-types   = ⟦⟧-Σ
  ⟦⟧-model .Model-Morphism.mor ⊥-type    = ⟦⟧-⊥
  ⟦⟧-model .Model-Morphism.mor Unit-type = ⟦⟧-Unit
  ⟦⟧-model .Model-Morphism.mor Bool-type = ⟦⟧-Bool
  ⟦⟧-model .Model-Morphism.mor Nat-type  = ⟦⟧-Nat
  ⟦⟧-model .Model-Morphism.mor Eq-types  = ⟦⟧-Eq
  ⟦⟧-model .Model-Morphism.mor Id-types  = ⟦⟧-Id
  ⟦⟧-model .Model-Morphism.mor Π-types-without-η = ⟦⟧-Π⁻
