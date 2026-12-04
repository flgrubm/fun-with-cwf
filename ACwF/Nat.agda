module ACwF.Nat where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (cwf : Algebraic.CwF C ℓTy ℓTm) where

  open Algebraic C
  open CwF cwf
  open Category C using (_∘_ ; ⋆Assoc ; ⋆IdL ; ⋆IdR)

  private variable
    Δ Γ : Ctx

  record Nat-Structure : Type (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy ℓTm))) where

    no-eta-equality

    field
      NatTy : Ty Γ

      Nat[]Ty : (σ : Δ ⟶ Γ) → NatTy [ σ ]Ty ≡ NatTy

      Nzero : Tm Γ NatTy

      Nzero[]Tm : (σ : Δ ⟶ Γ) → PathP (λ i → Tm Δ (Nat[]Ty σ i)) (Nzero [ σ ]Tm) Nzero

    -- The variable, retyped for weakening into Δ ▹ NatTy (Forded)
    field
      qNat : (σ : Δ ⟶ Γ) → Tm (Δ ▹ NatTy) (NatTy [ σ ∘ p ]Ty)

      qNat≡q : (σ : Δ ⟶ Γ) (e : NatTy [ σ ∘ p ]Ty ≡ NatTy [ p ]Ty)
           → PathP (λ i → Tm (Δ ▹ NatTy) (e i)) (qNat σ) q

    -- Weakening into Δ ▹ NatTy
    _⁺Nat : (σ : Δ ⟶ Γ) → Δ ▹ NatTy ⟶ Γ ▹ NatTy
    σ ⁺Nat = ⟪ σ ∘ p , qNat σ ⟫

    field
      -- The successor of the last variable
      Nsuc : Tm (Γ ▹ NatTy) (NatTy [ p ]Ty)

      Nsuc[]Tm : (σ : Δ ⟶ Γ)
                 (e : NatTy [ p ]Ty [ σ ⁺Nat ]Ty ≡ NatTy [ p ]Ty)
               → PathP (λ i → Tm (Δ ▹ NatTy) (e i)) (Nsuc [ σ ⁺Nat ]Tm) Nsuc

    -- the substitution (γ , n) ↦ (γ , suc n)
    suc⁺ : Γ ▹ NatTy ⟶ Γ ▹ NatTy
    suc⁺ = ⟪ p , Nsuc ⟫

    -- to go from `A n` to `A (suc n)`
    sucσ : {A : Ty (Γ ▹ NatTy)} → Γ ▹ NatTy ▹ A ⟶ Γ ▹ NatTy
    sucσ = suc⁺ ∘ p

    field
      Nat-elim : (A : Ty (Γ ▹ NatTy))
                 (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                 (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
               → Tm (Γ ▹ NatTy) A

      Nat-elimβ-z : (A : Ty (Γ ▹ NatTy))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                  → Nat-elim A Az As [ ⟨ Nzero ⟩ ]Tm ≡ Az

      Nat-elimβ-s : (A : Ty (Γ ▹ NatTy))
                    (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                    (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                    (n : Tm Γ NatTy)
                    (e : A [ sucσ ]Ty [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Ty ≡ A [ suc⁺ ∘ ⟨ n ⟩ ]Ty)
                  → PathP (λ i → Tm Γ (e i))
                          (As [ ⟪ ⟨ n ⟩ , Nat-elim A Az As [ ⟨ n ⟩ ]Tm ⟫ ]Tm)
                          (Nat-elim A Az As [ suc⁺ ∘ ⟨ n ⟩ ]Tm)

      Nat-elim[]Tm : (A : Ty (Γ ▹ NatTy))
                     (Az : Tm Γ (A [ ⟨ Nzero ⟩ ]Ty))
                     (As : Tm (Γ ▹ NatTy ▹ A) (A [ sucσ ]Ty))
                     (σ : Δ ⟶ Γ)
                     -- the zero case
                     {Az' : Tm Δ (A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)}
                     (ez : A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty)
                     (pz : PathP (λ i → Tm Δ (ez i)) (Az [ σ ]Tm) Az')
                     -- the successor case
                     {As' : Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (A [ σ ⁺Nat ]Ty [ sucσ ]Ty)}
                     (es : A [ sucσ ]Ty [ (σ ⁺Nat) ⁺ ]Ty ≡ A [ σ ⁺Nat ]Ty [ sucσ ]Ty)
                     (ps : PathP (λ i → Tm (Δ ▹ NatTy ▹ A [ σ ⁺Nat ]Ty) (es i))
                                 (As [ (σ ⁺Nat) ⁺ ]Tm) As')
                   → Nat-elim A Az As [ σ ⁺Nat ]Tm ≡ Nat-elim (A [ σ ⁺Nat ]Ty) Az' As'

    -- | Derived: how the types of the cases change under `σ ⁺Nat`.  These can
    -- be passed as `ez` and `es` to `Nat-elim[]Tm`.

    private
      -- any path NatTy [ σ ∘ p ] ≡ NatTy [ p ], for `qNat≡q`
      qNatPath : (σ : Δ ⟶ Γ) → NatTy [ σ ∘ p ]Ty ≡ NatTy [ p ]Ty
      qNatPath σ = Nat[]Ty (σ ∘ p) ∙ sym (Nat[]Ty p)

      -- `q [ σ ⁺Nat ]Tm` is `q`
      q[⁺Nat] : (σ : Δ ⟶ Γ)
              → PathP (λ i → Tm (Δ ▹ NatTy) (([p][⟪⟫]Ty (σ ∘ p) (qNat σ) ∙ qNatPath σ) i))
                      (q [ σ ⁺Nat ]Tm) q
      q[⁺Nat] σ = q⟪⟫ (σ ∘ p) (qNat σ) ∙Tm qNat≡q σ (qNatPath σ)

      p∘⁺Nat : (σ : Δ ⟶ Γ) → p ∘ σ ⁺Nat ≡ σ ∘ p
      p∘⁺Nat σ = p⟪⟫ (σ ∘ p) (qNat σ)

    ⟨Nzero⟩∘ : (σ : Δ ⟶ Γ) → ⟨ Nzero ⟩ ∘ σ ≡ σ ⁺Nat ∘ ⟨ Nzero ⟩
    ⟨Nzero⟩∘ σ = ⟪⟫-ext (lhs ∙ sym rhs) _
      ( [][]Tm q σ ⟨ Nzero ⟩
      ∙Tm congP (λ _ t → t [ σ ]Tm) (q[⟨⟩]Tm Nzero)
      ∙Tm Nzero[]Tm σ
      ∙Tm symP (q[⟨⟩]Tm Nzero)
      ∙Tm symP (congP (λ _ t → t [ ⟨ Nzero ⟩ ]Tm) (q[⁺Nat] σ))
      ∙Tm symP ([][]Tm q ⟨ Nzero ⟩ (σ ⁺Nat)))
      where
        lhs : p ∘ (⟨ Nzero ⟩ ∘ σ) ≡ σ
        lhs = ⋆Assoc σ ⟨ Nzero ⟩ p ∙ cong (_∘ σ) (p∘⟨⟩≡id Nzero) ∙ ⋆IdR σ

        rhs : p ∘ (σ ⁺Nat ∘ ⟨ Nzero ⟩) ≡ σ
        rhs = ⋆Assoc ⟨ Nzero ⟩ (σ ⁺Nat) p
            ∙ cong (_∘ ⟨ Nzero ⟩) (p∘⁺Nat σ)
            ∙ sym (⋆Assoc ⟨ Nzero ⟩ p σ)
            ∙ cong (σ ∘_) (p∘⟨⟩≡id Nzero)
            ∙ ⋆IdL σ

    suc⁺∘ : (σ : Δ ⟶ Γ) → suc⁺ ∘ σ ⁺Nat ≡ σ ⁺Nat ∘ suc⁺
    suc⁺∘ σ = ⟪⟫-ext (lhs ∙ sym rhs) _
      ( [][]Tm q (σ ⁺Nat) suc⁺
      ∙Tm congP (λ _ t → t [ σ ⁺Nat ]Tm) (q⟪⟫ p Nsuc)
      ∙Tm Nsuc[]Tm σ (cong (_[ σ ⁺Nat ]Ty) (Nat[]Ty p) ∙ Nat[]Ty (σ ⁺Nat) ∙ sym (Nat[]Ty p))
      ∙Tm symP (q⟪⟫ p Nsuc)
      ∙Tm symP (congP (λ _ t → t [ suc⁺ ]Tm) (q[⁺Nat] σ))
      ∙Tm symP ([][]Tm q suc⁺ (σ ⁺Nat)))
      where
        lhs : p ∘ (suc⁺ ∘ σ ⁺Nat) ≡ σ ∘ p
        lhs = ⋆Assoc (σ ⁺Nat) suc⁺ p ∙ cong (_∘ σ ⁺Nat) (p⟪⟫ p Nsuc) ∙ p∘⁺Nat σ

        rhs : p ∘ (σ ⁺Nat ∘ suc⁺) ≡ σ ∘ p
        rhs = ⋆Assoc suc⁺ (σ ⁺Nat) p
            ∙ cong (_∘ suc⁺) (p∘⁺Nat σ)
            ∙ sym (⋆Assoc suc⁺ p σ)
            ∙ cong (σ ∘_) (p⟪⟫ p Nsuc)

    [⟨Nzero⟩][]Ty : (A : Ty (Γ ▹ NatTy)) (σ : Δ ⟶ Γ)
                  → A [ ⟨ Nzero ⟩ ]Ty [ σ ]Ty ≡ A [ σ ⁺Nat ]Ty [ ⟨ Nzero ⟩ ]Ty
    [⟨Nzero⟩][]Ty A σ =
      sym ([][]Ty A σ ⟨ Nzero ⟩) ∙ cong (A [_]Ty) (⟨Nzero⟩∘ σ) ∙ [][]Ty A ⟨ Nzero ⟩ (σ ⁺Nat)

    [sucσ][]Ty : (A : Ty (Γ ▹ NatTy)) (σ : Δ ⟶ Γ)
               → A [ sucσ ]Ty [ (σ ⁺Nat) ⁺ ]Ty ≡ A [ σ ⁺Nat ]Ty [ sucσ ]Ty
    [sucσ][]Ty A σ =
      sym ([][]Ty A ((σ ⁺Nat) ⁺) sucσ) ∙ cong (A [_]Ty) sucσ∘ ∙ [][]Ty A sucσ (σ ⁺Nat)
      where
        sucσ∘ : sucσ {A = A} ∘ (σ ⁺Nat) ⁺ ≡ σ ⁺Nat ∘ sucσ {A = A [ σ ⁺Nat ]Ty}
        sucσ∘ = sym (⋆Assoc ((σ ⁺Nat) ⁺) (p {A = A}) suc⁺)
              ∙ cong (suc⁺ ∘_) (p∘⁺ {A = A} (σ ⁺Nat))
              ∙ ⋆Assoc (p {A = A [ σ ⁺Nat ]Ty}) (σ ⁺Nat) suc⁺
              ∙ cong (_∘ p {A = A [ σ ⁺Nat ]Ty}) (suc⁺∘ σ)
              ∙ sym (⋆Assoc (p {A = A [ σ ⁺Nat ]Ty}) suc⁺ (σ ⁺Nat))
