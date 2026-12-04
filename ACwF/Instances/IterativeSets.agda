{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.IterativeSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Data.Nat using (ℕ ; zero ; suc)

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Sigma
open import ACwF.Pi
open import ACwF.Eq
open import ACwF.Nat
open import ACwF.Unit
open import ACwF.Bool
open import ACwF.Empty

open import Cubical.Data.IterativeSets.Base renaming (V⁰ to V ; El⁰ to El ; isSetEl⁰ to isSetEl)
open import Utils.VCat
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Identity
open import Cubical.Data.IterativeSets.Nat
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Bool

open Category hiding (_∘_)

module _ {ℓ : Level} where

  open Algebraic
  open CwF
  open Iso

  VCwF : CwF (VCat _) (ℓ-suc ℓ) ℓ
  VCwF .⟨⟩                 = unit⁰ , λ _ → (λ _ → lift tt) , λ _ _ _ → lift tt
  VCwF .Ty Γ               = El Γ → V {ℓ}
  VCwF .isSetTy Γ          = isSet→ isSetV⁰
  VCwF ._[_]Ty A σ x       = A (σ x)
  VCwF .[id]Ty _           = refl
  VCwF .[][]Ty _ _ _       = refl
  VCwF .Tm Γ A             = (x : El Γ) → El (A x)
  VCwF .isSetTm Γ A        = isSetΠ (λ _ → isSetEl _)
  VCwF ._[_]Tm a σ x       = a (σ x)
  VCwF .[id]Tm _           = refl
  VCwF .[][]Tm _ _ _       = refl
  VCwF ._▹_                = Σ⁰
  VCwF .p                  = fst
  VCwF .q                  = snd
  VCwF ._⁺ σ (x , _) .fst  = σ x
  VCwF ._⁺ _ (_ , y) .snd  = y
  VCwF .⟨_⟩ _ x .fst       = x
  VCwF .⟨_⟩ a x .snd       = a x
  VCwF .⟨⟩∘ a σ            = refl
  VCwF .p⁺∘⟨q⟩≡id          = refl
  VCwF .∘⁺ σ' σ            = refl
  VCwF .id⁺                = refl
  VCwF .p∘⁺ σ              = refl
  VCwF .[p][⁺]Ty B σ       = refl
  VCwF .q[⁺]Tm σ           = refl
  VCwF .p∘⟨⟩≡id a          = refl
  VCwF .[p][⟨⟩]Ty B a      = refl
  VCwF .q[⟨⟩]Tm a          = refl
  VCwF .⟪_,_⟫ σ a x        = σ x , a x
  VCwF .p⟪⟫ σ a            = refl
  VCwF .[p][⟪⟫]Ty σ a      = refl
  VCwF .q⟪⟫ σ a            = refl
  VCwF .⟪⟫∘ σ' σ a pa' i x = σ (σ' x) , pa' (~ i) x
  VCwF .⟪p,q⟫ A            = refl

module _ {ℓHom : Level} where

  open Algebraic
  open CwF {ℓHom = ℓHom} VCwF

  open Σ-Structure

  V-Σ-Structure : Σ-Structure {ℓHom = ℓHom} VCwF
  V-Σ-Structure .ΣTy A B x              = Σ⁰ (A x) (λ y → B (x , y))
  V-Σ-Structure .Σ[]Ty A B σ            = refl
  V-Σ-Structure .ΣTmIso A B             = Σ-Π-Iso
  V-Σ-Structure .[⟨⟩][]Ty A B a σ       = refl
  V-Σ-Structure .pair[]Tm _ _ _ _ σ pb' = funExt λ x → ΣPathP (refl , funExt⁻ pb' x)

module _ {ℓHom : Level} where

  open Algebraic
  open CwF {ℓHom = ℓHom} VCwF

  open Π-Structure

  V-Π-Structure : Π-Structure {ℓHom = ℓHom} VCwF
  V-Π-Structure .ΠTy {Γ = Γ} A B x = Π⁰ (A x) λ y → B (x , y)
  V-Π-Structure .Π[]Ty _ _ _       = refl
  V-Π-Structure .ΠTmIso _ _        = invIso curryIso
  V-Π-Structure .lam[]Tm _ _ _ _   = refl

module _ {ℓHom : Level} where

  open Algebraic
  open CwF {ℓHom = ℓHom} VCwF

  open Eq-Structure

  V-Eq-Structure : Eq-Structure {ℓHom = ℓHom} VCwF
  V-Eq-Structure .EqTy A a b x           = Id⁰ (A x) (a x) (b x)
  V-Eq-Structure .Eq[]Ty _ _ _ _         = refl
  V-Eq-Structure .EqTmIso _ _ _          = funExtIso
  V-Eq-Structure .Eq[]TmIsoInv _ _ _ _ _ = refl

  V-⊥-Structure : ⊥-Structure {ℓHom = ℓHom} VCwF
  V-⊥-Structure .⊥-Structure.⊥Ty _     = empty⁰
  V-⊥-Structure .⊥-Structure.⊥[]Ty _   = refl
  V-⊥-Structure .⊥-Structure.⊥-elim A (_ , lift ())
  V-⊥-Structure .⊥-Structure.⊥-elim[]Tm A σ pA i (_ , lift ())

  V-Unit-Structure : Unit-Structure {ℓHom = ℓHom} VCwF
  V-Unit-Structure .Unit-Structure.UnitTy _               = unit⁰
  V-Unit-Structure .Unit-Structure.Unit[]Ty _             = refl
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.fun _   = tt
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.inv _ _ = tt*
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.sec tt  = refl
  V-Unit-Structure .Unit-Structure.UnitTmIso .Iso.ret _   = funExt (λ _ → refl)
  V-Unit-Structure .Unit-Structure.unit[]Tm σ             = refl

  private
    V-Bool-elim : ∀ {Γ} A
      → Tm Γ (A [ ⟨ (λ _ → true*) ⟩ ]Ty) × Tm Γ (A [ ⟨ (λ _ → false*) ⟩ ]Ty)
      → Tm (Γ ▹ (λ _ → bool⁰)) A
    V-Bool-elim _ (_ , af) (x , lift false) = af x
    V-Bool-elim _ (at , _) (x , lift true)  = at x

    V-Bool-elimβ : ∀ {Γ} A tf
      → (V-Bool-elim {Γ} A tf [ ⟨ (λ _ → true*) ⟩ ]Tm , V-Bool-elim A tf [ ⟨ (λ _ → false*) ⟩ ]Tm) ≡ tf
    V-Bool-elimβ _ _ = refl

  V-Bool-Structure : Bool-Structure {ℓHom = ℓHom} VCwF
  V-Bool-Structure .Bool-Structure.BoolTy _      = bool⁰
  V-Bool-Structure .Bool-Structure.Bool[]Ty _    = refl
  V-Bool-Structure .Bool-Structure.Btrue _       = true*
  V-Bool-Structure .Bool-Structure.Bfalse _      = false*
  V-Bool-Structure .Bool-Structure.Btrue[]Tm _   = refl
  V-Bool-Structure .Bool-Structure.Bfalse[]Tm _  = refl
  V-Bool-Structure .Bool-Structure.Bool-elim     = V-Bool-elim
  V-Bool-Structure .Bool-Structure.Bool-elimβ    = V-Bool-elimβ
  V-Bool-Structure .Bool-Structure.Bool-elim[]Tm _ _ _ pA _ pt _ _  i (x , lift true)  =
    reindex {e' = λ j → pA j [ ⟨ (λ _ → true*) ⟩ ]Ty} pt i x
  V-Bool-Structure .Bool-Structure.Bool-elim[]Tm _ _ _ pA _ _  _ pf i (x , lift false) =
    reindex {e' = λ j → pA j [ ⟨ (λ _ → false*) ⟩ ]Ty} pf i x

  -- ℕ⁰ behind an opaque wrapper, used only through an iso with ℕ, so that
  -- its implementation never unfolds during type checking.
  -- TODO: investigate why implementation of ℕ⁰ is slow
  opaque
    ℕV : V {ℓHom}
    ℕV = ℕ⁰

    ℕVIso : Iso (El ℕV) ℕ
    ℕVIso = iso lower lift (λ _ → refl) (λ _ → refl)

  -- This code can be substantially simplified if we didn't have NV. Unfortunately the short version is too slow
  private
    NV : ∀ {Γ} → Ty Γ
    NV _ = ℕV

    -- codes form a set, so a dependent path in `El` can be moved onto any
    -- other path of codes with the same endpoints
    reElV : {X Y : V {ℓHom}} {p q : X ≡ Y} {x : El X} {y : El Y}
          → PathP (λ i → El (p i)) x y → PathP (λ i → El (q i)) x y
    reElV {p = p} {q} {x} {y} = subst (λ r → PathP (λ i → El (r i)) x y) (isSetV⁰ _ _ p q)

    infixr 30 _∙ElV_
    _∙ElV_ : {X Y Z : V {ℓHom}} {p : X ≡ Y} {q : Y ≡ Z} {x : El X} {y : El Y} {z : El Z}
           → PathP (λ i → El (p i)) x y → PathP (λ i → El (q i)) y z
           → PathP (λ i → El ((p ∙ q) i)) x z
    _∙ElV_ = compPathP' {B = El}

    -- the eliminator, by recursion on ℕ at `inv k`
    module _ {Γ} (A : Ty (Γ ▹ NV))
             (Az : (γ : El Γ) → El (A (γ , ℕVIso .Iso.inv zero)))
             (As : (w : El (Γ ▹ NV ▹ A))
                 → El (A (w .fst .fst , ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (w .fst .snd)))))) where

      Vrec : (γ : El Γ) (k : ℕ) → El (A (γ , ℕVIso .Iso.inv k))
      Vrec γ zero    = Az γ
      Vrec γ (suc k) = subst (λ j → El (A (γ , ℕVIso .Iso.inv (suc j)))) (ℕVIso .Iso.sec k)
                             (As ((γ , ℕVIso .Iso.inv k) , Vrec γ k))

      Velim : (s : El (Γ ▹ NV)) → El (A s)
      Velim (γ , n) = subst (λ m → El (A (γ , m))) (ℕVIso .Iso.ret n) (Vrec γ (ℕVIso .Iso.fun n))

      -- at `inv k`, the eliminator is `Vrec`
      Velim-c : (γ : El Γ) (k : ℕ) {n : El ℕV} (π : ℕVIso .Iso.inv k ≡ n)
              → PathP (λ i → El (A (γ , π i))) (Vrec γ k) (Velim (γ , n))
      Velim-c γ k = J (λ n π → PathP (λ i → El (A (γ , π i))) (Vrec γ k) (Velim (γ , n))) base
        where
          h : PathP (λ i → El (A (γ , ℕVIso .Iso.inv (ℕVIso .Iso.sec k i))))
                    (Vrec γ (ℕVIso .Iso.fun (ℕVIso .Iso.inv k))) (Vrec γ k)
          h i = Vrec γ (ℕVIso .Iso.sec k i)

          base : Vrec γ k ≡ Velim (γ , ℕVIso .Iso.inv k)
          base = sym (fromPathP (subst (λ r → PathP (λ i → El (A (γ , r i)))
                                                    (Vrec γ (ℕVIso .Iso.fun (ℕVIso .Iso.inv k))) (Vrec γ k))
                                       (isSetEl _ _ _ (cong (ℕVIso .Iso.inv) (ℕVIso .Iso.sec k)) (ℕVIso .Iso.ret (ℕVIso .Iso.inv k)))
                                       h))

      -- β for the successor, over any path of codes
      Velimβ-s : (n : (γ : El Γ) → El ℕV) (γ : El Γ)
                 (E : A (γ , ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (n γ))))
                    ≡ A (γ , ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (n γ)))))
               → PathP (λ i → El (E i)) (As ((γ , n γ) , Velim (γ , n γ)))
                                        (Velim (γ , ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (n γ)))))
      Velimβ-s n γ E = reElV (symP P2 ∙ElV P3 ∙ElV Velim-c γ (suc k) refl)
        where
          k : ℕ
          k = ℕVIso .Iso.fun (n γ)

          P1 : PathP (λ i → El (A (γ , ℕVIso .Iso.ret (n γ) i))) (Vrec γ k) (Velim (γ , n γ))
          P1 = Velim-c γ k (ℕVIso .Iso.ret (n γ))

          P2 : PathP (λ i → El (A (γ , ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (ℕVIso .Iso.ret (n γ) i))))))
                     (As ((γ , ℕVIso .Iso.inv k) , Vrec γ k)) (As ((γ , n γ) , Velim (γ , n γ)))
          P2 i = As ((γ , ℕVIso .Iso.ret (n γ) i) , P1 i)

          P3 : PathP (λ i → El (A (γ , ℕVIso .Iso.inv (suc (ℕVIso .Iso.sec k i)))))
                     (As ((γ , ℕVIso .Iso.inv k) , Vrec γ k)) (Vrec γ (suc k))
          P3 = subst-filler (λ j → El (A (γ , ℕVIso .Iso.inv (suc j)))) (ℕVIso .Iso.sec k) _

    -- stability of the eliminator, given the substituted cases related to the
    -- original ones over any paths of codes
    module _ {Γ Δ} (A : Ty (Γ ▹ NV))
             (Az : (γ : El Γ) → El (A (γ , ℕVIso .Iso.inv zero)))
             (As : (w : El (Γ ▹ NV ▹ A))
                 → El (A (w .fst .fst , ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (w .fst .snd))))))
             (σ : El Δ → El Γ) where

      A' : Ty (Δ ▹ NV)
      A' (δ , n) = A (σ δ , n)

      Velim[] : (Az' : (δ : El Δ) → El (A' (δ , ℕVIso .Iso.inv zero)))
                (As' : (w : El (Δ ▹ NV ▹ A'))
                     → El (A' (w .fst .fst , ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (w .fst .snd))))))
                (Z : (δ : El Δ) → A (σ δ , ℕVIso .Iso.inv zero) ≡ A (σ δ , ℕVIso .Iso.inv zero))
                (hz : (δ : El Δ) → PathP (λ i → El (Z δ i)) (Az (σ δ)) (Az' δ))
                (S : (w : El (Δ ▹ NV ▹ A'))
                   → A (σ (w .fst .fst) , ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (w .fst .snd))))
                   ≡ A (σ (w .fst .fst) , ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (w .fst .snd)))))
                (hs : (w : El (Δ ▹ NV ▹ A'))
                    → PathP (λ i → El (S w i)) (As ((σ (w .fst .fst) , w .fst .snd) , w .snd)) (As' w))
                (s : El (Δ ▹ NV))
              → Velim A Az As (σ (s .fst) , s .snd) ≡ Velim A' Az' As' s
      Velim[] Az' As' Z hz S hs (δ , n) =
        cong (subst (λ m → El (A (σ δ , m))) (ℕVIso .Iso.ret n)) (R δ (ℕVIso .Iso.fun n))
        where
          R : (δ : El Δ) (k : ℕ) → Vrec A Az As (σ δ) k ≡ Vrec A' Az' As' δ k
          R δ zero    = reElV {q = refl} (hz δ)
          R δ (suc k) = cong (subst (λ j → El (A (σ δ , ℕVIso .Iso.inv (suc j)))) (ℕVIso .Iso.sec k))
                             ( cong (λ a → As ((σ δ , ℕVIso .Iso.inv k) , a)) (R δ k)
                             ∙ reElV {q = refl} (hs ((δ , ℕVIso .Iso.inv k) , Vrec A' Az' As' δ k)))

  V-Nat-Structure : Nat-Structure {ℓHom = ℓHom} VCwF
  V-Nat-Structure .Nat-Structure.NatTy        = NV
  V-Nat-Structure .Nat-Structure.Nat[]Ty _    = refl
  V-Nat-Structure .Nat-Structure.Nzero _      = ℕVIso .Iso.inv zero
  V-Nat-Structure .Nat-Structure.Nzero[]Tm _  = refl
  V-Nat-Structure .Nat-Structure.qNat _       = q
  V-Nat-Structure .Nat-Structure.qNat≡q _ _   = reindex {e = refl} refl
  V-Nat-Structure .Nat-Structure.Nsuc s       = ℕVIso .Iso.inv (suc (ℕVIso .Iso.fun (s .snd)))
  V-Nat-Structure .Nat-Structure.Nsuc[]Tm _ _ = reindex {e = refl} refl
  V-Nat-Structure .Nat-Structure.Nat-elim     = Velim
  V-Nat-Structure .Nat-Structure.Nat-elimβ-z A Az As =
    funExt λ γ → sym (Velim-c A Az As γ zero refl)
  V-Nat-Structure .Nat-Structure.Nat-elimβ-s A Az As n e =
    funExt λ γ → Velimβ-s A Az As n γ (λ i → e i γ)
  V-Nat-Structure .Nat-Structure.Nat-elim[]Tm A Az As σ {Az'} ez pz {As'} es ps =
    funExt (Velim[] A Az As σ Az' As' (λ δ i → ez i δ) (λ δ i → pz i δ) (λ w i → es i w) (λ w i → ps i w))
