module ACwF.Instances.SetUniverse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Function
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Bool using (Bool ; true ; false)

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Sigma
open import ACwF.Pi
open import ACwF.Eq
open import ACwF.Id
open import ACwF.EqToId
open import ACwF.Unit
open import ACwF.Empty
open import ACwF.Nat
open import ACwF.Bool
open import ACwF.W

open import SetUniverse.Base
open import SetUniverse.Properties
open import Utils.SetUniverseHEq

open import Agda.Builtin.Unit

open Iso
open Category

module _ {ℓU ℓEl : Level} (SU : SetUniverse ℓU ℓEl) (hasUnitSU : hasUnit SU) (hasΣSU : hasΣ SU) where

  open Algebraic
  open SetUniverse SU
  open hasUnit hasUnitSU
  open hasΣ hasΣSU

  module _ where
    open CwF

    UCwF : CwF (UCat SU) (ℓ-max ℓU ℓEl) ℓEl
    UCwF .⟨⟩ .fst          = UnitU
    UCwF .⟨⟩ .snd _ .fst _ = isContrElUnit .fst
    UCwF .⟨⟩ .snd Γ .snd σ = funExt (λ x → isContrElUnit .snd (σ x))
    UCwF .Ty Γ             = El Γ → U
    UCwF .isSetTy Γ        = isSet→ isSetU
    UCwF ._[_]Ty A σ x     = A (σ x)
    UCwF .[id]Ty _         = refl
    UCwF .[][]Ty _ _ _     = refl
    UCwF .Tm Γ A           = (x : El Γ) → El (A x)
    UCwF .isSetTm _ A      = isSetΠ (λ x → isSetEl (A x))
    UCwF ._[_]Tm a σ x     = a (σ x)
    UCwF .[id]Tm _         = refl , refl
    UCwF .[][]Tm _ _ _     = refl , refl
    UCwF ._▹_              = SigmaU
    UCwF .p                = fstSigma
    UCwF .q                = sndSigma
    UCwF ._⁺ σ s           = pairSigma (σ (fstSigma s)) (sndSigma s)
    UCwF .⟨_⟩ a x          = pairSigma x (a x)
    UCwF .⟨⟩∘ a σ          = funExt (λ x → cong₂ pairSigma (sym (cong σ (fstPairSigma x (a (σ x))))) (symP (sndPairSigma x (a (σ x)))))
    UCwF .p⁺∘⟨q⟩≡id        = funExt λ x → cong₂ pairSigma (cong fstSigma (fstPairSigma _ _)) (sndPairSigma _ _) ∙ ηSigma _
    UCwF .∘⁺ σ τ           = funExt λ x → cong₂ pairSigma (cong τ (sym (fstPairSigma _ _))) (symP (sndPairSigma _ _))
    UCwF .id⁺              = funExt λ x → ηSigma _
    UCwF .p∘⁺ σ            = funExt λ x → fstPairSigma _ _
    UCwF .q[⁺]Tm {A = A} σ = (funExt λ x → cong A (fstPairSigma _ _)) , (funExt λ x → sndPairSigma _ _)
    UCwF .p∘⟨⟩≡id a        = funExt λ x → fstPairSigma _ _
    UCwF .q[⟨⟩]Tm {A = A} a = (funExt λ x → cong A (fstPairSigma _ _)) , (funExt λ x → sndPairSigma _ _)
    UCwF .⟪_,_⟫ σ a x      = pairSigma (σ x) (a x)
    UCwF .⟪⟫≡⁺∘⟨⟩ σ a      =
      funExt λ x → cong₂ pairSigma (sym (cong σ (fstPairSigma x (a x)))) (symP (sndPairSigma x (a x)))

  module U-Σ
    where

    open Algebraic
    open CwF UCwF

    private
      Σ[]TyU : {Γ Δ : U} (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : El Δ → El Γ)
             → (λ x → SigmaU (A (σ x)) λ y → B (pairSigma (σ x) y))
             ≡ (λ x → SigmaU (A (σ x)) λ y → (B [ σ ⁺ ]Ty) (pairSigma x y))
      Σ[]TyU A B σ =
        funExt λ x → cong (SigmaU (A (σ x)))
                          (funExt λ y → cong B (cong₂ pairSigma (cong σ (sym (fstPairSigma _ _)))
                                                                (symP (sndPairSigma _ _))))

    U-Σ-Structure : Σ-Structure UCwF
    U-Σ-Structure .Σ-Structure.ΣTy A B x =
      SigmaU (A x) λ y → B (pairSigma x y)
    U-Σ-Structure .Σ-Structure.Σ[]Ty = Σ[]TyU
    U-Σ-Structure .Σ-Structure.ΣTmIso A B =
      compIso (codomainIsoDep (λ _ → SigmaIso _ _)) Σ-Π-Iso
    U-Σ-Structure .Σ-Structure.pair[]Tm {A = A} {B} a b σ (_ , pb') =
      Σ[]TyU A B σ ,
      funExt λ x → congP (λ _ z → uncurry pairSigma (a (σ x) , z))
                         (ElPathP SU {e' = cong B (cong₂ pairSigma (cong σ (sym (fstPairSigma x (a (σ x)))))
                                                                   (symP (sndPairSigma x (a (σ x)))))}
                                     (funExt⁻ pb' x))

  module U-Π (hasΠSU : hasΠ SU) where
    open hasΠ hasΠSU
    open Algebraic
    open CwF UCwF

    private
      Π[]TyU : {Γ Δ : U} (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : El Δ → El Γ)
             → (λ x → PiU (A (σ x)) λ y → B (pairSigma (σ x) y))
             ≡ (λ x → PiU (A (σ x)) λ y → (B [ σ ⁺ ]Ty) (pairSigma x y))
      Π[]TyU A B σ =
        funExt (λ x → cong (PiU (A (σ x)))
                           (funExt (λ y → cong B (cong₂ pairSigma (cong σ (sym (fstPairSigma x y)))
                                                                  (symP (sndPairSigma x y))))))

    U-Π-Structure : Π-Structure UCwF
    U-Π-Structure .Π-Structure.ΠTy A B x =
      PiU (A x) (λ y → B (pairSigma x y))
    U-Π-Structure .Π-Structure.Π[]Ty = Π[]TyU
    U-Π-Structure .Π-Structure.ΠTmIso {Γ} A B =
      ((a : El Γ) → El (PiU (A a) (λ y → B (pairSigma a y))))          Iso⟨ codomainIsoDep (λ x → PiIso (A x) (λ y → B (pairSigma x y))) ⟩
      (∀ a b → El (B (pairSigma a b)))                                 Iso⟨ invIso curryIso ⟩
      (((a , b) : Σ (El Γ) (λ z → El (A z))) → El (B (pairSigma a b))) Iso⟨ invIso (domIsoDep (invIso (SigmaIso _ _))) ⟩
      (((x : El (SigmaU Γ A)) → El (B x)))                             ∎Iso
    U-Π-Structure .Π-Structure.lam[]Tm {A = A} {B} M σ =
      Π[]TyU A B σ ,
      λ i x → lamPi
        (λ y → M (pairSigma (σ (fstPairSigma x y (~ i)))
                            (sndPairSigma {B = A [ σ ]Ty} x y (~ i))))

  module U-Eq (hasEqSU : hasEq SU) where
    open hasEq hasEqSU
    open Algebraic
    open CwF UCwF

    U-Eq-Structure : Eq-Structure UCwF
    U-Eq-Structure .Eq-Structure.EqTy A a b x      = EqU (A x) (a x) (b x)
    U-Eq-Structure .Eq-Structure.Eq[]Ty _ _ _ _    = refl
    U-Eq-Structure .Eq-Structure.EqTmIso {Γ} A a b =
      ((x : El Γ) → El (EqU (A x) (a x) (b x))) Iso⟨ codomainIsoDep (λ x → EqIso (A x) (a x) (b x)) ⟩
      ((x : El Γ) → a x ≡ b x)                 Iso⟨ funExtIso ⟩
      a ≡ b                                  ∎Iso
    U-Eq-Structure .Eq-Structure.eqIntro[]Tm _ _ = refl , refl

    -- identity types are the equality types
    U-Id-Structure : Id-Structure UCwF
    U-Id-Structure = Eq→Id U-Eq-Structure

  module U-⊥ (has⊥SU : has⊥ SU) where
    open has⊥ has⊥SU
    U-⊥-Structure : ⊥-Structure UCwF
    U-⊥-Structure .⊥-Structure.⊥Ty _            = EmptyU
    U-⊥-Structure .⊥-Structure.⊥[]Ty _          = refl
    U-⊥-Structure .⊥-Structure.q⊥ _             = sndSigma
    U-⊥-Structure .⊥-Structure.q⊥≡q _           = refl , refl
    U-⊥-Structure .⊥-Structure.⊥-elim _ x       = ⊥.rec (EmptyIso .fun (sndSigma x))
    U-⊥-Structure .⊥-Structure.⊥-elim[]Tm _ _   =
      funExt λ x → ⊥.rec (EmptyIso .fun (sndSigma x))

  module U-Unit where
    U-Unit-Structure : Unit-Structure UCwF
    U-Unit-Structure .Unit-Structure.UnitTy _             = UnitU
    U-Unit-Structure .Unit-Structure.Unit[]Ty _           = refl
    U-Unit-Structure .Unit-Structure.UnitTmIso .fun _     = tt
    U-Unit-Structure .Unit-Structure.UnitTmIso .inv _ _   = isContrElUnit .fst
    U-Unit-Structure .Unit-Structure.UnitTmIso .sec _     = refl
    U-Unit-Structure .Unit-Structure.UnitTmIso .ret a i x = isContrElUnit .snd (a x) i
    U-Unit-Structure .Unit-Structure.unit[]Tm _           = refl , refl

  module U-Nat (hasℕSU : hasℕ SU) where
    open hasℕ hasℕSU
    open Algebraic
    open CwF UCwF

    private
      NTy : {Γ : U} → El Γ → U
      NTy _ = NatU

      -- the code of the pair (γ , k)
      c : {Γ : U} → El Γ → ℕ → El (SigmaU Γ NTy)
      c γ k = pairSigma γ (NatIso .inv k)

      -- (γ , n) ↦ (γ , suc n)
      sucS : {Γ : U} → El (SigmaU Γ NTy) → El (SigmaU Γ NTy)
      sucS s = c (fstSigma s) (suc (NatIso .fun (sndSigma s)))

      infixr 30 _∙El_
      _∙El_ : {X Y Z : U} {p : X ≡ Y} {q : Y ≡ Z} {x : El X} {y : El Y} {z : El Z}
            → PathP (λ i → El (p i)) x y → PathP (λ i → El (q i)) y z
            → PathP (λ i → El ((p ∙ q) i)) x z
      _∙El_ = compPathP' {B = El}

      -- every element of `Γ ▹ Nat` is a pair, determined by its components
      c-surj : {Γ : U} (s : El (SigmaU Γ NTy)) → c (fstSigma s) (NatIso .fun (sndSigma s)) ≡ s
      c-surj s = cong (pairSigma (fstSigma s)) (NatIso .ret (sndSigma s)) ∙ ηSigma s

      c-fst : {Γ : U} (γ : El Γ) (k : ℕ) → fstSigma (c γ k) ≡ γ
      c-fst γ k = fstPairSigma γ _

      c-snd : {Γ : U} (γ : El Γ) (k : ℕ) → NatIso .fun (sndSigma (c γ k)) ≡ k
      c-snd γ k = cong (NatIso .fun) (sndPairSigma {B = NTy} γ (NatIso .inv k)) ∙ NatIso .sec k

      -- extending a function defined at `c γ k` to all of `Γ ▹ Nat`
      module _ {Γ : U} (P : El (SigmaU Γ NTy) → U) (f : (γ : El Γ) (k : ℕ) → El (P (c γ k))) where

        extNat : (s : El (SigmaU Γ NTy)) → El (P s)
        extNat = extIso hasΣSU NatIso P f

        extNat-c : (γ : El Γ) (k : ℕ) {s : El (SigmaU Γ NTy)} (π : c γ k ≡ s)
                 → PathP (λ i → El (P (π i))) (f γ k) (extNat s)
        extNat-c = extIso-c hasΣSU NatIso P f

      -- the eliminator, by recursion on ℕ at pairs
      module _ {Γ : U} (A : El (SigmaU Γ NTy) → U)
               (Az : (γ : El Γ) → El (A (c γ zero)))
               (As : (w : El (SigmaU (SigmaU Γ NTy) A)) → El (A (sucS (fstSigma w)))) where

        πs : (γ : El Γ) (k : ℕ) (a : El (A (c γ k)))
           → sucS (fstSigma (pairSigma {B = A} (c γ k) a)) ≡ c γ (suc k)
        πs γ k a = cong sucS (fstPairSigma (c γ k) a)
                 ∙ cong₂ (λ γ' k' → c γ' (suc k')) (c-fst γ k) (c-snd γ k)

        rec : (γ : El Γ) (k : ℕ) → El (A (c γ k))
        rec γ zero    = Az γ
        rec γ (suc k) = subst (λ x → El (A x)) (πs γ k (rec γ k)) (As (pairSigma (c γ k) (rec γ k)))

        elim : (s : El (SigmaU Γ NTy)) → El (A s)
        elim = extNat A rec

        -- β for the successor
        elimβ-sTy : (n : (γ : El Γ) → El NatU) (γ : El Γ)
                  → A (sucS (fstSigma (pairSigma {B = A} (pairSigma γ (n γ)) (elim (pairSigma γ (n γ))))))
                  ≡ A (sucS (pairSigma γ (n γ)))
        elimβ-sTy n γ = cong (λ s → A (sucS s)) (fstPairSigma _ _)

        elimβ-s : (n : (γ : El Γ) → El NatU) (γ : El Γ)
                → PathP (λ i → El (elimβ-sTy n γ i))
                        (As (pairSigma (pairSigma γ (n γ)) (elim (pairSigma γ (n γ)))))
                        (elim (sucS (pairSigma γ (n γ))))
        elimβ-s n γ = ElPathP SU (symP P2 ∙El P3 ∙El P4)
          where
            k : ℕ
            k = NatIso .fun (n γ)

            π0 : c γ k ≡ pairSigma γ (n γ)
            π0 = cong (pairSigma γ) (NatIso .ret (n γ))

            P1 : PathP (λ i → El (A (π0 i))) (rec γ k) (elim (pairSigma γ (n γ)))
            P1 = extNat-c A rec γ k π0

            P2 : PathP (λ i → El (A (sucS (fstSigma (pairSigma {B = A} (π0 i) (P1 i))))))
                       (As (pairSigma (c γ k) (rec γ k)))
                       (As (pairSigma (pairSigma γ (n γ)) (elim (pairSigma γ (n γ)))))
            P2 i = As (pairSigma (π0 i) (P1 i))

            P3 : PathP (λ i → El (A (πs γ k (rec γ k) i))) (As (pairSigma (c γ k) (rec γ k))) (rec γ (suc k))
            P3 = subst-filler (λ x → El (A x)) (πs γ k (rec γ k)) _

            π1 : c γ (suc k) ≡ sucS (pairSigma γ (n γ))
            π1 = cong₂ (λ γ' k' → c γ' (suc k')) (sym (fstPairSigma γ (n γ)))
                       (cong (NatIso .fun) (sym (sndPairSigma {B = NTy} γ (n γ))))

            P4 : PathP (λ i → El (A (π1 i))) (rec γ (suc k)) (elim (sucS (pairSigma γ (n γ))))
            P4 = extNat-c A rec γ (suc k) π1

      -- stability of the eliminator under `σ ⁺Nat`, given the substituted cases
      -- related to the original ones over any paths of codes
      module _ {Γ Δ : U} (A : El (SigmaU Γ NTy) → U)
               (Az : (γ : El Γ) → El (A (c γ zero)))
               (As : (w : El (SigmaU (SigmaU Γ NTy) A)) → El (A (sucS (fstSigma w))))
               (σ : El Δ → El Γ) where

        σ⁺ : El (SigmaU Δ NTy) → El (SigmaU Γ NTy)
        σ⁺ x = pairSigma (σ (fstSigma x)) (sndSigma x)

        A' : El (SigmaU Δ NTy) → U
        A' x = A (σ⁺ x)

        elim[] : (Az' : (δ : El Δ) → El (A' (c δ zero)))
                 (As' : (w : El (SigmaU (SigmaU Δ NTy) A')) → El (A' (sucS (fstSigma w))))
                 (Z : (δ : El Δ) → A (c (σ δ) zero) ≡ A' (c δ zero))
                 (hz : (δ : El Δ) → PathP (λ i → El (Z δ i)) (Az (σ δ)) (Az' δ))
                 (S : (w : El (SigmaU (SigmaU Δ NTy) A'))
                    → A (sucS (fstSigma (pairSigma {B = A} (σ⁺ (fstSigma w)) (sndSigma w))))
                    ≡ A' (sucS (fstSigma w)))
                 (hs : (w : El (SigmaU (SigmaU Δ NTy) A'))
                     → PathP (λ i → El (S w i)) (As (pairSigma (σ⁺ (fstSigma w)) (sndSigma w))) (As' w))
                 (s : El (SigmaU Δ NTy))
               → elim A Az As (σ⁺ s) ≡ elim A' Az' As' s
        elim[] Az' As' Z hz S hs s =
          ElPathP SU (symP P5 ∙El R (fstSigma s) (NatIso .fun (sndSigma s)) ∙El P6)
          where
            ρ : (δ : El Δ) (k : ℕ) → c (σ δ) k ≡ σ⁺ (c δ k)
            ρ δ k = cong₂ (pairSigma {B = NTy}) (cong σ (sym (c-fst δ k)))
                          (sym (sndPairSigma {B = NTy} δ (NatIso .inv k)))

            R : (δ : El Δ) (k : ℕ)
              → PathP (λ i → El (A (ρ δ k i))) (rec A Az As (σ δ) k) (rec A' Az' As' δ k)
            R δ zero    = ElPathP SU (hz δ)
            R δ (suc k) = ElPathP SU (symP F1 ∙El Q1 ∙El Q2 ∙El hs w' ∙El F2)
              where
                w' : El (SigmaU (SigmaU Δ NTy) A')
                w' = pairSigma (c δ k) (rec A' Az' As' δ k)

                F1 = subst-filler (λ x → El (A x)) (πs A Az As (σ δ) k (rec A Az As (σ δ) k))
                                  (As (pairSigma (c (σ δ) k) (rec A Az As (σ δ) k)))

                Q1 : PathP (λ i → El (A (sucS (fstSigma (pairSigma {B = A} (ρ δ k i) (R δ k i))))))
                           (As (pairSigma (c (σ δ) k) (rec A Az As (σ δ) k)))
                           (As (pairSigma (σ⁺ (c δ k)) (rec A' Az' As' δ k)))
                Q1 i = As (pairSigma (ρ δ k i) (R δ k i))

                Q2 : PathP (λ i → El (A (sucS (fstSigma (pairSigma {B = A}
                                        (σ⁺ (fstPairSigma {B = A'} (c δ k) (rec A' Az' As' δ k) (~ i)))
                                        (sndPairSigma {B = A'} (c δ k) (rec A' Az' As' δ k) (~ i)))))))
                           (As (pairSigma (σ⁺ (c δ k)) (rec A' Az' As' δ k)))
                           (As (pairSigma (σ⁺ (fstSigma w')) (sndSigma w')))
                Q2 i = As (pairSigma (σ⁺ (fstPairSigma {B = A'} (c δ k) (rec A' Az' As' δ k) (~ i)))
                                     (sndPairSigma {B = A'} (c δ k) (rec A' Az' As' δ k) (~ i)))

                F2 = subst-filler (λ x → El (A' x)) (πs A' Az' As' δ k (rec A' Az' As' δ k)) (As' w')

            P5 : PathP (λ i → El (A ((ρ (fstSigma s) (NatIso .fun (sndSigma s)) ∙ cong σ⁺ (c-surj s)) i)))
                       (rec A Az As (σ (fstSigma s)) (NatIso .fun (sndSigma s))) (elim A Az As (σ⁺ s))
            P5 = extNat-c A (rec A Az As) (σ (fstSigma s)) (NatIso .fun (sndSigma s))
                          (ρ (fstSigma s) (NatIso .fun (sndSigma s)) ∙ cong σ⁺ (c-surj s))

            P6 : PathP (λ i → El (A' (c-surj s i)))
                       (rec A' Az' As' (fstSigma s) (NatIso .fun (sndSigma s))) (elim A' Az' As' s)
            P6 = extNat-c A' (rec A' Az' As') (fstSigma s) (NatIso .fun (sndSigma s)) (c-surj s)

    U-Nat-Structure : Nat-Structure UCwF
    U-Nat-Structure .Nat-Structure.NatTy _      = NatU
    U-Nat-Structure .Nat-Structure.Nat[]Ty _    = refl
    U-Nat-Structure .Nat-Structure.Nzero _      = NatIso .inv zero
    U-Nat-Structure .Nat-Structure.Nzero[]Tm _  = refl , refl
    U-Nat-Structure .Nat-Structure.qNat _       = q
    U-Nat-Structure .Nat-Structure.qNat≡q _     = refl , refl
    U-Nat-Structure .Nat-Structure.Nsuc s       = NatIso .inv (suc (NatIso .fun (sndSigma s)))
    U-Nat-Structure .Nat-Structure.Nsuc[]Tm _   =
      refl , funExt λ s → cong (λ n → NatIso .inv (suc (NatIso .fun n))) (sndPairSigma {B = NTy} _ _)
    U-Nat-Structure .Nat-Structure.Nat-elim     = elim
    U-Nat-Structure .Nat-Structure.Nat-elimβ-z A Az As =
      funExt λ γ → sym (extNat-c A (rec A Az As) γ zero refl)
    U-Nat-Structure .Nat-Structure.Nat-elimβ-s A Az As n =
      funExt (elimβ-sTy A Az As n) , funExt (elimβ-s A Az As n)
    U-Nat-Structure .Nat-Structure.Nat-elim[]Tm A Az As σ {Az'} (ez , pz) {As'} (es , ps) =
      funExt (elim[] A Az As σ Az' As' (λ δ i → ez i δ) (λ δ i → pz i δ) (λ w i → es i w) (λ w i → ps i w))

  module U-Bool (hasBoolSU : hasBool SU) where
    open hasBool hasBoolSU
    open Algebraic
    open CwF UCwF

    private
      BTy : {Γ : U} → El Γ → U
      BTy _ = BoolU

      -- the code of the pair (γ , b)
      cB : {Γ : U} → El Γ → Bool → El (SigmaU Γ BTy)
      cB γ b = pairSigma γ (BoolIso .inv b)

      infixr 30 _∙El_
      _∙El_ : {X Y Z : U} {p : X ≡ Y} {q : Y ≡ Z} {x : El X} {y : El Y} {z : El Z}
            → PathP (λ i → El (p i)) x y → PathP (λ i → El (q i)) y z
            → PathP (λ i → El ((p ∙ q) i)) x z
      _∙El_ = compPathP' {B = El}

      -- the eliminator: by cases at `cB γ b`, extended along `BoolIso` and `ηSigma`
      module _ {Γ : U} (A : El (SigmaU Γ BTy) → U)
               (t : (γ : El Γ) → El (A (cB γ true)))
               (f : (γ : El Γ) → El (A (cB γ false))) where

        cases : (γ : El Γ) (b : Bool) → El (A (cB γ b))
        cases γ true  = t γ
        cases γ false = f γ

        elimB : (s : El (SigmaU Γ BTy)) → El (A s)
        elimB = extIso hasΣSU BoolIso A cases

        elimB-c : (γ : El Γ) (b : Bool) {s : El (SigmaU Γ BTy)} (π : cB γ b ≡ s)
                → PathP (λ i → El (A (π i))) (cases γ b) (elimB s)
        elimB-c = extIso-c hasΣSU BoolIso A cases

      -- the motive substituted along `σ ⁺Bool`
      subB : {Γ Δ : U} (A : El (SigmaU Γ BTy) → U) (σ : El Δ → El Γ) → El (SigmaU Δ BTy) → U
      subB A σ s = A (pairSigma (σ (fstSigma s)) (sndSigma s))

      -- stability of the eliminator under `σ ⁺Bool`, given the substituted
      -- cases related to the original ones over any paths of codes
      module _ {Γ Δ : U} (A : El (SigmaU Γ BTy) → U)
               (t : (γ : El Γ) → El (A (cB γ true)))
               (f : (γ : El Γ) → El (A (cB γ false)))
               (σ : El Δ → El Γ)
               (t' : (δ : El Δ) → El (subB A σ (cB δ true)))
               (f' : (δ : El Δ) → El (subB A σ (cB δ false)))
               (et : (δ : El Δ) → A (cB (σ δ) true) ≡ subB A σ (cB δ true))
               (pt : (δ : El Δ) → PathP (λ i → El (et δ i)) (t (σ δ)) (t' δ))
               (ef : (δ : El Δ) → A (cB (σ δ) false) ≡ subB A σ (cB δ false))
               (pf : (δ : El Δ) → PathP (λ i → El (ef δ i)) (f (σ δ)) (f' δ)) where

        private
          A' = subB A σ

        elimB[] : (s : El (SigmaU Δ BTy))
                → elimB A t f (pairSigma (σ (fstSigma s)) (sndSigma s)) ≡ elimB A' t' f' s
        elimB[] s = ElPathP SU {e' = refl} (symP (elimB-c A t f (σ δ) b ρ) ∙El cs b ∙El elimB-c A' t' f' δ b π)
          where
            δ : El Δ
            δ = fstSigma s

            b : Bool
            b = BoolIso .fun (sndSigma s)

            ρ : cB (σ δ) b ≡ pairSigma (σ δ) (sndSigma s)
            ρ = cong (pairSigma (σ δ)) (BoolIso .ret (sndSigma s))

            π : cB δ b ≡ s
            π = cong (pairSigma δ) (BoolIso .ret (sndSigma s)) ∙ ηSigma s

            E : (b : Bool) → A (cB (σ δ) b) ≡ A' (cB δ b)
            E true  = et δ
            E false = ef δ

            cs : (b : Bool) → PathP (λ i → El (E b i)) (cases A t f (σ δ) b) (cases A' t' f' δ b)
            cs true  = pt δ
            cs false = pf δ

    U-Bool-Structure : Bool-Structure UCwF
    U-Bool-Structure .Bool-Structure.BoolTy _       = BoolU
    U-Bool-Structure .Bool-Structure.Bool[]Ty _     = refl
    U-Bool-Structure .Bool-Structure.Btrue _        = BoolIso .inv true
    U-Bool-Structure .Bool-Structure.Bfalse _       = BoolIso .inv false
    U-Bool-Structure .Bool-Structure.Btrue[]Tm _    = refl , refl
    U-Bool-Structure .Bool-Structure.Bfalse[]Tm _   = refl , refl
    U-Bool-Structure .Bool-Structure.qBool _        = sndSigma
    U-Bool-Structure .Bool-Structure.qBool≡q _      = refl , refl
    U-Bool-Structure .Bool-Structure.Bool-elim A tf = elimB A (tf .fst) (tf .snd)
    U-Bool-Structure .Bool-Structure.Bool-elimβ A tf =
      ΣPathP ( funExt (λ γ → sym (elimB-c A (tf .fst) (tf .snd) γ true refl))
             , funExt (λ γ → sym (elimB-c A (tf .fst) (tf .snd) γ false refl)))
    U-Bool-Structure .Bool-Structure.Bool-elim[]Tm A tf σ {tf'} (et , pt) (ef , pf) =
      funExt (elimB[] A (tf .fst) (tf .snd) σ (tf' .fst) (tf' .snd)
                      (λ δ i → et i δ) (λ δ i → pt i δ) (λ δ i → ef i δ) (λ δ i → pf i δ))

  -- | W-types.  Here the elements of `Γ ▹ A` are pairs only up to
  -- `SigmaIso`, and those of `W A B` are trees only up to `WIso`; every law
  -- is an equation between elements of sets, so the proofs are chains of
  -- heterogeneous equations (`Utils.SetUniverseHEq`): a function of the
  -- components of a pair is computed at a pair by `Sigma-β`, and a point of
  -- `Γ ▹ A` has exactly one splitting into a pair (`isPropSplitting`).
  --
  -- The constructor `supSub` splits the label of a node and turns the
  -- subtree function into trees, the eliminator is structural recursion on
  -- those trees, and `wkW` is `σ ⁺` transported along `WTyNat`.
  --
  -- `supSubNatU`, `q[branchSub]U` and `isContrWElimU` are proved over an
  -- arbitrary path of types, the implicit argument `e`.  At the record fields
  -- unification instantiates it with the record's `SubtreesTyNat`, `branchTy` and
  -- `stepTy`.
  module U-W (TU-PiU : hasΠ SU) (TU-W : hasW SU) where
    open hasΠ SU-PiU
    open hasW SU-W
    open Algebraic
    open CwF UCwF
    open U-Π TU-PiU
    open Π-Structure U-Π-Structure
    open SetUniverseHEq SU

    -- applications of heterogeneously equal functions are heterogeneously
    -- equal, given a path `eY` of their codomains
    appPiHEq : {D : U} {Y Y' : El D → U} (eY : Y ≡ Y') {f : El (PiU D Y)} {f' : El (PiU D Y')}
             → ⟪ f ⟫ ≡ ⟪ f' ⟫
             → (c : El D)
             → ---------------------------------
               ⟪ appPi f c ⟫ ≡ ⟪ appPi f' c ⟫
    appPiHEq eY h c i = eY i c , appPi (fromHEq (cong (PiU _) eY) h i) c

    -- `ΠTmIso`'s `fun` is application.  `inv` computes at a point (it is
    -- `lamPi`) and `fun` does not, so `f` is first written as `inv (fun f)`.
    ΠTmIso-fun : {Γ : U} (A : Ty Γ) (B : Ty (Γ ▹ A)) (f : Tm Γ (ΠTy A B)) (s : El (Γ ▹ A))
               → ------------------------------------------------------------------
                 ⟪ appPi (f (fstSigma s)) (sndSigma s) ⟫ ≡ ⟪ ΠTmIso A B .fun f s ⟫
    ΠTmIso-fun A B f s =
        cong (λ φ → ⟪ appPi (φ (fstSigma s)) (sndSigma s) ⟫) (sym (ΠTmIso A B .ret f))
      ∙ cong ⟪_⟫ (funExt⁻ (βPi _) (sndSigma s))
      ∙ cong (λ s → ⟪ ΠTmIso A B .fun f s ⟫) (ηSigma s)

    -- | Trees, nodes and branches for labels `A` and branching `B`.
    module WU {Γ : U} (A : Ty Γ) (B : Ty (Γ ▹ A)) where

      WTyU : Ty Γ
      WTyU x = W (A x) (λ a → B (pairSigma x a))

      -- the trees at a point of Γ
      Tree : El Γ → Type ℓEl
      Tree x = 𝕎 (El (A x)) (λ a → El (B (pairSigma x a)))

      -- a tree at `x`, as a point of `Γ ▹ WTyU`
      pt : (x : El Γ) → Tree x → El (Γ ▹ WTyU)
      pt x t = pairSigma x (WIso _ _ .inv t)

      ptη : (w : El (Γ ▹ WTyU))
          → -------------------------------------------------
            pt (fstSigma w) (WIso _ _ .fun (sndSigma w)) ≡ w
      ptη w = cong (pairSigma (fstSigma w)) (WIso _ _ .ret (sndSigma w)) ∙ ηSigma w

      SubtreesTyU : Ty (Γ ▹ A)
      SubtreesTyU = ΠTy B (WTyU [ p ]Ty [ p ]Ty)

      Node : U
      Node = Γ ▹ A ▹ SubtreesTyU

      Branch : U
      Branch = Node ▹ B [ p ]Ty

      fst²pair : (xa : El (Γ ▹ A)) (b : El (B xa))
               → ----------------------------------------------------------
                 fstSigma (fstSigma (pairSigma {B = B} xa b)) ≡ fstSigma xa
      fst²pair xa b = cong fstSigma (fstPairSigma {B = B} xa b)

      -- the subtree at a branch of a node whose label `xa` is split as `(x , a)` lies over `x`
      subtreeBase : (x : El Γ) (a : El (A x)) (xa : El (Γ ▹ A)) (e : pairSigma x a ≡ xa) (b : El (B (pairSigma x a)))
                  → ----------------------------------------------------------------------------
                   fstSigma (fstSigma (pairSigma {B = B} xa (subst (λ z → El (B z)) e b))) ≡ x
      subtreeBase x a xa e b =
        fst²pair xa (subst (λ z → El (B z)) e b) ∙ cong fstSigma (sym e) ∙ fstPairSigma {B = A} x a

      -- the subtrees of a node whose label `xa` is split as `(x , a)`
      subtrees : (x : El Γ) (a : El (A x)) (xa : El (Γ ▹ A)) → pairSigma x a ≡ xa
               → El (SubtreesTyU xa)
               → --------------------------------------------------------------
                 El (B (pairSigma x a)) → Tree x
      subtrees x a xa e f b =
        WIso _ _ .fun (subst (λ y → El (WTyU y)) (subtreeBase x a xa e b) (appPi f (subst (λ z → El (B z)) e b)))

      -- the tree of a node whose label `xa` is split as `(x , a)`, as a point of `Γ ▹ WTyU`
      supAt : (x : El Γ) (a : El (A x)) (xa : El (Γ ▹ A)) → pairSigma x a ≡ xa
            → El (SubtreesTyU xa)
            → -------------------------------------------------------------
              El (Γ ▹ WTyU)
      supAt x a xa e f = pt x (sup-W a (subtrees x a xa e f))

      -- the point of Γ, the label and the subtrees of a node
      baseOf : El Node → El Γ
      baseOf n = fstSigma (fstSigma n)

      labelOf : (n : El Node) → El (A (baseOf n))
      labelOf n = sndSigma (fstSigma n)

      subtreesOf : (n : El Node) → El (B (pairSigma (baseOf n) (labelOf n))) → Tree (baseOf n)
      subtreesOf n = subtrees (baseOf n) (labelOf n) (fstSigma n) (ηSigma (fstSigma n)) (sndSigma n)

      supSubU : El Node → El (Γ ▹ WTyU)
      supSubU n = pt (baseOf n) (sup-W (labelOf n) (subtreesOf n))

      -- `supSubU` at a node, computed from any splitting `(x , a)` of its label `xa`
      supSub-split : (x : El Γ) (a : El (A x)) (xa : El (Γ ▹ A)) (e : pairSigma x a ≡ xa) (f : El (SubtreesTyU xa))
                   → ----------------------------------------------------------------------
                     supSubU (pairSigma xa f) ≡ supAt x a xa e f
      supSub-split x a xa e f =
          Sigma-β (λ xa f → supAt (fstSigma xa) (sndSigma xa) xa (ηSigma xa) f) xa f
        ∙ cong (λ (s : Splitting xa) → supAt (s .fst .fst) (s .fst .snd) xa (s .snd) f)
               (isPropSplitting xa ((fstSigma xa , sndSigma xa) , ηSigma xa) ((x , a) , e))

      -- the subtree at branch `b` of a node with label `xa` and subtree function `f`.
      -- Its point of Γ is the one in the type of `appPi f b`; it is `fstSigma xa`
      -- only up to `fst²pair`.
      branchAt : (xa : El (Γ ▹ A)) → El (SubtreesTyU xa) → El (B xa) → El (Γ ▹ WTyU)
      branchAt xa f b = pairSigma (fstSigma (fstSigma (pairSigma {B = B} xa b))) (appPi f b)

      branchSubU : El Branch → El (Γ ▹ WTyU)
      branchSubU s = branchAt (fstSigma (fstSigma s)) (sndSigma (fstSigma s)) (sndSigma s)

      -- the subtree at a branch is the subtree function applied
      q[branchSub]U : {f' : Tm Node (ΠTy (B [ p ]Ty) (WTyU [ p ]Ty [ p ]Ty [ _⁺ {A = B} p ]Ty))}
                    → PathP (λ i → Tm Node (ΠTyNat B (WTyU [ p ]Ty [ p ]Ty) p i)) q f'
                    → {e : WTyU [ p ]Ty [ branchSubU ]Ty ≡ WTyU [ p ]Ty [ p ]Ty [ _⁺ {A = B} (p {A = SubtreesTyU}) ]Ty}
                    → ---------------------------------------------------------------------------
                      PathP (λ i → Tm Branch (e i))
                            (q [ branchSubU ]Tm)
                            (ΠTmIso (B [ p ]Ty) (WTyU [ p ]Ty [ p ]Ty [ _⁺ {A = B} p ]Ty) .fun f')
      q[branchSub]U {f' = f'} H = ΠPathP _ λ s →
          sndHEq _ _
        ∙ toHEq (λ i → appPi (H i (fstSigma s)) (sndSigma s))
        ∙ ΠTmIso-fun (B [ p ]Ty) (WTyU [ p ]Ty [ p ]Ty [ _⁺ {A = B} p ]Ty) f' s

      -- | Nodes with a label that is a pair

      -- `subtrees` at the label `pairSigma x a`, split as itself
      subtreesC : (x : El Γ) (a : El (A x))
                → El (SubtreesTyU (pairSigma x a))
                → --------------------------------
                  El (B (pairSigma x a)) → Tree x
      subtreesC x a = subtrees x a (pairSigma x a) refl

      -- the subtree function of a node, from trees
      nodeSub : (x : El Γ) (a : El (A x))
              → (El (B (pairSigma x a)) → Tree x)
              → ---------------------------------
                El (SubtreesTyU (pairSigma x a))
      nodeSub x a g = lamPi λ b →
        subst (λ y → El (WTyU y)) (sym (fst²pair (pairSigma x a) b ∙ fstPairSigma {B = A} x a)) (WIso _ _ .inv (g b))

      node : (x : El Γ) (a : El (A x))
           → (El (B (pairSigma x a)) → Tree x)
           → ---------------------------------
             El Node
      node x a g = pairSigma (pairSigma x a) (nodeSub x a g)

      subtrees-node : (x : El Γ) (a : El (A x)) (g : El (B (pairSigma x a)) → Tree x)
                    → ----------------------------------
                      subtreesC x a (nodeSub x a g) ≡ g
      subtrees-node x a g = funExt λ b →
          cong (WIso _ _ .fun)
            (HEq→≡ ( substHEq WTyU _ _
                   ∙ cong (λ c → ⟪ appPi (nodeSub x a g) c ⟫) (transportRefl b)
                   ∙ cong ⟪_⟫ (funExt⁻ (βPi _) b)
                   ∙ substHEq WTyU _ _))
        ∙ WIso _ _ .sec (g b)

      nodeSub-subtrees : (x : El Γ) (a : El (A x)) (f : El (SubtreesTyU (pairSigma x a)))
                       → ------------------------------------
                         nodeSub x a (subtreesC x a f) ≡ f
      nodeSub-subtrees x a f =
          cong lamPi (funExt λ b →
            HEq→≡ ( substHEq WTyU _ _
                  ∙ cong ⟪_⟫ (WIso _ _ .ret _)
                  ∙ substHEq WTyU _ _
                  ∙ cong (λ c → ⟪ appPi f c ⟫) (transportRefl b)))
        ∙ ηPi f

      node-pair : (x : El Γ) (a : El (A x)) (f : El (SubtreesTyU (pairSigma x a)))
                → -----------------------------------------------------
                  node x a (subtreesC x a f) ≡ pairSigma (pairSigma x a) f
      node-pair x a f = cong (pairSigma (pairSigma x a)) (nodeSub-subtrees x a f)

      -- a node whose label `xa` is split as `(x , a)` is the node of `(x , a)` and its subtrees
      node-split : (x : El Γ) (a : El (A x)) (xa : El (Γ ▹ A)) (e : pairSigma x a ≡ xa) (f : El (SubtreesTyU xa))
                 → -------------------------------------------------------
                   node x a (subtrees x a xa e f) ≡ pairSigma xa f
      node-split x a xa e =
        J (λ xa e → (f : El (SubtreesTyU xa)) → node x a (subtrees x a xa e f) ≡ pairSigma xa f) (node-pair x a) e

      -- every node is the node of its label and subtrees
      node-η : (n : El Node)
             → --------------------------------------------------
               node (baseOf n) (labelOf n) (subtreesOf n) ≡ n
      node-η n = node-split _ _ (fstSigma n) (ηSigma (fstSigma n)) (sndSigma n) ∙ ηSigma n

      supSub-node : (x : El Γ) (a : El (A x)) (g : El (B (pairSigma x a)) → Tree x)
                  → ------------------------------------------
                    supSubU (node x a g) ≡ pt x (sup-W a g)
      supSub-node x a g =
        supSub-split x a (pairSigma x a) refl (nodeSub x a g) ∙ cong (λ G → pt x (sup-W a G)) (subtrees-node x a g)

      -- a branch at a node with label `(x , a)`, as a branch of `B (x , a)`
      down : (x : El Γ) (a : El (A x)) (f : El (SubtreesTyU (pairSigma x a)))
           → El (B (fstSigma (pairSigma {B = SubtreesTyU} (pairSigma x a) f)))
           → ------------------------------------------------------------
             El (B (pairSigma x a))
      down x a f = subst (λ z → El (B z)) (fstPairSigma {B = SubtreesTyU} (pairSigma x a) f)

      -- `branchSubU` at a branch of a node with label `(x , a)` is the subtree at that branch
      branchSub-pair : (x : El Γ) (a : El (A x)) (f : El (SubtreesTyU (pairSigma x a)))
                       (c : El (B (fstSigma (pairSigma {B = SubtreesTyU} (pairSigma x a) f))))
                     → ------------------------------------------------------------------------
                       branchSubU (pairSigma (pairSigma (pairSigma x a) f) c)
                     ≡ pt x (subtreesC x a f (down x a f c))
      branchSub-pair x a f c =
          Sigma-β (λ n c → branchAt (fstSigma n) (sndSigma n) c) (pairSigma (pairSigma x a) f) c
        ∙ Sigma-β-dep {D = λ xa → El (B xa)} branchAt (pairSigma x a) f c
        ∙ pair≡ (fst²pair (pairSigma x a) (down x a f c) ∙ fstPairSigma {B = A} x a)
                ( cong (λ c → ⟪ appPi f c ⟫) (sym (transportRefl _))
                ∙ sym (substHEq WTyU _ _)
                ∙ cong ⟪_⟫ (sym (WIso _ _ .ret _)))

      branchSub-node : (x : El Γ) (a : El (A x)) (g : El (B (pairSigma x a)) → Tree x)
                       (c : El (B (fstSigma (pairSigma {B = SubtreesTyU} (pairSigma x a) (nodeSub x a g)))))
                     → ------------------------------------------------------------------------------
                       branchSubU (pairSigma (node x a g) c) ≡ pt x (g (down x a (nodeSub x a g) c))
      branchSub-node x a g c =
          branchSub-pair x a (nodeSub x a g) c
        ∙ cong (λ G → pt x (G (down x a (nodeSub x a g) c))) (subtrees-node x a g)

      -- | Elimination
      IHTyU : Ty (Γ ▹ WTyU) → Ty Node
      IHTyU P = ΠTy (B [ p ]Ty) (P [ branchSubU ]Ty)

      ihU : {P : Ty (Γ ▹ WTyU)} → Tm (Γ ▹ WTyU) P → Tm Node (IHTyU P)
      ihU {P} s = ΠTmIso (B [ p ]Ty) (P [ branchSubU ]Ty) .inv (s [ branchSubU ]Tm)

      module _ (P : Ty (Γ ▹ WTyU)) (m : Tm (Node ▹ IHTyU P) (λ t → P (supSubU (fstSigma t)))) where

        private
          ElP : El (Γ ▹ WTyU) → Type ℓEl
          ElP w = El (P w)

        -- the induction hypotheses at `node x a g`, from values at its subtrees
        nodeIH : (x : El Γ) (a : El (A x)) (g : El (B (pairSigma x a)) → Tree x)
               → ((b : El (B (pairSigma x a))) → El (P (pt x (g b))))
               → ----------------------------------------------------
                 El (IHTyU P (node x a g))
        nodeIH x a g r = lamPi λ c →
          subst ElP (sym (branchSub-node x a g c)) (r (down x a (nodeSub x a g) c))

        -- the method at `node x a g`, from values `r` at its subtrees, as an
        -- element of `P` at `sup-W a g`
        step : (x : El Γ) (a : El (A x)) (g : El (B (pairSigma x a)) → Tree x)
             → ((b : El (B (pairSigma x a))) → El (P (pt x (g b))))
             → ----------------------------------------------------
               El (P (pt x (sup-W a g)))
        step x a g r =
          subst ElP (cong supSubU (fstPairSigma {B = IHTyU P} (node x a g) (nodeIH x a g r)) ∙ supSub-node x a g)
                (m (pairSigma (node x a g) (nodeIH x a g r)))

        -- the eliminator, by structural recursion on the tree
        elimU : (x : El Γ) (t : Tree x)
              → -----------------------
                El (P (pt x t))
        elimU x (sup-W a g) = step x a g (λ b → elimU x (g b))

        -- the eliminator as a term: `elimU` at the tree of a point
        s₀ : Tm (Γ ▹ WTyU) P
        s₀ w = subst ElP (ptη w) (elimU (fstSigma w) (WIso _ _ .fun (sndSigma w)))

        s₀-pt : (x : El Γ) (t : Tree x)
              → ---------------------------------
                ⟪ s₀ (pt x t) ⟫ ≡ ⟪ elimU x t ⟫
        s₀-pt x t =
            substHEq P _ _
          ∙ cong (λ (y , t') → ⟪ elimU y t' ⟫)
                 ( Sigma-β (λ y u → (y , WIso (A y) (λ a → B (pairSigma y a)) .fun u)) x (WIso _ _ .inv t)
                 ∙ cong (x ,_) (WIso _ _ .sec t))

        -- values at the subtrees that agree with `s` give the induction
        -- hypotheses that `s` provides at `node x a g`
        ih-node : (s : Tm (Γ ▹ WTyU) P) (x : El Γ) (a : El (A x)) (g : El (B (pairSigma x a)) → Tree x)
                  (r : (b : El (B (pairSigma x a))) → El (P (pt x (g b))))
                → ((b : El (B (pairSigma x a))) → ⟪ r b ⟫ ≡ ⟪ s (pt x (g b)) ⟫)
                → ---------------------------------------------------------
                  nodeIH x a g r ≡ ihU s (node x a g)
        ih-node s x a g r h = cong lamPi (funExt λ c →
          HEq→≡ ( substHEq P _ _
                ∙ h _
                ∙ cong (λ w → ⟪ s w ⟫) (sym (branchSub-node x a g c))))

        -- the method at the induction hypotheses provided by `s`
        mAt : Tm (Γ ▹ WTyU) P → El Node → ∫El
        mAt s n = ⟪ m (pairSigma n (ihU s n)) ⟫

        -- `s` is the method at the node `n` (`isWElim`, pointwise and up to its type path)
        isElimU : Tm (Γ ▹ WTyU) P → El Node → Type (ℓ-max ℓU ℓEl)
        isElimU s n = ⟪ s (supSubU n) ⟫ ≡ mAt s n

        -- `elimU` at `sup-W a g` is the method at `node x a g`, with the induction
        -- hypotheses of any `s` that agrees with `elimU` on the subtrees
        elimU-node : (s : Tm (Γ ▹ WTyU) P) (x : El Γ) (a : El (A x)) (g : El (B (pairSigma x a)) → Tree x)
                   → ((b : El (B (pairSigma x a))) → ⟪ elimU x (g b) ⟫ ≡ ⟪ s (pt x (g b)) ⟫)
                   → ------------------------------------------------------------
                     ⟪ elimU x (sup-W a g) ⟫ ≡ mAt s (node x a g)
        elimU-node s x a g h =
            substHEq P _ _
          ∙ cong (λ ι → ⟪ m (pairSigma (node x a g) ι) ⟫) (ih-node s x a g (λ b → elimU x (g b)) h)

        -- any eliminator is `elimU`, by induction on the tree
        elimU-η : (s : Tm (Γ ▹ WTyU) P)
                → ((n : El Node) → isElimU s n)
                → (x : El Γ) (t : Tree x)
                → ---------------------------------
                  ⟪ elimU x t ⟫ ≡ ⟪ s (pt x t) ⟫
        elimU-η s h x (sup-W a g) =
            elimU-node s x a g (λ b → elimU-η s h x (g b))
          ∙ sym (h (node x a g))
          ∙ cong (λ w → ⟪ s w ⟫) (supSub-node x a g)

        -- `s₀` is an eliminator: `supSubU n` is the point of a tree, there `elimU`
        -- is the method at the node of its label and subtrees, and that node is `n`
        elimU-β : (n : El Node)
                → --------------
                  isElimU s₀ n
        elimU-β n =
            s₀-pt (baseOf n) (sup-W (labelOf n) (subtreesOf n))
          ∙ elimU-node s₀ (baseOf n) (labelOf n) (subtreesOf n) (λ b → sym (s₀-pt (baseOf n) (subtreesOf n b)))
          ∙ cong (mAt s₀) (node-η n)

        -- `s₀` is the unique eliminator, along any path of types
        isContrWElimU : {e : (s : Tm (Γ ▹ WTyU) P)
                           → P [ supSubU ]Ty ≡ P [ (λ t → supSubU (fstSigma t)) ]Ty [ ⟨ ihU s ⟩ ]Ty}
                      → ----------------------------------------------------------------------------
                        isContr (Σ[ s ∈ Tm (Γ ▹ WTyU) P ]
                                   PathP (λ i → Tm Node (e s i)) (s [ supSubU ]Tm) (m [ ⟨ ihU s ⟩ ]Tm))
        isContrWElimU {e} .fst = s₀ , ΠPathP (e s₀) elimU-β
        isContrWElimU {e} .snd (s , h) =
          Σ≡Prop (λ _ → isOfHLevelPathP' 1 (isSetTm _ _) _ _)
                 (funExt λ w → subst (λ w → s₀ w ≡ s w) (ptη w)
                                     (HEq→≡ (s₀-pt _ _ ∙ elimU-η s (λ n → toHEq (λ i → h i n)) _ _)))

    -- | Substitution
    module WNat {Δ Γ : U} (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : El Δ → El Γ) where
      private
        module WΓ = WU A B
        module WΔ = WU (A [ σ ]Ty) (B [ _⁺ {A = A} σ ]Ty)

      σ⁺ : El (Δ ▹ A [ σ ]Ty) → El (Γ ▹ A)
      σ⁺ = _⁺ {A = A} σ

      ⁺pair : (x : El Δ) (a : El (A (σ x)))
            → -----------------------------------------
              σ⁺ (pairSigma x a) ≡ pairSigma (σ x) a
      ⁺pair x a = Sigma-β (λ y a → pairSigma {B = A} (σ y) a) x a

      -- the branching of `WTyU A B [ σ ]Ty` and of `WTyU (A [ σ ]Ty) (B [ σ ⁺ ]Ty)`
      eB : (x : El Δ)
         → -------------------------------------------------------------------
           (λ a → B (pairSigma (σ x) a)) ≡ (λ a → B (σ⁺ (pairSigma x a)))
      eB x = funExt λ a → cong B (sym (⁺pair x a))

      WTyNatU : WΓ.WTyU [ σ ]Ty ≡ WΔ.WTyU
      WTyNatU = funExt λ x → cong (W (A (σ x))) (eB x)

      wkWU : El (Δ ▹ WΔ.WTyU) → El (Γ ▹ WΓ.WTyU)
      wkWU = subst (λ T → El (Δ ▹ T) → El (Γ ▹ WΓ.WTyU)) WTyNatU (_⁺ {A = WΓ.WTyU} σ)

      wkWU≡ : PathP (λ i → El (Δ ▹ WTyNatU i) → El (Γ ▹ WΓ.WTyU)) (_⁺ {A = WΓ.WTyU} σ) wkWU
      wkWU≡ = subst-filler (λ T → El (Δ ▹ T) → El (Γ ▹ WΓ.WTyU)) WTyNatU (_⁺ {A = WΓ.WTyU} σ)

      -- `wkWU` at a pair is `σ` on the point of Δ, with the same tree up to `WTyNatU`
      wkWU-pair : (x : El Δ) {u : El (WΓ.WTyU (σ x))} {u' : El (WΔ.WTyU x)}
                → ⟪ u ⟫ ≡ ⟪ u' ⟫
                → ----------------------------------------------
                  pairSigma (σ x) u ≡ wkWU (pairSigma x u')
      wkWU-pair x {u} h =
          sym (Sigma-β (λ y v → pairSigma {B = WΓ.WTyU} (σ y) v) x u)
        ∙ λ i → wkWU≡ i (pairSigma x (fromHEq (λ j → WTyNatU j x) h i))

      -- the codomains of the subtree functions at `σ ⁺ xa` and at `xa`
      eY : (xa : El (Δ ▹ A [ σ ]Ty))
         → -------------------------------------------------------------------------
           (λ c → WΓ.WTyU (fstSigma (fstSigma (pairSigma {B = B} (σ⁺ xa) c))))
         ≡ (λ c → WΔ.WTyU (fstSigma (fstSigma (pairSigma {B = λ z → B (σ⁺ z)} xa c))))
      eY xa = funExt λ c →
          cong WΓ.WTyU ( WΓ.fst²pair (σ⁺ xa) c
                       ∙ fstPairSigma {B = A} (σ (fstSigma xa)) (sndSigma xa)
                       ∙ cong (λ z → σ (fstSigma z)) (sym (fstPairSigma {B = λ z → B (σ⁺ z)} xa c)))
        ∙ funExt⁻ WTyNatU _

      -- the trees that `supSubU` builds from `(σ ⁺ xa , f)` and from `(xa , f')`
      -- agree, for heterogeneously equal `f` and `f'`
      module _ (xa : El (Δ ▹ A [ σ ]Ty)) (f : El (WΓ.SubtreesTyU (σ⁺ xa))) (f' : El (WΔ.SubtreesTyU xa))
               (h : ⟪ f ⟫ ≡ ⟪ f' ⟫) where

        -- the subtrees of the two nodes agree, over the path `eB` of branchings
        subtreesP : PathP (λ i → El (eB (fstSigma xa) i (sndSigma xa))
                               → 𝕎 (El (A (σ (fstSigma xa)))) (λ a → El (eB (fstSigma xa) i a)))
                          (WΓ.subtrees (σ (fstSigma xa)) (sndSigma xa) (σ⁺ xa) refl f)
                          (WΔ.subtrees (fstSigma xa) (sndSigma xa) xa (ηSigma xa) f')
        subtreesP = funExtDep λ {b} {b'} pb i →
          WIso (A (σ (fstSigma xa))) (eB (fstSigma xa) i) .fun
            (fromHEq (λ i → W (A (σ (fstSigma xa))) (eB (fstSigma xa) i))
              ( substHEq WΓ.WTyU (WΓ.subtreeBase _ _ _ refl b) _
              ∙ appPiHEq (eY xa) h _
              ∙ cong (λ c → ⟪ appPi f' c ⟫)
                     (HEq→≡ ( substHEq B refl b
                            ∙ toHEq pb
                            ∙ sym (substHEq (λ z → B (σ⁺ z)) (ηSigma xa) b')))
              ∙ sym (substHEq WΔ.WTyU (WΔ.subtreeBase _ _ _ (ηSigma xa) b') _))
              i)

        -- the trees of the two nodes agree, heterogeneously
        supHEq : ⟪ WIso (A (σ (fstSigma xa))) (λ a → B (pairSigma (σ (fstSigma xa)) a)) .inv
                     (sup-W (sndSigma xa) (WΓ.subtrees (σ (fstSigma xa)) (sndSigma xa) (σ⁺ xa) refl f)) ⟫
               ≡ ⟪ WIso (A (σ (fstSigma xa))) (λ a → B (σ⁺ (pairSigma (fstSigma xa) a))) .inv
                     (sup-W (sndSigma xa) (WΔ.subtrees (fstSigma xa) (sndSigma xa) xa (ηSigma xa) f')) ⟫
        supHEq = toHEq λ i → WIso (A (σ (fstSigma xa))) (eB (fstSigma xa) i) .inv (sup-W (sndSigma xa) (subtreesP i))

      -- `supSubU` commutes with `σ`
      supSubNatU : {e : WΓ.SubtreesTyU [ σ⁺ ]Ty ≡ WΔ.SubtreesTyU}
                 → ------------------------------------------------------------------------
                   PathP (λ i → El (Δ ▹ A [ σ ]Ty ▹ e i) → El (Γ ▹ WΓ.WTyU))
                         (λ n → WΓ.supSubU (_⁺ {A = WΓ.SubtreesTyU} σ⁺ n)) (λ n → wkWU (WΔ.supSubU n))
      supSubNatU {e} = SigmaMapPathP e λ xa f f' h →
          cong WΓ.supSubU (Sigma-β (λ y v → pairSigma {B = WΓ.SubtreesTyU} (σ⁺ y) v) xa f)
        ∙ WΓ.supSub-split (σ (fstSigma xa)) (sndSigma xa) (σ⁺ xa) refl f
        ∙ wkWU-pair (fstSigma xa) (supHEq xa f f' h)
        ∙ cong wkWU (sym (Sigma-β (λ y f → WΔ.supAt (fstSigma y) (sndSigma y) y (ηSigma y) f) xa f'))

    open W-Structure

    U-W-Structure : W-Structure UCwF U-Π-Structure
    U-W-Structure .WTy                         = WU.WTyU
    U-W-Structure .WTyNat A B σ                = WNat.WTyNatU A B σ
    U-W-Structure .wkW {A = A} {B = B} σ       = WNat.wkWU A B σ
    U-W-Structure .wkW≡ {A = A} {B = B} σ      = WNat.wkWU≡ A B σ
    U-W-Structure .supSub {A = A} {B = B}      = WU.supSubU A B
    U-W-Structure .p∘supSub                    = funExt λ _ → fstPairSigma _ _
    U-W-Structure .supSubNat {A = A} {B = B} σ = WNat.supSubNatU A B σ
    U-W-Structure .branchSub {A = A} {B = B}   = WU.branchSubU A B
    U-W-Structure .p∘branchSub {A = A} {B = B} = funExt λ s → fstPairSigma _ _ ∙ WU.fst²pair A B _ _
    U-W-Structure .q[branchSub] {A = A} {B = B} {f' = f'} H = WU.q[branchSub]U A B {f' = f'} H
    U-W-Structure .isContrWElim A B P m        = WU.isContrWElimU A B P m
