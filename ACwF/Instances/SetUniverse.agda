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
open import ACwF.Unit
open import ACwF.Empty
open import ACwF.Nat
open import ACwF.Bool

open import SetUniverse.Base
open import SetUniverse.Properties

open import Agda.Builtin.Unit

open Iso
open Category

module _ {ℓU ℓEl : Level} {Code : Type ℓU} (U : SetUniverse ℓEl Code) (hasUnitU : hasUnit U) (hasΣU : hasΣ U) where

  open Algebraic
  open SetUniverse U
  open hasUnit hasUnitU
  open hasΣ hasΣU

  module _ where
    open CwF

    UCwF : CwF (UCat U) (ℓ-max ℓU ℓEl) ℓEl
    UCwF .⟨⟩ .fst          = Unit
    UCwF .⟨⟩ .snd _ .fst _ = isContrElUnit .fst
    UCwF .⟨⟩ .snd Γ .snd σ = funExt (λ x → isContrElUnit .snd (σ x))
    UCwF .Ty Γ             = El Γ → Code
    UCwF .isSetTy Γ        = isSet→ isSetCode
    UCwF ._[_]Ty A σ x     = A (σ x)
    UCwF .[id]Ty _         = refl
    UCwF .[][]Ty _ _ _     = refl
    UCwF .Tm Γ A           = (x : El Γ) → El (A x)
    UCwF .isSetTm _ A      = isSetΠ (λ x → isSetEl (A x))
    UCwF ._[_]Tm a σ x     = a (σ x)
    UCwF .[id]Tm _         = refl , refl
    UCwF .[][]Tm _ _ _     = refl , refl
    UCwF ._▹_              = Sigma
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
    UCwF .p⟪⟫ σ a          = funExt λ x → fstPairSigma _ _
    UCwF .q⟪⟫ {A = A} σ a  = (funExt λ x → cong A (fstPairSigma _ _)) , (funExt λ x → sndPairSigma _ _)
    UCwF .⟪⟫∘ σ' σ a (e , pa') i x =
      pairSigma (σ (σ' x)) (ElPathP U {e = λ j → e j x} {e' = refl} (λ j → pa' j x) (~ i))
    UCwF .⟪p,q⟫ A          = funExt λ x → ηSigma _

  module U-Σ
    where

    open Algebraic
    open CwF UCwF

    private
      Σ[]TyU : {Γ Δ : Code} (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : El Δ → El Γ)
             → (λ x → Sigma (A (σ x)) λ y → B (pairSigma (σ x) y))
             ≡ (λ x → Sigma (A (σ x)) λ y → (B [ σ ⁺ ]Ty) (pairSigma x y))
      Σ[]TyU A B σ =
        funExt λ x → cong (Sigma (A (σ x)))
                          (funExt λ y → cong B (cong₂ pairSigma (cong σ (sym (fstPairSigma _ _)))
                                                                (symP (sndPairSigma _ _))))

    U-Σ-Structure : Σ-Structure UCwF
    U-Σ-Structure .Σ-Structure.ΣTy A B x =
      Sigma (A x) λ y → B (pairSigma x y)
    U-Σ-Structure .Σ-Structure.Σ[]Ty = Σ[]TyU
    U-Σ-Structure .Σ-Structure.ΣTmIso A B =
      compIso (codomainIsoDep (λ _ → SigmaIso _ _)) Σ-Π-Iso
    U-Σ-Structure .Σ-Structure.pair[]Tm {A = A} {B} a b σ (_ , pb') =
      Σ[]TyU A B σ ,
      funExt λ x → congP (λ _ z → uncurry pairSigma (a (σ x) , z))
                         (ElPathP U {e' = cong B (cong₂ pairSigma (cong σ (sym (fstPairSigma x (a (σ x)))))
                                                                   (symP (sndPairSigma x (a (σ x)))))}
                                     (funExt⁻ pb' x))

  module U-Π (hasΠU : hasΠ U) where
    open hasΠ hasΠU
    open Algebraic
    open CwF UCwF

    private
      Π[]TyU : {Γ Δ : Code} (A : Ty Γ) (B : Ty (Γ ▹ A)) (σ : El Δ → El Γ)
             → (λ x → Pi (A (σ x)) λ y → B (pairSigma (σ x) y))
             ≡ (λ x → Pi (A (σ x)) λ y → (B [ σ ⁺ ]Ty) (pairSigma x y))
      Π[]TyU A B σ =
        funExt (λ x → cong (Pi (A (σ x)))
                           (funExt (λ y → cong B (cong₂ pairSigma (cong σ (sym (fstPairSigma x y)))
                                                                  (symP (sndPairSigma x y))))))

    U-Π-Structure : Π-Structure UCwF
    U-Π-Structure .Π-Structure.ΠTy A B x =
      Pi (A x) (λ y → B (pairSigma x y))
    U-Π-Structure .Π-Structure.Π[]Ty = Π[]TyU
    U-Π-Structure .Π-Structure.ΠTmIso {Γ} A B =
      ((a : El Γ) → El (Pi (A a) (λ y → B (pairSigma a y))))           Iso⟨ codomainIsoDep (λ x → PiIso (A x) (λ y → B (pairSigma x y))) ⟩
      (∀ a b → El (B (pairSigma a b)))                                 Iso⟨ invIso curryIso ⟩
      (((a , b) : Σ (El Γ) (λ z → El (A z))) → El (B (pairSigma a b))) Iso⟨ invIso (domIsoDep (invIso (SigmaIso _ _))) ⟩
      (((x : El (Sigma Γ A)) → El (B x)))                              ∎Iso
    U-Π-Structure .Π-Structure.lam[]Tm {A = A} {B} M σ =
      Π[]TyU A B σ ,
      λ i x → lamPi
        (λ y → M (pairSigma (σ (fstPairSigma x y (~ i)))
                            (sndPairSigma {B = A [ σ ]Ty} x y (~ i))))

  module U-Eq (hasEqU : hasEq U) where
    open hasEq hasEqU
    open Algebraic
    open CwF UCwF

    U-Eq-Structure : Eq-Structure UCwF
    U-Eq-Structure .Eq-Structure.EqTy A a b x      = Eq (A x) (a x) (b x)
    U-Eq-Structure .Eq-Structure.Eq[]Ty _ _ _ _    = refl
    U-Eq-Structure .Eq-Structure.EqTmIso {Γ} A a b =
      ((x : El Γ) → El (Eq (A x) (a x) (b x))) Iso⟨ codomainIsoDep (λ x → EqIso (A x) (a x) (b x)) ⟩
      ((x : El Γ) → a x ≡ b x)                 Iso⟨ funExtIso ⟩
      a ≡ b                                  ∎Iso
    U-Eq-Structure .Eq-Structure.eqIntro[]Tm _ _ = refl , refl

  module U-⊥ (has⊥U : has⊥ U) where
    open has⊥ has⊥U
    U-⊥-Structure : ⊥-Structure UCwF
    U-⊥-Structure .⊥-Structure.⊥Ty _            = Empty
    U-⊥-Structure .⊥-Structure.⊥[]Ty _          = refl
    U-⊥-Structure .⊥-Structure.q⊥ _             = sndSigma
    U-⊥-Structure .⊥-Structure.q⊥≡q _           = refl , refl
    U-⊥-Structure .⊥-Structure.⊥-elim _ x       = ⊥.rec (EmptyIso .fun (sndSigma x))
    U-⊥-Structure .⊥-Structure.⊥-elim[]Tm _ _   =
      funExt λ x → ⊥.rec (EmptyIso .fun (sndSigma x))

  module U-Unit where
    U-Unit-Structure : Unit-Structure UCwF
    U-Unit-Structure .Unit-Structure.UnitTy _             = Unit
    U-Unit-Structure .Unit-Structure.Unit[]Ty _           = refl
    U-Unit-Structure .Unit-Structure.UnitTmIso .fun _     = tt
    U-Unit-Structure .Unit-Structure.UnitTmIso .inv _ _   = isContrElUnit .fst
    U-Unit-Structure .Unit-Structure.UnitTmIso .sec _     = refl
    U-Unit-Structure .Unit-Structure.UnitTmIso .ret a i x = isContrElUnit .snd (a x) i
    U-Unit-Structure .Unit-Structure.unit[]Tm _           = refl , refl

  module U-Nat (hasℕU : hasℕ U) where
    open hasℕ hasℕU
    open Algebraic
    open CwF UCwF

    private
      NTy : {Γ : Code} → El Γ → Code
      NTy _ = Nat

      -- the code of the pair (γ , k)
      c : {Γ : Code} → El Γ → ℕ → El (Sigma Γ NTy)
      c γ k = pairSigma γ (NatIso .inv k)

      -- (γ , n) ↦ (γ , suc n)
      sucS : {Γ : Code} → El (Sigma Γ NTy) → El (Sigma Γ NTy)
      sucS s = c (fstSigma s) (suc (NatIso .fun (sndSigma s)))

      infixr 30 _∙El_
      _∙El_ : {X Y Z : Code} {p : X ≡ Y} {q : Y ≡ Z} {x : El X} {y : El Y} {z : El Z}
            → PathP (λ i → El (p i)) x y → PathP (λ i → El (q i)) y z
            → PathP (λ i → El ((p ∙ q) i)) x z
      _∙El_ = compPathP' {B = El}

      -- every element of `Γ ▹ Nat` is a pair, determined by its components
      c-surj : {Γ : Code} (s : El (Sigma Γ NTy)) → c (fstSigma s) (NatIso .fun (sndSigma s)) ≡ s
      c-surj s = cong (pairSigma (fstSigma s)) (NatIso .ret (sndSigma s)) ∙ ηSigma s

      c-fst : {Γ : Code} (γ : El Γ) (k : ℕ) → fstSigma (c γ k) ≡ γ
      c-fst γ k = fstPairSigma γ _

      c-snd : {Γ : Code} (γ : El Γ) (k : ℕ) → NatIso .fun (sndSigma (c γ k)) ≡ k
      c-snd γ k = cong (NatIso .fun) (sndPairSigma {B = NTy} γ (NatIso .inv k)) ∙ NatIso .sec k

      -- extending a function defined at `c γ k` to all of `Γ ▹ Nat`
      module _ {Γ : Code} (P : El (Sigma Γ NTy) → Code) (f : (γ : El Γ) (k : ℕ) → El (P (c γ k))) where

        extNat : (s : El (Sigma Γ NTy)) → El (P s)
        extNat = extIso hasΣU NatIso P f

        extNat-c : (γ : El Γ) (k : ℕ) {s : El (Sigma Γ NTy)} (π : c γ k ≡ s)
                 → PathP (λ i → El (P (π i))) (f γ k) (extNat s)
        extNat-c = extIso-c hasΣU NatIso P f

      -- the eliminator, by recursion on ℕ at pairs
      module _ {Γ : Code} (A : El (Sigma Γ NTy) → Code)
               (Az : (γ : El Γ) → El (A (c γ zero)))
               (As : (w : El (Sigma (Sigma Γ NTy) A)) → El (A (sucS (fstSigma w)))) where

        πs : (γ : El Γ) (k : ℕ) (a : El (A (c γ k)))
           → sucS (fstSigma (pairSigma {B = A} (c γ k) a)) ≡ c γ (suc k)
        πs γ k a = cong sucS (fstPairSigma (c γ k) a)
                 ∙ cong₂ (λ γ' k' → c γ' (suc k')) (c-fst γ k) (c-snd γ k)

        rec : (γ : El Γ) (k : ℕ) → El (A (c γ k))
        rec γ zero    = Az γ
        rec γ (suc k) = subst (λ x → El (A x)) (πs γ k (rec γ k)) (As (pairSigma (c γ k) (rec γ k)))

        elim : (s : El (Sigma Γ NTy)) → El (A s)
        elim = extNat A rec

        -- β for the successor
        elimβ-sTy : (n : (γ : El Γ) → El Nat) (γ : El Γ)
                  → A (sucS (fstSigma (pairSigma {B = A} (pairSigma γ (n γ)) (elim (pairSigma γ (n γ))))))
                  ≡ A (sucS (pairSigma γ (n γ)))
        elimβ-sTy n γ = cong (λ s → A (sucS s)) (fstPairSigma _ _)

        elimβ-s : (n : (γ : El Γ) → El Nat) (γ : El Γ)
                → PathP (λ i → El (elimβ-sTy n γ i))
                        (As (pairSigma (pairSigma γ (n γ)) (elim (pairSigma γ (n γ)))))
                        (elim (sucS (pairSigma γ (n γ))))
        elimβ-s n γ = ElPathP U (symP P2 ∙El P3 ∙El P4)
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
      module _ {Γ Δ : Code} (A : El (Sigma Γ NTy) → Code)
               (Az : (γ : El Γ) → El (A (c γ zero)))
               (As : (w : El (Sigma (Sigma Γ NTy) A)) → El (A (sucS (fstSigma w))))
               (σ : El Δ → El Γ) where

        σ⁺ : El (Sigma Δ NTy) → El (Sigma Γ NTy)
        σ⁺ x = pairSigma (σ (fstSigma x)) (sndSigma x)

        A' : El (Sigma Δ NTy) → Code
        A' x = A (σ⁺ x)

        elim[] : (Az' : (δ : El Δ) → El (A' (c δ zero)))
                 (As' : (w : El (Sigma (Sigma Δ NTy) A')) → El (A' (sucS (fstSigma w))))
                 (Z : (δ : El Δ) → A (c (σ δ) zero) ≡ A' (c δ zero))
                 (hz : (δ : El Δ) → PathP (λ i → El (Z δ i)) (Az (σ δ)) (Az' δ))
                 (S : (w : El (Sigma (Sigma Δ NTy) A'))
                    → A (sucS (fstSigma (pairSigma {B = A} (σ⁺ (fstSigma w)) (sndSigma w))))
                    ≡ A' (sucS (fstSigma w)))
                 (hs : (w : El (Sigma (Sigma Δ NTy) A'))
                     → PathP (λ i → El (S w i)) (As (pairSigma (σ⁺ (fstSigma w)) (sndSigma w))) (As' w))
                 (s : El (Sigma Δ NTy))
               → elim A Az As (σ⁺ s) ≡ elim A' Az' As' s
        elim[] Az' As' Z hz S hs s =
          ElPathP U (symP P5 ∙El R (fstSigma s) (NatIso .fun (sndSigma s)) ∙El P6)
          where
            ρ : (δ : El Δ) (k : ℕ) → c (σ δ) k ≡ σ⁺ (c δ k)
            ρ δ k = cong₂ (pairSigma {B = NTy}) (cong σ (sym (c-fst δ k)))
                          (sym (sndPairSigma {B = NTy} δ (NatIso .inv k)))

            R : (δ : El Δ) (k : ℕ)
              → PathP (λ i → El (A (ρ δ k i))) (rec A Az As (σ δ) k) (rec A' Az' As' δ k)
            R δ zero    = ElPathP U (hz δ)
            R δ (suc k) = ElPathP U (symP F1 ∙El Q1 ∙El Q2 ∙El hs w' ∙El F2)
              where
                w' : El (Sigma (Sigma Δ NTy) A')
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
    U-Nat-Structure .Nat-Structure.NatTy _      = Nat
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

  module U-Bool (hasBoolU : hasBool U) where
    open hasBool hasBoolU
    open Algebraic
    open CwF UCwF

    private
      BTy : {Γ : Code} → El Γ → Code
      BTy _ = Boo

      -- the code of the pair (γ , b)
      cB : {Γ : Code} → El Γ → Bool → El (Sigma Γ BTy)
      cB γ b = pairSigma γ (BooIso .inv b)

      infixr 30 _∙El_
      _∙El_ : {X Y Z : Code} {p : X ≡ Y} {q : Y ≡ Z} {x : El X} {y : El Y} {z : El Z}
            → PathP (λ i → El (p i)) x y → PathP (λ i → El (q i)) y z
            → PathP (λ i → El ((p ∙ q) i)) x z
      _∙El_ = compPathP' {B = El}

      -- the eliminator: by cases at `cB γ b`, extended along `BooIso` and `ηSigma`
      module _ {Γ : Code} (A : El (Sigma Γ BTy) → Code)
               (t : (γ : El Γ) → El (A (cB γ true)))
               (f : (γ : El Γ) → El (A (cB γ false))) where

        cases : (γ : El Γ) (b : Bool) → El (A (cB γ b))
        cases γ true  = t γ
        cases γ false = f γ

        elimB : (s : El (Sigma Γ BTy)) → El (A s)
        elimB = extIso hasΣU BooIso A cases

        elimB-c : (γ : El Γ) (b : Bool) {s : El (Sigma Γ BTy)} (π : cB γ b ≡ s)
                → PathP (λ i → El (A (π i))) (cases γ b) (elimB s)
        elimB-c = extIso-c hasΣU BooIso A cases

      -- the motive substituted along `σ ⁺Bool`
      subB : {Γ Δ : Code} (A : El (Sigma Γ BTy) → Code) (σ : El Δ → El Γ) → El (Sigma Δ BTy) → Code
      subB A σ s = A (pairSigma (σ (fstSigma s)) (sndSigma s))

      -- stability of the eliminator under `σ ⁺Bool`, given the substituted
      -- cases related to the original ones over any paths of codes
      module _ {Γ Δ : Code} (A : El (Sigma Γ BTy) → Code)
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

        elimB[] : (s : El (Sigma Δ BTy))
                → elimB A t f (pairSigma (σ (fstSigma s)) (sndSigma s)) ≡ elimB A' t' f' s
        elimB[] s = ElPathP U {e' = refl} (symP (elimB-c A t f (σ δ) b ρ) ∙El cs b ∙El elimB-c A' t' f' δ b π)
          where
            δ : El Δ
            δ = fstSigma s

            b : Bool
            b = BooIso .fun (sndSigma s)

            ρ : cB (σ δ) b ≡ pairSigma (σ δ) (sndSigma s)
            ρ = cong (pairSigma (σ δ)) (BooIso .ret (sndSigma s))

            π : cB δ b ≡ s
            π = cong (pairSigma δ) (BooIso .ret (sndSigma s)) ∙ ηSigma s

            E : (b : Bool) → A (cB (σ δ) b) ≡ A' (cB δ b)
            E true  = et δ
            E false = ef δ

            cs : (b : Bool) → PathP (λ i → El (E b i)) (cases A t f (σ δ) b) (cases A' t' f' δ b)
            cs true  = pt δ
            cs false = pf δ

    U-Bool-Structure : Bool-Structure UCwF
    U-Bool-Structure .Bool-Structure.BoolTy _       = Boo
    U-Bool-Structure .Bool-Structure.Bool[]Ty _     = refl
    U-Bool-Structure .Bool-Structure.Btrue _        = BooIso .inv true
    U-Bool-Structure .Bool-Structure.Bfalse _       = BooIso .inv false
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
