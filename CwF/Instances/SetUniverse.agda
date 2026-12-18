-- The CwF of a set universe
--
-- Contexts are codes, types are families of codes and terms are sections.
-- This is the construction of CwF.Instances.IterativeSets for an arbitrary
-- set universe.  The type formers of a set universe are weak (the elements
-- of a code are only isomorphic to the type it stands for), so the laws do
-- not hold by refl here: they go through the isomorphisms.
module CwF.Instances.SetUniverse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Function
open import Cubical.Foundations.Powerset using (_∈_)

open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Bool using (Bool ; true ; false)

open import CwF.Base
open import CwF.Sigma
open import CwF.Pi
open import CwF.Eq
open import CwF.Id
open import CwF.EqToId
open import CwF.Unit
open import CwF.Empty
open import CwF.Nat
open import CwF.Bool
open import CwF.Models

open import SetUniverse.Base
open import SetUniverse.Properties

open Algebraic
open Iso

module _ {ℓU ℓEl : Level} (SU : SetUniverse ℓU ℓEl) (hasUnitSU : hasUnit SU) (hasΣSU : hasΣ SU)
         where

  open SetUniverse SU
  open hasUnit hasUnitSU
  open hasΣ hasΣSU
  open ElPath SU

  private
    variable
      Γ Δ : U

    -- pairing after a map is the map applied to the components of a pair
    pair⁺ : (σ : El Δ → El Γ) {B : El Γ → U} (x : El Δ) (y : El (B (σ x)))
          → let s = pairSigma {B = B ∘ σ} x y in
            pairSigma {B = B} (σ x) y ≡ pairSigma (σ (fstSigma s)) (sndSigma s)
    pair⁺ σ x y = cong₂ pairSigma (cong σ (sym (fstPairSigma x y))) (symP (sndPairSigma x y))

  UCwF : CwF (UCat SU) (ℓ-max ℓU ℓEl) ℓEl
  UCwF .CwF.⟨⟩ .fst          = UnitU
  UCwF .CwF.⟨⟩ .snd _ .fst _ = isContrElUnit .fst
  UCwF .CwF.⟨⟩ .snd _ .snd σ = funExt (λ x → isContrElUnit .snd (σ x))
  UCwF .CwF.Ty Γ             = El Γ → U
  UCwF .CwF.isSetTy _        = isSet→ isSetU
  UCwF .CwF._[_]Ty A σ x     = A (σ x)
  UCwF .CwF.[id]Ty _         = refl
  UCwF .CwF.[][]Ty _ _ _     = refl
  UCwF .CwF.Tm Γ A           = (x : El Γ) → El (A x)
  UCwF .CwF.isSetTm _ A      = isSetΠ (λ x → isSetEl (A x))
  UCwF .CwF._[_]Tm a σ x     = a (σ x)
  UCwF .CwF.[id]Tm _         = refl , refl
  UCwF .CwF.[][]Tm _ _ _     = refl , refl
  UCwF .CwF._▹_              = SigmaU
  UCwF .CwF.p                = fstSigma
  UCwF .CwF.q                = sndSigma
  UCwF .CwF._⁺ σ s           = pairSigma (σ (fstSigma s)) (sndSigma s)
  UCwF .CwF.⟨_⟩ a x          = pairSigma x (a x)
  UCwF .CwF.⟨⟩∘ a σ          = funExt (λ x → pair⁺ σ x (a (σ x)))
  UCwF .CwF.p⁺∘⟨q⟩≡id        =
    funExt (λ _ → cong₂ pairSigma (cong fstSigma (fstPairSigma _ _)) (sndPairSigma _ _) ∙ ηSigma _)
  UCwF .CwF.∘⁺ _ τ           = funExt (λ _ → pair⁺ τ _ _)
  UCwF .CwF.id⁺              = funExt (λ _ → ηSigma _)
  UCwF .CwF.p∘⁺ _            = funExt (λ _ → fstPairSigma _ _)
  UCwF .CwF.q[⁺]Tm {A = A} _ =
    funExt (λ _ → cong A (fstPairSigma _ _)) , funExt (λ _ → sndPairSigma _ _)
  UCwF .CwF.p∘⟨⟩≡id _        = funExt (λ _ → fstPairSigma _ _)
  UCwF .CwF.q[⟨⟩]Tm {A = A} _ =
    funExt (λ _ → cong A (fstPairSigma _ _)) , funExt (λ _ → sndPairSigma _ _)
  UCwF .CwF.⟪_,_⟫ σ a x      = pairSigma (σ x) (a x)
  UCwF .CwF.⟪⟫≡⁺∘⟨⟩ σ a      = funExt (λ x → pair⁺ σ x (a x))

  open CwF UCwF

  private
    -- equalities of terms are pointwise equalities of elements
    funExtTm : {A B : Ty Γ} {a : Tm Γ A} {b : Tm Γ B} → ((x : El Γ) → a x ≡El b x) → a ≡Tm b
    funExtTm h = (λ i x → h x .fst i) , (λ i x → h x .snd i)

    appTm : {A B : Ty Γ} {a : Tm Γ A} {b : Tm Γ B} → a ≡Tm b → (x : El Γ) → a x ≡El b x
    appTm (e , h) x = (λ i → e i x) , (λ i → h i x)

  -- | Σ-types

  U-Σ-Structure : Σ-Structure UCwF
  U-Σ-Structure .Σ-Structure.ΣTy A B x = SigmaU (A x) (λ y → B (pairSigma x y))
  U-Σ-Structure .Σ-Structure.Σ[]Ty A B σ =
    funExt (λ x → cong (SigmaU (A (σ x))) (funExt (λ y → cong B (pair⁺ σ x y))))
  U-Σ-Structure .Σ-Structure.ΣTmIso A B =
    compIso (codomainIsoDep (λ _ → SigmaIso _ _)) Σ-Π-Iso
  U-Σ-Structure .Σ-Structure.pair[]Tm {B = B} a b σ pb =
    U-Σ-Structure .Σ-Structure.Σ[]Ty _ B σ ,
    funExt (λ x → congP (λ _ → pairSigma (a (σ x)))
                        (≡El→PathP (appTm pb x) (cong B (pair⁺ σ x (a (σ x))))))

  -- | Π-types

  module _ (hasΠSU : hasΠ SU) where

    open hasΠ hasΠSU

    U-Π-Structure : Π-Structure UCwF
    U-Π-Structure .Π-Structure.ΠTy A B x = PiU (A x) (λ y → B (pairSigma x y))
    U-Π-Structure .Π-Structure.Π[]Ty A B σ =
      funExt (λ x → cong (PiU (A (σ x))) (funExt (λ y → cong B (pair⁺ σ x y))))
    U-Π-Structure .Π-Structure.ΠTmIso {Γ} A B =
      compIso (codomainIsoDep (λ x → PiIso (A x) (λ y → B (pairSigma x y))))
              (compIso (invIso curryIso) (invIso (domIsoDep (invIso (SigmaIso _ _)))))
    U-Π-Structure .Π-Structure.lam[]Tm {B = B} f σ =
      U-Π-Structure .Π-Structure.Π[]Ty _ B σ , (λ i x → lamPi (λ y → f (pair⁺ σ x y i)))

  -- | Equality types, and identity types from them

  module _ (hasEqSU : hasEq SU) where

    open hasEq hasEqSU

    U-Eq-Structure : Eq-Structure UCwF
    U-Eq-Structure .Eq-Structure.EqTy A a b x   = EqU (A x) (a x) (b x)
    U-Eq-Structure .Eq-Structure.Eq[]Ty _ _ _ _ = refl
    U-Eq-Structure .Eq-Structure.EqTmIso A a b  =
      compIso (codomainIsoDep (λ x → EqIso (A x) (a x) (b x))) funExtIso
    U-Eq-Structure .Eq-Structure.eqIntro[]Tm _ _ = refl , refl

    U-Id-Structure : Id-Structure UCwF
    U-Id-Structure = Eq→Id U-Eq-Structure

  -- | The empty type

  module _ (has⊥SU : has⊥ SU) where

    open has⊥ has⊥SU

    U-⊥-Structure : ⊥-Structure UCwF
    U-⊥-Structure .⊥-Structure.⊥Ty _          = EmptyU
    U-⊥-Structure .⊥-Structure.⊥[]Ty _        = refl
    U-⊥-Structure .⊥-Structure.q⊥ _           = q
    U-⊥-Structure .⊥-Structure.q⊥≡q _         = refl , refl
    U-⊥-Structure .⊥-Structure.⊥-elim _ x     = ⊥.rec (EmptyIso .fun (sndSigma x))
    U-⊥-Structure .⊥-Structure.⊥-elim[]Tm _ _ = funExt (λ x → ⊥.rec (EmptyIso .fun (sndSigma x)))

  -- | The unit type

  U-Unit-Structure : Unit-Structure UCwF
  U-Unit-Structure .Unit-Structure.UnitTy _             = UnitU
  U-Unit-Structure .Unit-Structure.Unit[]Ty _           = refl
  U-Unit-Structure .Unit-Structure.UnitTmIso .fun _     = tt
  U-Unit-Structure .Unit-Structure.UnitTmIso .inv _ _   = isContrElUnit .fst
  U-Unit-Structure .Unit-Structure.UnitTmIso .sec _     = refl
  U-Unit-Structure .Unit-Structure.UnitTmIso .ret a i x = isContrElUnit .snd (a x) i
  U-Unit-Structure .Unit-Structure.unit[]Tm _           = refl , refl

  -- | The booleans
  --
  -- The eliminator is given by cases at the pairs `(γ , b)` and extended to
  -- all elements of `Γ ▹ Bool` along the isomorphisms.

  module _ (hasBoolSU : hasBool SU) where

    open hasBool hasBoolSU

    private
      BTy : Ty Γ
      BTy _ = BoolU

      -- the pair (γ , b)
      cB : El Γ → Bool → El (Γ ▹ BTy)
      cB γ b = pairSigma γ (BoolIso .inv b)

      module ElimB (A : Ty (Γ ▹ BTy)) (t : (γ : El Γ) → El (A (cB γ true)))
                   (f : (γ : El Γ) → El (A (cB γ false))) where

        cases : (γ : El Γ) (b : Bool) → El (A (cB γ b))
        cases γ true  = t γ
        cases γ false = f γ

        elim : Tm (Γ ▹ BTy) A
        elim = extIso hasΣSU BoolIso A cases

        -- at a pair the eliminator is given by the cases
        elim-c : (γ : El Γ) (b : Bool) {s : El (Γ ▹ BTy)} (π : cB γ b ≡ s) → cases γ b ≡El elim s
        elim-c γ b π = pathEl (extIso-c hasΣSU BoolIso A cases γ b π)

      -- stability under substitution, given the substituted cases
      module _ (A : Ty (Γ ▹ BTy)) (t : (γ : El Γ) → El (A (cB γ true)))
               (f : (γ : El Γ) → El (A (cB γ false))) (σ : El Δ → El Γ) where

        private
          σ⁺ : El (Δ ▹ BTy) → El (Γ ▹ BTy)
          σ⁺ s = pairSigma (σ (fstSigma s)) (sndSigma s)

          module E = ElimB A t f

        elim[] : (t' : (δ : El Δ) → El (A (σ⁺ (cB δ true))))
                 (f' : (δ : El Δ) → El (A (σ⁺ (cB δ false))))
               → ((δ : El Δ) → t (σ δ) ≡El t' δ) → ((δ : El Δ) → f (σ δ) ≡El f' δ)
               → (s : El (Δ ▹ BTy)) → E.elim (σ⁺ s) ≡ ElimB.elim (A ∘ σ⁺) t' f' s
        elim[] t' f' pt pf s =
          ≡El→≡ (symEl (E.elim-c (σ δ) b ρ) ∙El cs b ∙El E'.elim-c δ b π)
          where
            module E' = ElimB (A ∘ σ⁺) t' f'

            δ = fstSigma s
            b = BoolIso .fun (sndSigma s)

            ρ : cB (σ δ) b ≡ σ⁺ s
            ρ = cong (pairSigma (σ δ)) (BoolIso .ret (sndSigma s))

            π : cB δ b ≡ s
            π = cong (pairSigma δ) (BoolIso .ret (sndSigma s)) ∙ ηSigma s

            cs : (b : Bool) → E.cases (σ δ) b ≡El E'.cases δ b
            cs true  = pt δ
            cs false = pf δ

    U-Bool-Structure : Bool-Structure UCwF
    U-Bool-Structure .Bool-Structure.BoolTy          = BTy
    U-Bool-Structure .Bool-Structure.Bool[]Ty _      = refl
    U-Bool-Structure .Bool-Structure.Btrue _         = BoolIso .inv true
    U-Bool-Structure .Bool-Structure.Bfalse _        = BoolIso .inv false
    U-Bool-Structure .Bool-Structure.Btrue[]Tm _     = refl , refl
    U-Bool-Structure .Bool-Structure.Bfalse[]Tm _    = refl , refl
    U-Bool-Structure .Bool-Structure.qBool _         = q
    U-Bool-Structure .Bool-Structure.qBool≡q _       = refl , refl
    U-Bool-Structure .Bool-Structure.Bool-elim A tf  = ElimB.elim A (tf .fst) (tf .snd)
    U-Bool-Structure .Bool-Structure.Bool-elimβ A tf =
      ΣPathP ( funExt (λ γ → sym (≡El→≡ (E.elim-c γ true refl)))
             , funExt (λ γ → sym (≡El→≡ (E.elim-c γ false refl))))
      where module E = ElimB A (tf .fst) (tf .snd)
    U-Bool-Structure .Bool-Structure.Bool-elim[]Tm A tf σ {tf'} pt pf =
      funExt (elim[] A (tf .fst) (tf .snd) σ (tf' .fst) (tf' .snd) (appTm pt) (appTm pf))

  -- | The natural numbers
  --
  -- The eliminator is given by recursion at the pairs `(γ , k)` and extended
  -- to all elements of `Γ ▹ Nat` along the isomorphisms.

  module _ (hasℕSU : hasℕ SU) where

    open hasℕ hasℕSU

    private
      NTy : Ty Γ
      NTy _ = NatU

      -- the pair (γ , k)
      c : El Γ → ℕ → El (Γ ▹ NTy)
      c γ k = pairSigma γ (NatIso .inv k)

      -- (γ , n) ↦ (γ , suc n)
      sucS : El (Γ ▹ NTy) → El (Γ ▹ NTy)
      sucS s = c (fstSigma s) (suc (NatIso .fun (sndSigma s)))

      -- every element of `Γ ▹ Nat` is a pair, determined by its components
      c-surj : (s : El (Γ ▹ NTy)) → c (fstSigma s) (NatIso .fun (sndSigma s)) ≡ s
      c-surj s = cong (pairSigma (fstSigma s)) (NatIso .ret (sndSigma s)) ∙ ηSigma s

      c-fst : (γ : El Γ) (k : ℕ) → fstSigma (c γ k) ≡ γ
      c-fst γ k = fstPairSigma γ _

      c-snd : (γ : El Γ) (k : ℕ) → NatIso .fun (sndSigma (c γ k)) ≡ k
      c-snd γ k = cong (NatIso .fun) (sndPairSigma {B = NTy} γ (NatIso .inv k)) ∙ NatIso .sec k

      module Elim (A : Ty (Γ ▹ NTy)) (Az : (γ : El Γ) → El (A (c γ zero)))
                  (As : (w : El (Γ ▹ NTy ▹ A)) → El (A (sucS (fstSigma w)))) where

        πs : (γ : El Γ) (k : ℕ) (a : El (A (c γ k)))
           → sucS (fstSigma (pairSigma {B = A} (c γ k) a)) ≡ c γ (suc k)
        πs γ k a = cong sucS (fstPairSigma (c γ k) a)
                 ∙ cong₂ (λ γ' k' → c γ' (suc k')) (c-fst γ k) (c-snd γ k)

        rec : (γ : El Γ) (k : ℕ) → El (A (c γ k))
        rec γ zero    = Az γ
        rec γ (suc k) = subst (λ x → El (A x)) (πs γ k (rec γ k)) (As (pairSigma (c γ k) (rec γ k)))

        rec-suc : (γ : El Γ) (k : ℕ) → As (pairSigma (c γ k) (rec γ k)) ≡El rec γ (suc k)
        rec-suc γ k = pathEl (subst-filler (λ x → El (A x)) (πs γ k (rec γ k)) _)

        elim : Tm (Γ ▹ NTy) A
        elim = extIso hasΣSU NatIso A rec

        -- at a pair the eliminator is given by the recursion
        elim-c : (γ : El Γ) (k : ℕ) {s : El (Γ ▹ NTy)} (π : c γ k ≡ s) → rec γ k ≡El elim s
        elim-c γ k π = pathEl (extIso-c hasΣSU NatIso A rec γ k π)

        -- β for the successor
        elimβ-s : (n : Tm Γ NTy) (γ : El Γ)
                → As (pairSigma (pairSigma γ (n γ)) (elim (pairSigma γ (n γ))))
                ≡El elim (sucS (pairSigma γ (n γ)))
        elimβ-s n γ =
              symEl (pathEl (cong As (cong₂ pairSigma π0 e0)))
          ∙El rec-suc γ k ∙El elim-c γ (suc k) π1
          where
            k = NatIso .fun (n γ)

            π0 : c γ k ≡ pairSigma γ (n γ)
            π0 = cong (pairSigma γ) (NatIso .ret (n γ))

            e0 : PathP (λ i → El (A (π0 i))) (rec γ k) (elim (pairSigma γ (n γ)))
            e0 = ≡El→PathP (elim-c γ k π0) _

            π1 : c γ (suc k) ≡ sucS (pairSigma γ (n γ))
            π1 = cong₂ (λ γ' k' → c γ' (suc k')) (sym (fstPairSigma γ (n γ)))
                       (cong (NatIso .fun) (sym (sndPairSigma {B = NTy} γ (n γ))))

      -- stability under substitution, given the substituted cases
      module _ (A : Ty (Γ ▹ NTy)) (Az : (γ : El Γ) → El (A (c γ zero)))
               (As : (w : El (Γ ▹ NTy ▹ A)) → El (A (sucS (fstSigma w))))
               (σ : El Δ → El Γ) where

        private
          σ⁺ : El (Δ ▹ NTy) → El (Γ ▹ NTy)
          σ⁺ s = pairSigma (σ (fstSigma s)) (sndSigma s)

          module E = Elim A Az As

        elim[] : (Az' : (δ : El Δ) → El (A (σ⁺ (c δ zero))))
                 (As' : (w : El (Δ ▹ NTy ▹ (A ∘ σ⁺))) → El (A (σ⁺ (sucS (fstSigma w)))))
               → ((δ : El Δ) → Az (σ δ) ≡El Az' δ)
               → ((w : El (Δ ▹ NTy ▹ (A ∘ σ⁺)))
                  → As (pairSigma (σ⁺ (fstSigma w)) (sndSigma w)) ≡El As' w)
               → (s : El (Δ ▹ NTy)) → E.elim (σ⁺ s) ≡ Elim.elim (A ∘ σ⁺) Az' As' s
        elim[] Az' As' hz hs s =
          ≡El→≡ (   symEl (E.elim-c (σ δ₀) k₀ (ρ δ₀ k₀ ∙ cong σ⁺ (c-surj s)))
                ∙El R δ₀ k₀ ∙El E'.elim-c δ₀ k₀ (c-surj s))
          where
            module E' = Elim (A ∘ σ⁺) Az' As'

            δ₀ = fstSigma s
            k₀ = NatIso .fun (sndSigma s)

            ρ : (δ : El Δ) (k : ℕ) → c (σ δ) k ≡ σ⁺ (c δ k)
            ρ δ k = cong₂ (pairSigma {B = NTy}) (cong σ (sym (c-fst δ k)))
                          (sym (sndPairSigma {B = NTy} δ (NatIso .inv k)))

            -- the two recursions agree
            R : (δ : El Δ) (k : ℕ) → E.rec (σ δ) k ≡El E'.rec δ k
            R δ zero    = hz δ
            R δ (suc k) =
                  symEl (E.rec-suc (σ δ) k)
              ∙El pathEl (cong As (cong₂ pairSigma (ρ δ k) (≡El→PathP (R δ k) _)))
              ∙El pathEl (cong As (pair⁺ σ⁺ (c δ k) (E'.rec δ k)))
              ∙El hs (pairSigma (c δ k) (E'.rec δ k))
              ∙El E'.rec-suc δ k

    U-Nat-Structure : Nat-Structure UCwF
    U-Nat-Structure .Nat-Structure.NatTy         = NTy
    U-Nat-Structure .Nat-Structure.Nat[]Ty _     = refl
    U-Nat-Structure .Nat-Structure.Nzero _       = NatIso .inv zero
    U-Nat-Structure .Nat-Structure.Nzero[]Tm _   = refl , refl
    U-Nat-Structure .Nat-Structure.qNat _        = q
    U-Nat-Structure .Nat-Structure.qNat≡q _      = refl , refl
    U-Nat-Structure .Nat-Structure.Nsuc s        = NatIso .inv (suc (NatIso .fun (sndSigma s)))
    U-Nat-Structure .Nat-Structure.Nsuc[]Tm _    =
      refl ,
      funExt (λ _ → cong (λ n → NatIso .inv (suc (NatIso .fun n))) (sndPairSigma {B = NTy} _ _))
    U-Nat-Structure .Nat-Structure.Nat-elim      = Elim.elim
    U-Nat-Structure .Nat-Structure.Nat-elimβ-z A Az As =
      funExt (λ γ → sym (≡El→≡ (Elim.elim-c A Az As γ zero refl)))
    U-Nat-Structure .Nat-Structure.Nat-elimβ-s A Az As n =
      funExtTm (Elim.elimβ-s A Az As n)
    U-Nat-Structure .Nat-Structure.Nat-elim[]Tm A Az As σ {Az'} pz {As'} ps =
      funExt (elim[] A Az As σ Az' As' (appTm pz) (appTm ps))

  -- | Booleans and natural numbers in a universe of propositions
  --
  -- If all the types of the universe are propositions then it does not
  -- contain the booleans or the natural numbers, but the unit type models
  -- both: all the laws for the eliminators are equations between terms, which
  -- hold as any two elements of a code are equal.

  module _ (isPropEl : (c : U) → isProp (El c)) where

    private
      ★ : El UnitU
      ★ = isContrElUnit .fst

      1Ty : Ty Γ
      1Ty _ = UnitU

      -- every element of `Γ ▹ 1` is a pair with the point
      ★-surj : (s : El (Γ ▹ 1Ty)) → pairSigma (fstSigma s) ★ ≡ s
      ★-surj s = cong (pairSigma (fstSigma s)) (isContrElUnit .snd (sndSigma s)) ∙ ηSigma s

      -- so a term over `Γ ▹ 1` is given by its value at the point
      ext : (A : Ty (Γ ▹ 1Ty)) → Tm Γ (A [ ⟨ (λ _ → ★) ⟩ ]Ty) → Tm (Γ ▹ 1Ty) A
      ext A a s = subst (λ x → El (A x)) (★-surj s) (a (fstSigma s))

      isPropTm : {A : Ty Γ} → isProp (Tm Γ A)
      isPropTm = isPropΠ (λ _ → isPropEl _)

    Prop-Bool-Structure : Bool-Structure UCwF
    Prop-Bool-Structure .Bool-Structure.BoolTy              = 1Ty
    Prop-Bool-Structure .Bool-Structure.Bool[]Ty _          = refl
    Prop-Bool-Structure .Bool-Structure.Btrue _             = ★
    Prop-Bool-Structure .Bool-Structure.Bfalse _            = ★
    Prop-Bool-Structure .Bool-Structure.Btrue[]Tm _         = refl , refl
    Prop-Bool-Structure .Bool-Structure.Bfalse[]Tm _        = refl , refl
    Prop-Bool-Structure .Bool-Structure.qBool _             = q
    Prop-Bool-Structure .Bool-Structure.qBool≡q _           = refl , refl
    Prop-Bool-Structure .Bool-Structure.Bool-elim A tf      = ext A (tf .fst)
    Prop-Bool-Structure .Bool-Structure.Bool-elimβ _ _      = isProp× isPropTm isPropTm _ _
    Prop-Bool-Structure .Bool-Structure.Bool-elim[]Tm _ _ _ _ _ = isPropTm _ _

    Prop-Nat-Structure : Nat-Structure UCwF
    Prop-Nat-Structure .Nat-Structure.NatTy                = 1Ty
    Prop-Nat-Structure .Nat-Structure.Nat[]Ty _            = refl
    Prop-Nat-Structure .Nat-Structure.Nzero _              = ★
    Prop-Nat-Structure .Nat-Structure.Nzero[]Tm _          = refl , refl
    Prop-Nat-Structure .Nat-Structure.qNat _               = q
    Prop-Nat-Structure .Nat-Structure.qNat≡q _             = refl , refl
    Prop-Nat-Structure .Nat-Structure.Nsuc _               = ★
    Prop-Nat-Structure .Nat-Structure.Nsuc[]Tm _           = refl , refl
    Prop-Nat-Structure .Nat-Structure.Nat-elim A Az _      = ext A Az
    Prop-Nat-Structure .Nat-Structure.Nat-elimβ-z _ _ _    = isPropTm _ _
    Prop-Nat-Structure .Nat-Structure.Nat-elimβ-s A Az _ n =
      funExtTm (λ γ → pathEl (isProp→PathP
        (λ i → isPropEl (A (pairSigma (fstSigma (e γ i)) ★))) _ _))
      where
        e : (γ : El _) → _
        e γ = fstPairSigma {B = A} (pairSigma γ (n γ)) (ext A Az (pairSigma γ (n γ)))
    Prop-Nat-Structure .Nat-Structure.Nat-elim[]Tm _ _ _ _ _ _ = isPropTm _ _

  -- | The model
  --
  -- A set universe gives a model of every theory whose type formers it has

  -- what the universe needs for a type former (nothing for Σ and Unit, which
  -- are already needed for the CwF)
  Supports : TypeFormer → Type (ℓ-max ℓU ℓEl)
  Supports Π-types   = hasΠ SU
  Supports Σ-types   = Unit*
  Supports ⊥-type    = has⊥ SU
  Supports Unit-type = Unit*
  Supports Bool-type = hasBool SU
  Supports Nat-type  = hasℕ SU
  Supports Eq-types  = hasEq SU
  Supports Id-types  = hasEq SU

  U-Structure : (f : TypeFormer) → Supports f → Structure f UCwF
  U-Structure Π-types   = U-Π-Structure
  U-Structure Σ-types _ = U-Σ-Structure
  U-Structure ⊥-type    = U-⊥-Structure
  U-Structure Unit-type _ = U-Unit-Structure
  U-Structure Bool-type = U-Bool-Structure
  U-Structure Nat-type  = U-Nat-Structure
  U-Structure Eq-types  = U-Eq-Structure
  U-Structure Id-types  = U-Id-Structure

  U-Model : (fs : TypeFormers) → ((f : TypeFormer) → f ∈ fs → Supports f)
          → Model (UCat SU) fs (ℓ-max ℓU ℓEl) ℓEl
  U-Model t s .Model.cwf     = UCwF
  U-Model t s .Model.str f w = U-Structure f (s f w)

  -- a universe with all the structures supports all the type formers
  supportsAll : hasΠ SU → hasEq SU → has⊥ SU → hasBool SU → hasℕ SU
              → (f : TypeFormer) → Supports f
  supportsAll π e o b n Π-types   = π
  supportsAll π e o b n Σ-types   = tt*
  supportsAll π e o b n ⊥-type    = o
  supportsAll π e o b n Unit-type = tt*
  supportsAll π e o b n Bool-type = b
  supportsAll π e o b n Nat-type  = n
  supportsAll π e o b n Eq-types  = e
  supportsAll π e o b n Id-types  = e
