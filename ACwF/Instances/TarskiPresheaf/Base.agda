module ACwF.Instances.TarskiPresheaf.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.Instances.Functors
open import CategoryTheory.Functors.Constant
open import CategoryTheory.NaturalTransformation
open import CategoryTheory.Limits.Terminal
open import TarskiUniverse.Base
open import TarskiUniverse.Properties
open import Utils.TarskiPresheaf
open import ACwF.Base

open Category
open CategoryStr
open isCategory
open Functor
open FunctorStr
open isFunctor
open NatTrans
open isNatTrans

module _ {ℓob ℓhom ℓU ℓEl : Level} (C : Category ℓob ℓhom) {U : Type ℓU} (Univ : TarskiUniverse ℓEl U) where
  open TarskiUniverse Univ
  open Algebraic (PRESHEAFU C TU)
  private abstract
    -- The empty context
    PSH-TerminalObject : PresheafU C TU
    PSH-TerminalObject .fun .F-ob x = Unit
    PSH-TerminalObject .fun .F-hom _ x = x
    PSH-TerminalObject .isFun .F-id = refl
    PSH-TerminalObject .isFun .F-seq _ _ = refl

    PSH-Terminal : Terminal (PRESHEAFU C TU)
    PSH-Terminal .fst = PSH-TerminalObject
    PSH-Terminal .snd _ .fst .NatTrans.N-ob _ _ = isContrElUnit .fst
    PSH-Terminal .snd _ .fst .isNat .N-hom _ = refl
    PSH-Terminal .snd _ .snd η = makeNatTransPath (funExt λ I → funExt λ x → isContrElUnit .snd (N-ob η I x))

  -- the unit type
  Psh-UnitType : {Γ : PresheafU C TU} → Functor (∫U Γ) (UCat TU)
  Psh-UnitType = Constant _ _ Unit

  -- elements of A (terms) can be seen as natural transformations from the unit type to A
  private module _ (Γ : PresheafU C TU) (A : Functor (∫U Γ) (UCat TU)) where
    Psh-Tm : Type (ℓ-max (ℓ-max ℓob ℓhom) ℓEl)
    Psh-Tm = FUNCTOR (∫U Γ) (UCat TU) [ Psh-UnitType , A ]
    Psh-Tm-isSet : isSet (Psh-Tm)
    Psh-Tm-isSet = isSetNatTrans

  private
    []Tm : ∀ Γ Δ
      → (A : Functor (∫U Γ) (UCat TU))
      → (σ : NatTrans Δ Γ)
      → Psh-Tm Γ A
      → Psh-Tm Δ (A ∘F ∫U-hom σ)
    []Tm Γ Δ A σ M .N-ob x = M .N-ob (∫U-hom σ .fun .F-ob x)
    []Tm Γ Δ A σ M .isNat .N-hom f = (M .isNat .N-hom) _

  Psh-CwF : CwF (ℓ-max (ℓ-max ℓob ℓhom) (ℓ-max ℓU ℓEl)) (ℓ-max (ℓ-max ℓob ℓhom) ℓEl)
  open CwF Psh-CwF
  Psh-CwF .CwF.⟨⟩ = PSH-Terminal

  Psh-CwF .CwF.Ty Γ = Functor (∫U Γ) (UCat TU)
  Psh-CwF .CwF.isSetTy Γ = isSetFunctor isSetU
  Psh-CwF .CwF._[_]Ty A σ = A ∘F ∫U-hom σ
  Psh-CwF .CwF.[id]Ty {Γ} A =
    Functor≡
      (λ c → refl)
      (λ f → cong (A .fun .F-hom) (ΣPathP (refl , isSetEl (Γ .fun .F-ob _) _ _ _ _)))
  Psh-CwF .CwF.[][]Ty {Γ = Γ} A σ' σ =
    Functor≡ (λ c → refl) λ f → cong (A .fun .F-hom) (ΣPathP (refl , isSetEl (Γ .fun .F-ob _) _ _ _ _))

  Psh-CwF .CwF.Tm Γ A = Psh-Tm Γ A
  Psh-CwF .CwF.isSetTm = Psh-Tm-isSet
  Psh-CwF .CwF._[_]Tm M σ = []Tm _ _ _ σ M
  Psh-CwF .CwF.[id]Tm M = [id]Ty _ , makeNatTransPathP refl ([id]Ty _) refl
  Psh-CwF .CwF.[][]Tm M σ' σ = [][]Ty _ σ' σ , makeNatTransPathP refl ([][]Ty _ σ' σ) refl

  Psh-CwF .CwF._▹_ Γ A .fun .F-ob I = Sigma (Γ .fun .F-ob I) (λ x → A .fun .F-ob (I , x))
  Psh-CwF .CwF._▹_ Γ A .fun .F-hom {I} {J} f x = pairSigma (Γ .fun .F-hom f (fstSigma x)) (A .fun .F-hom (f , refl) (sndSigma x))
  Psh-CwF .CwF._▹_ Γ A .isFun .F-id {I} = funExt λ x →
    cong₂ pairSigma
      (funExt⁻ (Γ .isFun .F-id) (fstSigma x))
      (goal x ▷ funExt⁻ (A .isFun .F-id) (sndSigma x))
    ∙ ηSigma x
    where
      Elᴬ : El (Γ .fun .F-ob I) → Type ℓEl
      Elᴬ z = El (A .fun .F-ob (I , z))
      goal : ∀ x →
        PathP (λ i → Elᴬ (Γ .isFun .F-id i (fstSigma x)))
          (A .fun .F-hom (C .str .id , refl) (sndSigma x))
          (A .fun .F-hom (∫U Γ .str .id) (sndSigma x))
      goal x =
        funExt⁻ (F-hom-PathP A (C .str .id , refl) (C .str .id , _) refl (λ i → I , Γ .isFun .F-id i (fstSigma x)) refl) (sndSigma x)
  Psh-CwF .CwF._▹_ Γ A .isFun .F-seq {I} {J} {K} f g = funExt λ x → cong₂ pairSigma
    (funExt⁻ (Γ .isFun .F-seq f g) (fstSigma x) ∙ cong (Γ .fun .F-hom g) (sym (fstPairSigma _ _)))
    (compPathP' {B = Elᴬ}
      (goal x)
      (congP (λ i z → A .fun .F-hom (g , refl) z) (symP (sndPairSigma _ _))))
    where
      Elᴬ : El (Γ .fun .F-ob K) → Type ℓEl
      Elᴬ z = El (A .fun .F-ob (K , z))
      goal' : ∀ x →
        PathP (λ i → Elᴬ (funExt⁻ (Γ .isFun .F-seq f g) (fstSigma x) i))
          (A .fun .F-hom (g ⋆⟨ C ⟩ f , refl) (sndSigma x))
          (A .fun .F-hom ((f , refl) ⋆⟨ ∫U Γ ⟩ (g , refl)) (sndSigma x))
      goal' x =
        funExt⁻ (F-hom-PathP A (seq' C g f , refl)
                  (seq' (∫U Γ) (f , refl) (g , refl)) refl (λ i → K , Γ .isFun .F-seq f g i (fstSigma x)) refl) (sndSigma x)
      goal : ∀ x →
        PathP (λ i → Elᴬ (funExt⁻ (Γ .isFun .F-seq f g) (fstSigma x) i))
          (A .fun .F-hom (g ⋆⟨ C ⟩ f , refl) (sndSigma x))
          (A .fun .F-hom (g , refl) (A .fun .F-hom (f , refl) (sndSigma x)))
      goal x = goal' x ▷ funExt⁻ (A .isFun .F-seq (f , refl) (g , refl)) (sndSigma x)

  Psh-CwF .CwF.p .N-ob I x = fstSigma x
  Psh-CwF .CwF.p .isNat .N-hom f = funExt (λ _ → fstPairSigma _ _)

  Psh-CwF .CwF.q .N-ob x _ = sndSigma (x .snd)
  Psh-CwF .CwF.q {Γ} {A} .isNat .N-hom {x} {y} (f , p) = funExt λ _ →
    sym (fromPathP bigPathP)
    ∙ fromPathP (funExt⁻ (F-hom-PathP A (f , refl)
                  (∫U-hom (Psh-CwF .CwF.p {Γ} {A}) .fun .F-hom (f , p))
                  refl (λ i → y .fst , qbase i) refl) (sndSigma (x .snd)))
    where
      Elᴬ : El (Γ .fun .F-ob (y .fst)) → Type ℓEl
      Elᴬ z = El (A .fun .F-ob (y .fst , z))
      qbase : Γ .fun .F-hom f (fstSigma (x .snd)) ≡ fstSigma (y .snd)
      qbase = sym (fstPairSigma _ _) ∙ cong fstSigma p
      bigPathP : PathP (λ i → Elᴬ (qbase i))
                       (A .fun .F-hom (f , refl) (sndSigma (x .snd))) (sndSigma (y .snd))
      bigPathP = compPathP' {B = Elᴬ}
                   (symP (sndPairSigma _ _)) (cong sndSigma p)

  Psh-CwF .CwF._⁺ σ .N-ob I x = pairSigma (σ .N-ob I (fstSigma x)) (sndSigma x)
  Psh-CwF .CwF._⁺ {Γ} {Δ} {A} σ .isNat .N-hom {I} {J} f = funExt λ x → cong₂ pairSigma
    (cong (σ .N-ob J) (fstPairSigma _ _) ∙ funExt⁻ (σ .isNat .N-hom f) (fstSigma x) ∙ cong (Γ .fun .F-hom f) (sym (fstPairSigma _ _)))
    (compPathP' {B = Elᴬ}
      (sndPairSigma _ _)
      (compPathP' {B = Elᴬ}
        (snd≡ x)
        (congP (λ i z → A .fun .F-hom (f , refl) z) (symP (sndPairSigma _ _)))))
    where
      Elᴬ : El (Γ .fun .F-ob J) → Type ℓEl
      Elᴬ z = El (A .fun .F-ob (J , z))
      snd≡ : ∀ x → PathP
                    (λ i → Elᴬ (funExt⁻ (σ .isNat .N-hom f) (fstSigma x) i))
                    (A .fun .F-hom (f , _) (sndSigma x))
                    (A .fun .F-hom (f , refl) (sndSigma x))
      snd≡ x = funExt⁻ (F-hom-PathP A (f , _) (f , refl) refl (λ i → J , funExt⁻ (σ .isNat .N-hom f) (fstSigma x) i) refl) (sndSigma x)

  Psh-CwF .CwF.⟨_⟩ M .N-ob I x = pairSigma x (M .N-ob (I , x) (isContrElUnit .fst))
  Psh-CwF .CwF.⟨_⟩ {Γ} {A} M .isNat .N-hom {I} {J} f = funExt λ x → cong₂ pairSigma
    (cong (Γ .fun .F-hom f) (sym (fstPairSigma _ _)))
    ((funExt⁻ (M .isNat .N-hom (f , refl)) (isContrElUnit .fst)) ◁ congP (λ i z → A .fun .F-hom (f , refl) z) (symP (sndPairSigma _ _)))

  Psh-CwF .CwF.⟨⟩∘ M σ = makeNatTransPath (funExt λ I → funExt λ x →
    cong₂ pairSigma (cong (σ .N-ob I) (sym (fstPairSigma _ _))) (symP (sndPairSigma _ _)))
  Psh-CwF .CwF.p⁺∘⟨q⟩≡id = makeNatTransPath (funExt λ I → funExt λ x →
    cong₂ pairSigma (cong fstSigma (fstPairSigma _ _)) (sndPairSigma _ _) ∙ ηSigma _)
  Psh-CwF .CwF.∘⁺ {Γ} {Δ} {Θ} {A} σ' σ =
    makeNatTransPathP (cong (Δ ▹_) ([][]Ty A σ' σ)) refl
      (funExt λ I → funExt λ w → cong₂ pairSigma (cong (σ .N-ob I) (sym (fstPairSigma _ _))) (symP (sndPairSigma _ _)))
  Psh-CwF .CwF.id⁺ {Γ} {A} =
    makeNatTransPathP (cong (Γ ▹_) ([id]Ty A)) refl (funExt λ I → funExt λ w → ηSigma _)
  Psh-CwF .CwF.p∘⁺ σ = makeNatTransPath (funExt λ I → funExt λ w → fstPairSigma _ _)
  Psh-CwF .CwF.q[⁺]Tm {A = A} σ =
    Functor≡ (λ c → cong (A .fun .F-ob) (ΣPathP (refl , fstPairSigma _ _)))
             (λ f → F-hom-PathP A _ _ (ΣPathP (refl , fstPairSigma _ _)) (ΣPathP (refl , fstPairSigma _ _)) refl) ,
    makeNatTransPathP refl _
    (λ i x u → sndPairSigma {B = λ v → A .fun .F-ob (x .fst , v)} (σ .N-ob (x .fst) (fstSigma (x .snd))) (sndSigma (x .snd)) i)
  Psh-CwF .CwF.p∘⟨⟩≡id M = makeNatTransPath (funExt λ I → funExt λ z → fstPairSigma _ _)
  Psh-CwF .CwF.q[⟨⟩]Tm {A = A} M =
    Functor≡ (λ c → cong (A .fun .F-ob) (ΣPathP (refl , fstPairSigma _ _)))
             (λ f → F-hom-PathP A _ _ (ΣPathP (refl , fstPairSigma _ _)) (ΣPathP (refl , fstPairSigma _ _)) refl) ,
    makeNatTransPathP refl _
    (λ i x u → (sndPairSigma {B = λ v → A .fun .F-ob (x .fst , v)} (x .snd) (M .N-ob x (isContrElUnit .fst))
                  ▷ cong (M .N-ob x) (isContrElUnit .snd u)) i)

  -- pairing
  Psh-CwF .CwF.⟪_,_⟫ σ M .N-ob I x = pairSigma (σ .N-ob I x) (M .N-ob (I , x) (isContrElUnit .fst))
  Psh-CwF .CwF.⟪_,_⟫ {Γ} {Δ} {A} σ M .isNat .N-hom {I} {J} f = funExt λ x → cong₂ pairSigma
    (fst≡ x ∙ cong (Γ .fun .F-hom f) (sym (fstPairSigma _ _)))
    (funExt⁻ (M .isNat .N-hom (f , refl)) (isContrElUnit .fst)
     ◁ compPathP' {B = Elᴬ}
         (snd≡ x)
         (congP (λ i z → A .fun .F-hom (f , refl) z) (symP (sndPairSigma _ _))))
    where
      Elᴬ : El (Γ .fun .F-ob J) → Type ℓEl
      Elᴬ z = El (A .fun .F-ob (J , z))
      fst≡ : ∀ x → σ .N-ob J (Δ .fun .F-hom f x) ≡ Γ .fun .F-hom f (σ .N-ob I x)
      fst≡ x = funExt⁻ (σ .isNat .N-hom f) x
      snd≡ : ∀ x → PathP
                    (λ i → Elᴬ (fst≡ x i))
                    (A .fun .F-hom (f , _) (M .N-ob (I , x) (isContrElUnit .fst)))
                    (A .fun .F-hom (f , refl) (M .N-ob (I , x) (isContrElUnit .fst)))
      snd≡ x = funExt⁻ (F-hom-PathP A (f , _) (f , refl) refl (λ i → J , fst≡ x i) refl)
                       (M .N-ob (I , x) (isContrElUnit .fst))
  Psh-CwF .CwF.p⟪⟫ σ M = makeNatTransPath (funExt λ I → funExt λ x → fstPairSigma _ _)
  Psh-CwF .CwF.q⟪⟫ {A = A} σ M =
    Functor≡ (λ c → cong (A .fun .F-ob) (ΣPathP (refl , fstPairSigma _ _)))
             (λ f → F-hom-PathP A _ _ (ΣPathP (refl , fstPairSigma _ _)) (ΣPathP (refl , fstPairSigma _ _)) refl) ,
    makeNatTransPathP refl _
    (λ i x u → (sndPairSigma {B = λ v → A .fun .F-ob (x .fst , v)} (σ .N-ob (x .fst) (x .snd)) (M .N-ob x (isContrElUnit .fst))
                  ▷ cong (M .N-ob x) (isContrElUnit .snd u)) i)
  Psh-CwF .CwF.⟪⟫∘ σ' σ M (e , pa') = makeNatTransPath (funExt λ I → funExt λ x →
    cong (pairSigma (σ .N-ob I (σ' .N-ob I x)))
         (ElPathP TU {e = λ i → e (~ i) .fun .F-ob (I , x)} {e' = refl}
                  (λ i → pa' (~ i) .N-ob (I , x) (isContrElUnit .fst))))
  Psh-CwF .CwF.⟪p,q⟫ A = makeNatTransPath (funExt λ I → funExt λ x → ηSigma _)
