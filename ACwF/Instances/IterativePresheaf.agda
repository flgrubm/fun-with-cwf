{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.IterativePresheaf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.Instances.Functors
open import CategoryTheory.Functors.Constant
open import CategoryTheory.NaturalTransformation
open import CategoryTheory.Limits.Terminal
open import Cubical.Data.IterativeSets.Base renaming (V⁰ to V ; El⁰ to El)
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Sigma
open import Utils.IterativePresheaf
open import Utils.VCat
open import ACwF.Base

open Category
open CategoryStr
open isCategory
open Functor
open FunctorStr
open isFunctor
open NatTrans
open isNatTrans

-- this is needed to prevent Agda from reducing too much and getting stuck
private opaque
  unit⁰-opaque : ∀ {ℓV} → V {ℓV}
  unit⁰-opaque = unit⁰
  tt-opaque : ∀ {ℓV} → El (unit⁰-opaque {ℓV})
  tt-opaque = tt*
  unit⁰-opaque-contr : ∀ {ℓ} x → x ≡ tt-opaque {ℓ}
  unit⁰-opaque-contr x = isPropUnit* x tt-opaque

-- codes form a set, so a dependent path in `El` can be moved onto any
-- other path of codes with the same endpoints
private
  reElV : {ℓ : Level} {X Y : V {ℓ}} {p q : X ≡ Y} {x : El X} {y : El Y}
        → PathP (λ i → El (p i)) x y → PathP (λ i → El (q i)) x y
  reElV {p = p} {q} {x} {y} = subst (λ r → PathP (λ i → El (r i)) x y) (isSetV⁰ _ _ p q)

module _ {ℓob ℓhom ℓV : Level} (C : Category ℓob ℓhom) where
  open Algebraic (PRESHEAFV C ℓV)
  private abstract
    -- The empty context
    PSH-TerminalObject : PresheafV C ℓV
    PSH-TerminalObject .fun .F-ob x = unit⁰
    PSH-TerminalObject .fun .F-hom _ x = x
    PSH-TerminalObject .isFun .F-id = refl
    PSH-TerminalObject .isFun .F-seq _ _ = refl

    PSH-Terminal : Terminal (PRESHEAFV C ℓV)
    PSH-Terminal .fst = PSH-TerminalObject
    PSH-Terminal .snd _ .fst .NatTrans.N-ob _ _ = isContrUnit* .fst
    PSH-Terminal .snd _ .fst .isNat .N-hom _ = refl
    PSH-Terminal .snd _ .snd η = makeNatTransPath (funExt (λ I → funExt λ x → isContrUnit* .snd (η .NatTrans.N-ob I x)))

  -- the unit type
  Psh-UnitType : {Γ : PresheafV C ℓV} → Functor (∫V Γ) (VCat ℓV)
  Psh-UnitType = Constant _ _ unit⁰-opaque

  -- elements of A (terms) can be seen as natural transformations from the unit type to A
  private module _ (Γ : PresheafV C ℓV) (A : Functor (∫V Γ) (VCat ℓV)) where
    Psh-Tm : Type (ℓ-max (ℓ-max ℓob ℓhom) ℓV)
    Psh-Tm = FUNCTOR (∫V Γ) (VCat ℓV) [ Psh-UnitType , A ]
    Psh-Tm-isSet : isSet (Psh-Tm)
    Psh-Tm-isSet = isSetNatTrans

    -- Alternative unfolded notion of terms.
    Psh-Tm' : Type (ℓ-max (ℓ-max ℓob ℓhom) ℓV)
    Psh-Tm' = Σ
      ((I : C .str .ob) → (ρ : El (Γ .fun .F-ob I)) → El (A .fun .F-ob (I , ρ)))
      λ a → (I J : C .str .ob) → (f : C [ J , I ]) → (ρ : El (Γ .fun .F-ob I)) → A .fun .F-hom (f , refl) (a I ρ) ≡ a J (Γ .fun .F-hom f ρ)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism
    Psh-Tm'≃Psh-Tm : Psh-Tm' ≃ Psh-Tm
    Psh-Tm'≃Psh-Tm = isoToEquiv goal
      where
        goal : Iso Psh-Tm' Psh-Tm
        goal .Iso.fun x .N-ob (I , ρ) _ = x .fst I ρ
        goal .Iso.fun x .isNat .N-hom {I , ρ} {Jo , ρ'} (f , p) = funExt λ _ →
          J (λ ρ'' q → x .fst Jo ρ'' ≡ A .fun .F-hom (f , q) (x .fst I ρ))
            (sym (x .snd I Jo f ρ)) p
        goal .Iso.inv x .fst I ρ = x .N-ob (I , ρ) tt-opaque
        goal .Iso.inv x .snd I J f ρ = sym (funExt⁻ (x .isNat .N-hom (f , refl)) tt-opaque)
        goal .Iso.sec b =
          makeNatTransPath (funExt λ (I , ρ) → funExt λ u →
            cong (b .N-ob (I , ρ)) (sym (unit⁰-opaque-contr u)))
        goal .Iso.ret a =
          ΣPathP (refl ,
            isProp→PathP
              (λ _ → isPropΠ4 (λ I J f ρ → isSetEl⁰ (A .fun .F-ob (J , Γ .fun .F-hom f ρ)) _ _))
              _ _)

  private
    []Tm : ∀ Γ Δ
      → (A : Functor (∫V Γ) (VCat ℓV))
      → (σ : NatTrans Δ Γ)
      → Psh-Tm Γ A
      → Psh-Tm Δ (A ∘F ∫V-hom σ)
    []Tm Γ Δ A σ M .N-ob x = M .N-ob (∫V-hom σ .fun .F-ob x)
    []Tm Γ Δ A σ M .isNat .N-hom f = (M .isNat .N-hom) _

  Psh-CwF : CwF (ℓ-max (ℓ-max ℓob ℓhom) (ℓ-suc ℓV)) (ℓ-max (ℓ-max ℓob ℓhom) ℓV)
  open CwF Psh-CwF
  Psh-CwF .CwF.⟨⟩ = PSH-Terminal

  Psh-CwF .CwF.Ty Γ = Functor (∫V Γ) (VCat ℓV)
  Psh-CwF .CwF.isSetTy Γ = isSetFunctor isSetV⁰
  Psh-CwF .CwF._[_]Ty A σ = A ∘F ∫V-hom σ
  Psh-CwF .CwF.[id]Ty {Γ} A =
    Functor≡
      (λ c → refl)
      (λ f → cong (A .fun .F-hom) (ΣPathP (refl , isSetEl⁰ (Γ .fun .F-ob _) _ _ _ _)))
    -- alternative proof, more readable but with less definitional equalities
    -- A ∘F ∫V-hom (id (PRESHEAFV C ℓV)) ≡⟨ cong (λ F → A ∘F F) ∫V-id ⟩
    -- A ∘F Id                           ≡⟨ F-lUnit ⟩
    -- A                                 ∎
  Psh-CwF .CwF.[][]Ty {Γ = Γ} A σ' σ =
    Functor≡ (λ c → refl) λ f → cong (A .fun .F-hom) (ΣPathP (refl , isSetEl⁰ (Γ .fun .F-ob _) _ _ _ _))
    -- alternative proof, more readable but with less definitional equalities
    -- cong (λ F → A ∘F F) ∫V-seq ∙ F-assoc

  Psh-CwF .CwF.Tm Γ A = Psh-Tm Γ A
  Psh-CwF .CwF.isSetTm = Psh-Tm-isSet
  Psh-CwF .CwF._[_]Tm M σ = []Tm _ _ _ σ M
  Psh-CwF .CwF.[id]Tm M = [id]Ty _ , makeNatTransPathP refl ([id]Ty _) refl
  Psh-CwF .CwF.[][]Tm M σ' σ = [][]Ty _ σ' σ , makeNatTransPathP refl ([][]Ty _ σ' σ) refl

  Psh-CwF .CwF._▹_ Γ A .fun .F-ob I = Σ⁰ (Γ .fun .F-ob I) (λ x → A .fun .F-ob (I , x))
  Psh-CwF .CwF._▹_ Γ A .fun .F-hom {I} {J} f (x , y) = (Γ .fun .F-hom f x) , A .fun .F-hom (f , refl) y
  -- the proofs of the functoriality of the extended context could perhaps be simplified?
  Psh-CwF .CwF._▹_ Γ A .isFun .F-id {I} = funExt λ x → ΣPathP (funExt⁻ (Γ .isFun .F-id) (x .fst) , (goal x ▷ funExt⁻ (A .isFun .F-id) (x .snd)))
    where
      goal : ∀ x →
        PathP (λ i → El (A .fun .F-ob (I , (Γ .isFun .F-id i (x .fst)))))
          (A .fun .F-hom (C .str .id , refl) (x .snd))
          (A .fun .F-hom (∫V Γ .str .id) (x .snd))
      goal x =
        funExt⁻ (F-hom-PathP A (C .str .id , refl) (C .str .id , _) refl (λ i → I , Γ .isFun .F-id i (x .fst)) refl) (x .snd)
  Psh-CwF .CwF._▹_ Γ A .isFun .F-seq {I} {J} {K} f g = funExt λ x → ΣPathP ((funExt⁻ (Γ .isFun .F-seq f g) (x .fst)) , goal x)
    where
      goal : ∀ x →
        PathP (λ i → El (A .fun .F-ob (K , funExt⁻ (Γ .isFun .F-seq f g) (x .fst) i)))
          (A .fun .F-hom (g ⋆⟨ C ⟩ f , refl) (x .snd))
          (A .fun .F-hom (g , refl) (A .fun .F-hom (f , refl) (x .snd)))
      goal' : ∀ x →
        PathP (λ i → El (A .fun .F-ob (K , funExt⁻ (Γ .isFun .F-seq f g) (x .fst) i)))
          (A .fun .F-hom (g ⋆⟨ C ⟩ f , refl) (x .snd))
          (A .fun .F-hom ((f , refl) ⋆⟨ ∫V Γ ⟩ (g , refl)) (x .snd))
      goal' x =
        funExt⁻ (F-hom-PathP A (seq' C g f , refl)
                  (seq' (∫V Γ) (f , refl) (g , refl)) refl (λ i → K , Γ .isFun .F-seq f g i (x .fst)) refl) (x .snd)
      goal x = goal' x ▷ funExt⁻ (A .isFun .F-seq (f , refl) (g , refl)) (x .snd)

  Psh-CwF .CwF.p .N-ob I x = x .fst
  Psh-CwF .CwF.p .isNat .N-hom f = refl

  Psh-CwF .CwF.q .N-ob x _ = x .snd .snd
  Psh-CwF .CwF.q {Γ} {A} .isNat .N-hom {x} {y} (f , p) = funExt λ _ →
      y .snd .snd                                                                            ≡⟨ sym (fromPathP (λ i → p i .snd)) ⟩
      transport (λ i → El (A .fun .F-ob (y .fst , p i .fst))) (A .fun .F-hom (f , refl) (x .snd .snd)) ≡⟨ fromPathP
                                                                                                  (funExt⁻ (F-hom-PathP A (f , refl) (f , λ i → p i .fst) refl
                                                                                                    (ΣPathP (refl , λ i → p i .fst)) refl) (x .snd .snd)) ⟩
      A .fun .F-hom (f , λ i → p i .fst) (x .snd .snd)                                            ≡⟨ sym (funExt⁻
                                                                                                      (F-hom-PathP A (∫V-hom (Psh-CwF .CwF.p {Γ} {A}) .fun .F-hom (f , p))
                                                                                                        (f , λ i → p i .fst) refl refl refl)
                                                                                                      (x .snd .snd)) ⟩
      A .fun .F-hom (∫V-hom (Psh-CwF .CwF.p {Γ} {A}) .fun .F-hom (f , p)) (x .snd .snd)                ∎
  Psh-CwF .CwF._⁺ σ .N-ob I x = (σ .N-ob I (x .fst)) , (x .snd)
  Psh-CwF .CwF._⁺ {Γ} {Δ} {A} σ .isNat .N-hom {I} {J} f = funExt goal
    where
      fst≡ : ∀ x → N-ob σ J (Δ .fun .F-hom f (x .fst)) ≡ Γ .fun .F-hom f (N-ob σ I (x .fst))
      fst≡ x = funExt⁻ (σ .isNat .N-hom f) (x .fst)
      snd≡ : ∀ x → PathP
                    (λ i → El (A .fun .F-ob (J , fst≡ x i)))
                    (A .fun .F-hom (f , _) (x .snd))
                    (A .fun .F-hom (f , refl) (x .snd))
      snd≡ x = funExt⁻ (F-hom-PathP A (f , _) (f , refl) refl (λ i → J , fst≡ x i) refl) (x .snd)
      goal : ∀ x → (N-ob σ J (Δ .fun .F-hom f (x .fst)) ,
                     A .fun .F-hom (f , _) (x .snd))
                    ≡
                    (Γ .fun .F-hom f (N-ob σ I (x .fst)) ,
                     A .fun .F-hom (f , refl) (x .snd))
      goal x = ΣPathP (fst≡ x , snd≡ x)

  -- finally, all the properties are fairly trivial
  Psh-CwF .CwF.⟨_⟩ M .N-ob I x = x , M .N-ob (I , x) tt-opaque
  Psh-CwF .CwF.⟨_⟩ {Γ} {A} M .isNat .N-hom {I} {J} f = funExt (λ x → ΣPathP (refl , funExt⁻ (M .isNat .N-hom _) tt-opaque))
  Psh-CwF .CwF.⟨⟩∘ M σ = makeNatTransPath refl
  Psh-CwF .CwF.p⁺∘⟨q⟩≡id = makeNatTransPath refl
  Psh-CwF .CwF.∘⁺ {Γ} {Δ} {Θ} {A} σ' σ =
    makeNatTransPathP (cong (Δ ▹_) ([][]Ty A σ' σ)) refl refl
  Psh-CwF .CwF.id⁺ {Γ} {A} =
    makeNatTransPathP (cong (Γ ▹_) ([id]Ty A)) refl refl
  Psh-CwF .CwF.p∘⁺ σ = makeNatTransPath refl
  Psh-CwF .CwF.q[⁺]Tm {A = A} σ =
    Functor≡ (λ c → refl) (λ f → F-hom-PathP A _ _ refl refl refl) ,
    makeNatTransPathP refl _ refl
  Psh-CwF .CwF.p∘⟨⟩≡id M = makeNatTransPath refl
  Psh-CwF .CwF.q[⟨⟩]Tm {A = A} M =
    Functor≡ (λ c → refl) (λ f → F-hom-PathP A _ _ refl refl refl) ,
    makeNatTransPathP refl _ (λ i x u → M .N-ob x (unit⁰-opaque-contr u (~ i)))

  -- pairing
  Psh-CwF .CwF.⟪_,_⟫ σ M .N-ob I x = σ .N-ob I x , M .N-ob (I , x) tt-opaque
  Psh-CwF .CwF.⟪_,_⟫ {Γ} {Δ} {A} σ M .isNat .N-hom {I} {J} f = funExt λ x →
    ΣPathP (fst≡ x , (funExt⁻ (M .isNat .N-hom (f , refl)) tt-opaque ◁ snd≡ x))
    where
      fst≡ : ∀ x → N-ob σ J (Δ .fun .F-hom f x) ≡ Γ .fun .F-hom f (N-ob σ I x)
      fst≡ x = funExt⁻ (σ .isNat .N-hom f) x
      snd≡ : ∀ x → PathP
                    (λ i → El (A .fun .F-ob (J , fst≡ x i)))
                    (A .fun .F-hom (f , _) (M .N-ob (I , x) tt-opaque))
                    (A .fun .F-hom (f , refl) (M .N-ob (I , x) tt-opaque))
      snd≡ x = funExt⁻ (F-hom-PathP A (f , _) (f , refl) refl (λ i → J , fst≡ x i) refl)
                       (M .N-ob (I , x) tt-opaque)
  Psh-CwF .CwF.p⟪⟫ σ M = makeNatTransPath refl
  Psh-CwF .CwF.q⟪⟫ {A = A} σ M =
    Functor≡ (λ c → refl) (λ f → F-hom-PathP A _ _ refl refl refl) ,
    makeNatTransPathP refl _ (λ i x u → M .N-ob x (unit⁰-opaque-contr u (~ i)))
  Psh-CwF .CwF.⟪⟫∘ σ' σ M (e , pa') =
    makeNatTransPath (funExt λ I → funExt λ x → ΣPathP (refl ,
      reElV {p = λ i → e (~ i) .fun .F-ob (I , x)} {q = refl} (λ i → pa' (~ i) .N-ob (I , x) tt-opaque)))
  Psh-CwF .CwF.⟪p,q⟫ A = makeNatTransPath refl
