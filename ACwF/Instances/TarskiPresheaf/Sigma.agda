{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.TarskiPresheaf.Sigma where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.NaturalTransformation
open import TarskiUniverse.Base
open import TarskiUniverse.Properties
open import Utils.TarskiPresheaf
open import ACwF.Base
open import ACwF.Sigma
open import ACwF.Instances.TarskiPresheaf.Base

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
  open CwF (Psh-CwF C Univ)

  -- The CwF of presheaves has a Σ-structure. It is defined pointwise using the
  -- universe's Sig:
  --
  -- ```
  -- (Σ A B) (I , ρ) = Sigma (A (I , ρ)) (λ x → B (I , (ρ , x)))
  -- ```
  --
  -- The non-computational parts (proofs) were generated using Claude and are
  -- very ugly, if not unreadable. A lot of them is just threading pairSigma and
  -- fstPairSigma deep into the terms. V-valued presheaves would not have this
  -- problem as these are definitional.
  Psh-Σ-structure : Σ-Structure (Psh-CwF C Univ)
  Psh-Σ-structure .Σ-Structure.ΣTy A B .fun .F-ob (I , ρ) = Sigma (A .fun .F-ob (I , ρ)) (λ x → B .fun .F-ob (I , pairSigma ρ x))
  Psh-Σ-structure .Σ-Structure.ΣTy {Γ = Γ} A B .fun .F-hom {x = X} {y = Y} (f , p) x =
    pairSigma (A .fun .F-hom (f , p) (fstSigma x)) (B .fun .F-hom (f , eqproof) (sndSigma x))
    where
      Elᴬ : El (Γ .fun .F-ob (Y .fst)) → Type ℓEl
      Elᴬ z = El (A .fun .F-ob (Y .fst , z))
      eqproof = cong₂ pairSigma (cong (Γ .fun .F-hom f) (fstPairSigma _ _) ∙ p)
        (compPathP' {B = Elᴬ}
          (congP (λ i z → A .fun .F-hom (f , refl) z) (sndPairSigma _ _))
          (funExt⁻ (F-hom-PathP A (f , refl) (f , p) refl (ΣPathP (refl , p)) refl) (fstSigma x)))
  Psh-Σ-structure .Σ-Structure.ΣTy {Γ = Γ} A B .isFun .F-id {I , ρ} = funExt λ x → SigmaPathP
    (fstPairSigma _ _ ∙ funExt⁻ (F-id-PathP A (funExt⁻ (Γ .isFun .F-id) _)) (fstSigma x))
    (compPathP' {B = λ z → El (B .fun .F-ob (I , pairSigma ρ z))}
      (sndPairSigma _ _)
      (congP (λ i m → B .fun .F-hom m (sndSigma x))
             (∫U-Hom-PathP (Γ ▹ A) _ (∫U (Γ ▹ A) .str .id) refl
                           (ΣPathP (refl , cong (pairSigma ρ) (funExt⁻ (F-id-PathP A (funExt⁻ (Γ .isFun .F-id) _)) (fstSigma x)))) refl)
        ▷ funExt⁻ (B .isFun .F-id) (sndSigma x)))
  Psh-Σ-structure .Σ-Structure.ΣTy {Γ = Γ} A B .isFun .F-seq {x = X} {y = Y} {z = Z} f g =
    funExt λ x → SigmaPathP
      (fstPairSigma _ _
        ∙ funExt⁻ (A .isFun .F-seq f g) (fstSigma x)
        ∙ cong (A .fun .F-hom g) (sym (fstPairSigma _ _))
        ∙ sym (fstPairSigma _ _))
      (compPathP' {B = Bmot}
        (sndPairSigma _ _)
        (compPathP' {B = Bmot}
          (funExt⁻ (F-hom-PathP B _ ((f .fst , eqp f (fstSigma x)) ⋆⟨ ∫U (Γ ▹ A) ⟩ (g .fst , eqp g (A .fun .F-hom f (fstSigma x)))) refl
                      (cong (λ v → Z .fst , pairSigma (Z .snd) v) (funExt⁻ (A .isFun .F-seq f g) (fstSigma x))) refl)
                   (sndSigma x)
            ▷ funExt⁻ (B .isFun .F-seq (f .fst , eqp f (fstSigma x)) (g .fst , eqp g (A .fun .F-hom f (fstSigma x)))) (sndSigma x))
          (compPathP' {B = Bmot}
            (congP₂ (λ i m z → B .fun .F-hom m z)
              (∫U-Hom-PathP (Γ ▹ A) (g .fst , eqp g (A .fun .F-hom f (fstSigma x))) _
                (cong (λ v → Y .fst , pairSigma (Y .snd) v) (sym (fstPairSigma _ _)))
                (cong (λ v → Z .fst , pairSigma (Z .snd) (A .fun .F-hom g v)) (sym (fstPairSigma _ _)))
                refl)
              (symP (sndPairSigma _ _)))
            (symP (sndPairSigma _ _)))))
    where
      Bmot : El (A .fun .F-ob Z) → Type ℓEl
      Bmot v = El (B .fun .F-ob (Z .fst , pairSigma (Z .snd) v))
      eqp : {O O' : ∫U Γ .str .ob} (m : ∫U Γ [ O , O' ]) (s : El (A .fun .F-ob O))
          → (Γ ▹ A) .fun .F-hom (m .fst) (pairSigma (O .snd) s) ≡ pairSigma (O' .snd) (A .fun .F-hom m s)
      eqp {O} {O'} (m₀ , mp) s = cong₂ pairSigma
        (cong (Γ .fun .F-hom m₀) (fstPairSigma _ _) ∙ mp)
        (compPathP' {B = λ v → El (A .fun .F-ob (O' .fst , v))}
          (congP (λ i z → A .fun .F-hom (m₀ , refl) z) (sndPairSigma _ _))
          (funExt⁻ (F-hom-PathP A (m₀ , refl) (m₀ , mp) refl (ΣPathP (refl , mp)) refl) s))

  Psh-Σ-structure .Σ-Structure.Σ[]Ty {Γ = Γ} {Δ = Δ} A B σ = Functor≡
    (λ c → cong₂ Sigma refl (funExt λ v → cong (B .fun .F-ob) (BObj c v)))
    (λ {c} {c'} f → funExtDep (λ {s₀} {s₁} p →
      congP₂ (λ i a b → pairSigma {B = λ v → B .fun .F-ob (BObj c' v i)} a b)
        (cong (A .fun .F-hom (∫U-hom σ .fun .F-hom f)) (congP (λ i → fstSigma {B = λ v → B .fun .F-ob (BObj c v i)}) p))
        (congP₂ (λ i m z → B .fun .F-hom m z)
          (∫U-Hom-PathP (Γ ▹ A) _ _
            (λ i → BObj c (fstSigma (p i)) i)
            (λ i → BObj c' (A .fun .F-hom (∫U-hom σ .fun .F-hom f) (fstSigma (p i))) i)
            refl)
          (congP (λ i → sndSigma {B = λ v → B .fun .F-ob (BObj c v i)}) p))))
    where
      BObj : (cc : ∫U Δ .str .ob) (v : El (A .fun .F-ob (cc .fst , σ .N-ob (cc .fst) (cc .snd))))
           → Path (∫U (Γ ▹ A) .str .ob)
                  (cc .fst , pairSigma (σ .N-ob (cc .fst) (cc .snd)) v)
                  (cc .fst , (_⁺ {A = A} σ) .N-ob (cc .fst) (pairSigma {B = λ z → A .fun .F-ob (cc .fst , σ .N-ob (cc .fst) z)} (cc .snd) v))
      BObj cc v = ΣPathP (refl , cong₂ pairSigma (cong (σ .N-ob (cc .fst)) (sym (fstPairSigma _ _))) (symP (sndPairSigma _ _)))

  Psh-Σ-structure .Σ-Structure.ΣTmIso {Γ = Γ} A B .Iso.fun M .fst .N-ob o u = fstSigma (M .N-ob o u)
  Psh-Σ-structure .Σ-Structure.ΣTmIso {Γ = Γ} A B .Iso.fun M .fst .isNat .N-hom f =
    funExt λ u → cong fstSigma (funExt⁻ (M .isNat .N-hom f) u) ∙ fstPairSigma _ _
  Psh-Σ-structure .Σ-Structure.ΣTmIso {Γ = Γ} A B .Iso.fun M .snd .N-ob o u = sndSigma (M .N-ob o (isContrElUnit .fst))
  Psh-Σ-structure .Σ-Structure.ΣTmIso {Γ = Γ} A B .Iso.fun M .snd .isNat .N-hom {x} {y} f =
    funExt λ u →
      let Mx = M .N-ob x (isContrElUnit .fst)
          mnhom = funExt⁻ (M .isNat .N-hom f) (isContrElUnit .fst)
          base = cong fstSigma mnhom ∙ fstPairSigma _ _
          bigPathP = compPathP' {B = λ w → El (B .fun .F-ob (y .fst , pairSigma (y .snd) w))}
            (cong sndSigma mnhom) (sndPairSigma _ _)
          P3 = funExt⁻ (F-hom-PathP B _ _ refl (ΣPathP (refl , cong (pairSigma (y .snd)) base)) refl) (sndSigma Mx)
      in sym (fromPathP (symP bigPathP)) ∙ fromPathP (symP P3)
  Psh-Σ-structure .Σ-Structure.ΣTmIso {Γ = Γ} A B .Iso.inv (a , b) .N-ob o u =
    pairSigma (a .N-ob o (isContrElUnit .fst)) (b .N-ob o u)
  Psh-Σ-structure .Σ-Structure.ΣTmIso {Γ = Γ} A B .Iso.inv (a , b) .isNat .N-hom {x} {y} f =
    funExt λ u →
      let fst≡ = funExt⁻ (a .isNat .N-hom f) (isContrElUnit .fst) ∙ cong (A .fun .F-hom f) (sym (fstPairSigma _ _))
      in cong₂ pairSigma fst≡
           (funExt⁻ (b .isNat .N-hom f) u ◁
             congP₂ (λ i m z → B .fun .F-hom m z)
               (∫U-Hom-PathP (Γ ▹ A) _ _
                 (cong (λ w → x .fst , pairSigma (x .snd) w) (sym (fstPairSigma _ _)))
                 (cong (λ w → y .fst , pairSigma (y .snd) w) fst≡)
                 refl)
               (symP (sndPairSigma _ _)))
  Psh-Σ-structure .Σ-Structure.ΣTmIso {Γ = Γ} A B .Iso.sec (a , b) = ΣPathP (
    (makeNatTransPath (funExt λ o → funExt λ u → fstPairSigma _ _ ∙ cong (N-ob a o) (isContrElUnit .snd u)))
    , makeNatTransPathP refl
        (cong (λ a' → B [ ⟨ a' ⟩ ]Ty)
          (makeNatTransPath (funExt λ o → funExt λ u → fstPairSigma _ _ ∙ cong (N-ob a o) (isContrElUnit .snd u))))
        (λ i o u → compPathP' {B = λ v → El (B .fun .F-ob (o .fst , pairSigma (o .snd) v))}
          (sndPairSigma (N-ob a o (isContrElUnit .fst)) (N-ob b o (isContrElUnit .fst)))
          (subst
            (λ p → PathP (λ j → El (B .fun .F-ob (o .fst , pairSigma (o .snd) (p j))))
                         (N-ob b o (isContrElUnit .fst)) (N-ob b o u))
            (sym (cong (cong (N-ob a o))
              (isProp→isSet (isContr→isProp isContrElUnit) _ _ (isContrElUnit .snd (isContrElUnit .fst)) refl)))
            (cong (N-ob b o) (isContrElUnit .snd u)))
          i))
  Psh-Σ-structure .Σ-Structure.ΣTmIso {Γ = Γ} A B .Iso.ret M =
    makeNatTransPath (funExt λ o → funExt λ u → ηSigma _ ∙ cong (M .N-ob o) (isContrElUnit .snd u))

  Psh-Σ-structure .Σ-Structure.pair[]Tm {Γ = Γ} {Δ = Δ} {A = A} {B = B} a b σ {b'} (e , pb') =
    Psh-Σ-structure .Σ-Structure.Σ[]Ty A B σ ,
    makeNatTransPathP refl _ (λ i o u →
      let
        σo : ∫U Γ .str .ob
        σo = ∫U-hom σ .fun .F-ob o
        av : El (A .fun .F-ob σo)
        av = a .N-ob σo (isContrElUnit .fst)
        bσ : Tm Δ ((B [ ⟨ a ⟩ ]Ty) [ σ ]Ty)
        bσ = b [ σ ]Tm
        cand : PathP (λ j → El (e j .fun .F-ob o)) (bσ .N-ob o u) (b' .N-ob o u)
        cand j = pb' j .N-ob o u
        bobj : (v : El (A .fun .F-ob σo))
             → Path (∫U (Γ ▹ A) .str .ob)
                    (o .fst , pairSigma (σ .N-ob (o .fst) (o .snd)) v)
                    (o .fst , (_⁺ {A = A} σ) .N-ob (o .fst) (pairSigma (o .snd) v))
        bobj v = ΣPathP (refl , cong₂ pairSigma (cong (σ .N-ob (o .fst)) (sym (fstPairSigma _ _))) (symP (sndPairSigma _ _)))
        sndPath : PathP (λ j → El (B .fun .F-ob (bobj av j))) (bσ .N-ob o u) (b' .N-ob o u)
        sndPath = ElPathP TU cand
      in congP (λ j z → pairSigma {B = λ v → B .fun .F-ob (bobj v j)} av z) sndPath i)
