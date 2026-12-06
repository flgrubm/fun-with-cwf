{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.TarskiPresheaf.Pi.TmNat where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.NaturalTransformation
open import CategoryTheory.Instances.Slice.Base
open import TarskiUniverse.Base
open import TarskiUniverse.Properties
open import Utils.TarskiPresheaf
open import ACwF.Base
open import ACwF.Pi
open import TarskiUniverse.Solver
open import Utils.InternalCategory
open import ACwF.Instances.TarskiPresheaf.Base
open import ACwF.Instances.TarskiPresheaf.Pi.Tm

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

  open [_]CodedCategory
  module PiTmNat (hasPiTU : hasPi TU) (hasEqTU : hasEq TU) (coded : [ TU ]CodedCategory C) where
    -- Definitions, Restrict, Nat and Tm, re-exported: Pi.agda opens only this.
    open PiTm C Univ hasPiTU hasEqTU coded public

    -- lam[]Tm: lam commutes with substitution.  Split off from Tm.agda for
    -- the same reason Tm.agda is split off from Nat.agda: so that an edit to it
    -- does not pay for app, lam and both round trips as well.
    --
    -- Like the block at the end of Nat.agda it sits outside the Γ,A,B-fixed
    -- layer, so that lamData can be instantiated at both Γ,A,B and Δ,Aσ,Bσ.  The
    -- assembly is exactly Π[]Ty-hom-canonical's — push a dependent path of
    -- indexed-Πs through ΠcodePathσ by congP₂ — and the content is lamNatσData,
    -- which like lamRestrict is just f .N-ob run along a path of
    -- ∫U (Γ ▹ A)-objects: here κσ's naturality square, glued to W₁σ-ob's
    -- pairSigma repackaging.
    module _ {Γ Δ : Ctx} (A : Functor (∫U Γ) (UCat TU))
             (B : Functor (∫U (Γ ▹ A)) (UCat TU))
             (f : Tm (Γ ▹ A) B) (σ : Δ ⟶ Γ) where
      private
        lamNatσData : (x : ∫U Δ .str .ob) (s : Fib (x .fst) .str .ob)
            {a₀ : El (PPathσ A B σ x i0 .fun .F-ob s)} {a₁ : El (PPathσ A B σ x i1 .fun .F-ob s)}
            (aP : PathP (λ i → El (PPathσ A B σ x i .fun .F-ob s)) a₀ a₁)
          → PathP (λ i → El ((B ∘F QPathσ A B σ x i) .fun .F-ob (s , aP i)))
                  (lamData A B f (∫U-hom σ .fun .F-ob x) s a₀)
                  (lamData (A [ σ ]Ty) (B [ σ ⁺ ]Ty) (f [ σ ⁺ ]Tm) x s a₁)
        lamNatσData x s {a₀} {a₁} aP = ElPathP TU c
          where
            obP : Path (∫U (Γ ▹ A) .str .ob)
                       (S-ob s , pairSigma {B = λ u → A .fun .F-ob (S-ob s , u)}
                                   (κσ σ x s i0) a₀)
                       (W₁σ A B σ x .fun .F-ob (s , a₁))
            obP = (λ i → S-ob s , pairSigma {B = λ u → A .fun .F-ob (S-ob s , u)}
                                    (κσ σ x s i) (aP i))
                ∙ W₁σ-ob A B σ x s a₁
            c : PathP (λ i → El (B .fun .F-ob (obP i)))
                      (lamData A B f (∫U-hom σ .fun .F-ob x) s a₀)
                      (lamData (A [ σ ]Ty) (B [ σ ⁺ ]Ty) (f [ σ ⁺ ]Tm) x s a₁)
            c i = f .N-ob (obP i) (isContrElUnit .fst)

        lamNatσ : (x : ∫U Δ .str .ob)
          → PathP (λ i → indexed-Π (x .fst) (PPathσ A B σ x i) (B ∘F QPathσ A B σ x i))
                  (lamElt A B f (∫U-hom σ .fun .F-ob x))
                  (lamElt (A [ σ ]Ty) (B [ σ ⁺ ]Ty) (f [ σ ⁺ ]Tm) x)
        lamNatσ x = indexed-Π≡P (PPathσ A B σ x)
                      (congP (λ i W → B ∘F W) (QPathσ A B σ x))
                      (λ i s → funExtDep (lamNatσData x s) i)

        -- Π[]Ty's own path, named so that the type and the body of
        -- lam[]Tm-at below refer to one elaboration of it rather than two.
        --
        -- Its signature makes Agda check `(ΠTy A B) [ σ ]Ty ⟅ c ⟆ ≡ Πcode … .fst`
        -- for Functor≡'s F and G.  That used to unfold ΠTy through the whole
        -- macro-generated code and took minutes.  The code is now opaque
        -- (rawΠcode in Definitions.agda), so the two sides are compared on their
        -- arguments and this is cheap.
        Π[]Tyσ : (ΠTy A B) [ σ ]Ty ≡ ΠTy (A [ σ ]Ty) (B [ σ ⁺ ]Ty)
        Π[]Tyσ = Functor≡ (Π[]Ty-ob A B σ) (Π[]Ty-hom A B σ)

      private
        lam[]Tm-path :
          PathP (λ i → Tm Δ (Π[]Tyσ i))
                (lam A B f [ σ ]Tm) (lam (A [ σ ]Ty) (B [ σ ⁺ ]Ty) (f [ σ ⁺ ]Tm))
        lam[]Tm-path = makeNatTransPathP refl Π[]Tyσ
          (λ i x u → invEq (ΠcodePathσ A B σ x i .snd) (lamNatσ x i))

      lam[]Tm-at : lam A B f [ σ ]Tm ≡Tm lam (A [ σ ]Ty) (B [ σ ⁺ ]Ty) (f [ σ ⁺ ]Tm)
      lam[]Tm-at = Π[]Tyσ , lam[]Tm-path
