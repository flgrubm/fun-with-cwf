{-# OPTIONS --lossy-unification #-}
module ACwF.Instances.PresheafU.Quotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using (subst⁻)
open import Cubical.Data.Sigma
open import Cubical.HITs.SetQuotients as SQ using (eq/)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import SetUniverse.Base
open import SetUniverse.Properties
open import Utils.PresheafU
open import Utils.SetUniverseQuotient
open import ACwF.Base
open import ACwF.Quotient
open import ACwF.Instances.PresheafU.Base

open Category
open Functor
open NatTrans

-- Quotient types in presheaves valued in a set universe with set quotients.
-- They are pointwise: at a stage `(c , ρ)` of `∫U Γ`, `QTy A R` is the
-- quotient of `A (c , ρ)` by `R` at the re-paired triple (as in the families
-- model, `ACwF.Instances.SetUniverse`), and a morphism acts on classes by the
-- action of `A`, which preserves the relation because `R` is a presheaf too.
-- At each stage `c` everything is the fibrewise construction of
-- `Utils.SetUniverseQuotient` over the code `Γ c`; what is left here is
-- naturality.  The retyped variables `q²` and `qQ` are transports of `q`, and
-- their action on elements is recovered from `q²≡q` and `qQ≡q`.
module _ {ℓob ℓhom ℓU ℓEl : Level} (C : Category ℓob ℓhom) (SU : SetUniverse ℓU ℓEl)
         (hasUnitSU : hasUnit SU) (hasΣSU : hasΣ SU) where
  open SetUniverse SU
  open hasUnit hasUnitSU
  open hasΣ hasΣSU
  open Algebraic (PRESHEAFU C SU)
  open CwF (Psh-CwF C SU hasUnitSU hasΣSU)
  open Fibrewise SU hasΣSU

  private
    variable
      Γ Δ : Ctx

    infixr 15 _∘P_
    _∘P_ = Category._∘_ (PRESHEAFU C SU)

    ttU : El UnitU
    ttU = isContrElUnit .fst

  -- The action of a type on a morphism of `C`, along a dependent path of
  -- its argument: it only depends on the underlying morphism of `C`.
  homO : (B : Ty Γ) {c d : C .ob} (f : C [ d , c ])
         {x x' : El (Γ .F-ob c)} {y y' : El (Γ .F-ob d)}
         (e : Γ .F-hom f x ≡ y) (e' : Γ .F-hom f x' ≡ y')
         {b : El (B .F-ob (c , x))} {b' : El (B .F-ob (c , x'))}
       → Over (λ x → B .F-ob (c , x)) b b'
       → -------------------------------------------------------------------------
         Over (λ y → B .F-ob (d , y)) (B .F-hom (f , e) b) (B .F-hom (f , e') b')
  homO {Γ = Γ} B {c} {d} f {y = y} {y'} e e' (overPath q h) =
    overPath base (λ i → F-hom-PathP B (f , e) (f , e') (λ j → c , q j) (λ j → d , base j) refl i (h i))
    where
      base : y ≡ y'
      base = sym e ∙∙ cong (Γ .F-hom f) q ∙∙ e'

  module Psh-Quot (hasQuotientSU : hasQuotient SU) where
    open hasQuotient hasQuotientSU

    -- At stage `c`: the fibrewise quotient over the code `Γ c`.
    module St {Γ : Ctx} {A : Ty Γ} (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (c : C .ob) =
      QuotRel hasQuotientSU (λ x → A .F-ob (c , x)) (λ w → R .F-ob (c , w))

    -- Re-pairing commutes with the action of a morphism `(f , e)` of `∫U Γ`:
    -- the three components of the moved triple are those of the triple of
    -- the moved components, by the β-laws of `pairSigma`.
    module _ {A : Ty Γ} {c d : C .ob} (f : C [ d , c ])
             {ρ : El (Γ .F-ob c)} {ρ' : El (Γ .F-ob d)} (e : Γ .F-hom f ρ ≡ ρ')
             (a b : El (A .F-ob (c , ρ))) where
      private
        Aᶜ : El (Γ .F-ob c) → U
        Aᶜ x = A .F-ob (c , x)

        Aᵈ : El (Γ .F-ob d) → U
        Aᵈ y = A .F-ob (d , y)

        moved : El ((Γ ▹ A ▹ A [ p ]Ty) .F-ob d)
        moved = (Γ ▹ A ▹ A [ p ]Ty) .F-hom f (pair² Aᶜ (ρ , a , b))

        -- the second component of the moved triple
        moved₂ : Over Aᵈ (unpair² Aᵈ moved .snd .fst) (A .F-hom (f , e) a)
        moved₂ =  congO Aᵈ {f = fstSigma} sndSigma (fstPairSigma _ _)
               ∙O sndPairO Aᵈ _ _
               ∙O homO A f refl e (unpair²-pair²O₂ Aᶜ (ρ , a , b))

        -- the third component of the moved triple
        moved₃ : Over Aᵈ (unpair² Aᵈ moved .snd .snd) (A .F-hom (f , e) b)
        moved₃ =  overPath (cong fstSigma (fstPairSigma _ _)) (sndPairSigma _ _)
               ∙O homO A f _ e (unpair²-pair²O₃ Aᶜ (ρ , a , b))

        unpair²-moved : unpair² Aᵈ moved ≡ (ρ' , A .F-hom (f , e) a , A .F-hom (f , e) b)
        unpair²-moved = ΣPathP (moved₂ .Over.base , ΣPathP (moved₂ .Over.path ,
                                                             over Aᵈ moved₃ (moved₂ .Over.base)))

      pair²Nat : moved ≡ pair² Aᵈ (ρ' , A .F-hom (f , e) a , A .F-hom (f , e) b)
      pair²Nat = sym (pair²-unpair² Aᵈ moved) ∙ cong (pair² Aᵈ) unpair²-moved

    -- The quotient type: pointwise, acting on classes by `A`.
    Psh-QTy : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
            → -------------------------------------------
              Ty Γ
    Psh-QTy A R .F-ob (c , ρ)  = St.Q R c ρ
    Psh-QTy A R .F-hom (f , e) =
      quotMap hasQuotientSU (A .F-hom (f , e)) (λ a b r → eq/ _ _ (R .F-hom (f , pair²Nat {A = A} f e a b) r))
    Psh-QTy A R .F-id          = funExt (quotMap-id hasQuotientSU (funExt⁻ (A .F-id)))
    Psh-QTy A R .F-seq f g     = funExt (quotMap-seq hasQuotientSU (funExt⁻ (A .F-seq f g)))

    -- | The retyped second variable

    -- `A [ σ ]` weakened by itself
    A¹ : (A : Ty Γ) (σ : Δ ⟶ Γ) → Ty (Δ ▹ A [ σ ]Ty)
    A¹ A σ = A [ σ ]Ty [ p {A = A [ σ ]Ty} ]Ty

    -- the type of `q²`, as a path
    q²-ty : {A : Ty Γ} (σ : Δ ⟶ Γ)
          → ---------------------------------------------------------------
            A [ p {A = A} ]Ty [ σ ⁺ ∘P p {A = A¹ A σ} ]Ty ≡ A¹ A σ [ p {A = A¹ A σ} ]Ty
    q²-ty {A = A} σ =
        [][]Ty (A [ p {A = A} ]Ty) (p {A = A¹ A σ}) (σ ⁺)
      ∙ cong (_[ p {A = A¹ A σ} ]Ty)
             (sym ([][]Ty A (σ ⁺) (p {A = A})) ∙ cong (A [_]Ty) (p∘⁺ σ) ∙ [][]Ty A (p {A = A [ σ ]Ty}) σ)

    Psh-q² : {A : Ty Γ} (σ : Δ ⟶ Γ)
           → ------------------------------------------------------------------
             Tm (Δ ▹ A [ σ ]Ty ▹ A¹ A σ) (A [ p {A = A} ]Ty [ σ ⁺ ∘P p {A = A¹ A σ} ]Ty)
    Psh-q² {A = A} σ = subst (Tm _) (sym (q²-ty σ)) (q {A = A¹ A σ})

    Psh-q²≡q : {A : Ty Γ} (σ : Δ ⟶ Γ)
             → ---------------------
               Psh-q² {A = A} σ ≡Tm q {A = A¹ A σ}
    Psh-q²≡q {A = A} σ = subst≡Tm (sym (q²-ty σ)) (q {A = A¹ A σ})

    -- `q²` at a stage is `b` moved along the β-law of the pair
    q²-ob : {A : Ty Γ} (σ : Δ ⟶ Γ) (c : C .ob) (w : El ((Δ ▹ A [ σ ]Ty ▹ A [ σ ]Ty [ p ]Ty) .F-ob c))
          → ----------------------------------------------------------------------------------------
            Psh-q² {A = A} σ .N-ob (c , w) ttU
            ≡ subst (λ y → El (A .F-ob (c , y)))
                    (sym (fstPairSigma {B = λ y → A .F-ob (c , y)} (σ .N-ob c (fstSigma (fstSigma w))) (sndSigma (fstSigma w))))
                    (sndSigma w)
    q²-ob {A = A} σ c w = sym (fromPathP (ElPathP SU (symP (λ i → Psh-q²≡q {A = A} σ .snd i .N-ob (c , w) ttU))))

    -- `σ ⁺²` at a stage is `sub²`
    ⁺²-ob : {A : Ty Γ} (σ : Δ ⟶ Γ) (c : C .ob) (w : El ((Δ ▹ A [ σ ]Ty ▹ A [ σ ]Ty [ p ]Ty) .F-ob c))
          → ----------------------------------------------------------------------------------------
            ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ .N-ob c w ≡ sub² (λ y → A .F-ob (c , y)) (σ .N-ob c) w
    ⁺²-ob {A = A} σ c w = cong (pairSigma _) (q²-ob σ c w)

    -- | Naturality of the quotient type

    -- the relations of `QTy A R [ σ ]` and `QTy (A [ σ ]) (R [ σ ⁺² ])` at a stage agree
    relEq : {A : Ty Γ} (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (σ : Δ ⟶ Γ) (c : C .ob) (y : El (Δ .F-ob c))
            (a b : El (A .F-ob (c , σ .N-ob c y)))
          → -----------------------------------------------------------------------------------------------
            R .F-ob (c , pair² (λ x → A .F-ob (c , x)) (σ .N-ob c y , a , b))
            ≡ R .F-ob (c , ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ .N-ob c (pair² (λ z → A .F-ob (c , σ .N-ob c z)) (y , a , b)))
    relEq {A = A} R σ c y a b =
        funExt⁻ (funExt⁻ (relSub² (λ x → A .F-ob (c , x)) (σ .N-ob c) (λ w → R .F-ob (c , w)) y) a) b
      ∙ cong (λ w → R .F-ob (c , w))
             (sym (⁺²-ob σ c (pair² (λ z → A .F-ob (c , σ .N-ob c z)) (y , a , b))))

    -- the fibrewise naturality at stage `c`
    module Nat {Γ Δ : Ctx} {A : Ty Γ} (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (σ : Δ ⟶ Γ) (c : C .ob) =
      QuotNat hasQuotientSU (σ .N-ob c) (λ x → A .F-ob (c , x))
        (λ x a b → R .F-ob (c , pair² (λ y → A .F-ob (c , y)) (x , a , b)))
        (λ y a b → R .F-ob (c , ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ .N-ob c
                                  (pair² (λ z → A .F-ob (c , σ .N-ob c z)) (y , a , b))))
        (relEq R σ c)

    -- the two relations as a path
    relPath : {A : Ty Γ} (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (σ : Δ ⟶ Γ) (c : C .ob) (y : El (Δ .F-ob c))
            → ----------------------------------------------------------------------------------------
              Path (El (A .F-ob (c , σ .N-ob c y)) → El (A .F-ob (c , σ .N-ob c y)) → U)
                   (λ a b → R .F-ob (c , pair² (λ x → A .F-ob (c , x)) (σ .N-ob c y , a , b)))
                   (λ a b → R .F-ob (c , ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ .N-ob c
                                           (pair² (λ z → A .F-ob (c , σ .N-ob c z)) (y , a , b))))
    relPath R σ c y = funExt λ a → funExt λ b → relEq R σ c y a b

    -- The two quotients agree on objects by `relEq`, and act on classes
    -- by the same map; the proofs that it preserves the relations agree,
    -- being paths in a set quotient.
    module _ {A : Ty Γ} (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (σ : Δ ⟶ Γ) where
      private
        lhs rhs : Ty Δ
        lhs = Psh-QTy A R [ σ ]Ty
        rhs = Psh-QTy (A [ σ ]Ty) (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty)

      Psh-Q[]Ty-ob : (x : ∫U Δ .ob) → lhs .F-ob x ≡ rhs .F-ob x
      Psh-Q[]Ty-ob x = Nat.Qeq R σ (x .fst) (x .snd)

      private
        Q[]Ty-hom : {x y : ∫U Δ .ob} (f : ∫U Δ [ x , y ])
                  → PathP (λ i → El (Psh-Q[]Ty-ob x i) → El (Psh-Q[]Ty-ob y i)) (lhs .F-hom f) (rhs .F-hom f)
        Q[]Ty-hom f = quotMap-PathP hasQuotientSU (A .F-hom (∫U-hom σ .F-hom f)) _ _

      Psh-Q[]Ty' : lhs ≡ rhs
      Psh-Q[]Ty' = Functor≡ Psh-Q[]Ty-ob Q[]Ty-hom

    Psh-Q[]Ty : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (σ : Δ ⟶ Γ)
              → -----------------------------------------------------------
                Psh-QTy A R [ σ ]Ty ≡ Psh-QTy (A [ σ ]Ty) (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty)
    Psh-Q[]Ty A R σ = Psh-Q[]Ty' R σ

    -- | Introduction

    Psh-Qclass : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)}
               → Tm Γ A
               → -----------------
                 Tm Γ (Psh-QTy A R)
    Psh-Qclass a .N-ob x u = classQuot (a .N-ob x u)
    Psh-Qclass a .N-hom f  = funExt λ u →
      cong classQuot (funExt⁻ (a .N-hom f) u) ∙ sym (quotMap-class hasQuotientSU _ _ (a .N-ob _ u))

    -- a class lies over `Psh-Q[]Ty`
    Psh-Qclass[]Tm : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (a : Tm Γ A) (σ : Δ ⟶ Γ)
                   → -------------------------------------------------------------------
                     Psh-Qclass {R = R} a [ σ ]Tm
                     ≡Tm Psh-Qclass {R = R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty} (a [ σ ]Tm)
    Psh-Qclass[]Tm {A = A} {R = R} a σ =
      Psh-Q[]Ty A R σ ,
      makeNatTransPathP refl (Psh-Q[]Ty A R σ)
        (λ i x u → classQuot {R = relPath R σ (x .fst) (x .snd) i} (a .N-ob (∫U-hom σ .F-ob x) u))

    -- | The retyped variable of the quotient

    -- the quotient type of the substituted data
    Psh-Qσ : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (σ : Δ ⟶ Γ)
           → ---------------------------------------------------
             Ty Δ
    Psh-Qσ A R σ = Psh-QTy (A [ σ ]Ty) (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty)

    qQ-ty : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (σ : Δ ⟶ Γ)
          → ---------------------------------------------------------------------
            Psh-QTy A R [ σ ∘P p {A = Psh-Qσ A R σ} ]Ty ≡ Psh-Qσ A R σ [ p {A = Psh-Qσ A R σ} ]Ty
    qQ-ty {A = A} {R = R} σ =
      [][]Ty (Psh-QTy A R) (p {A = Psh-Qσ A R σ}) σ ∙ cong (_[ p {A = Psh-Qσ A R σ} ]Ty) (Psh-Q[]Ty A R σ)

    Psh-qQ : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (σ : Δ ⟶ Γ)
           → ----------------------------------------------------------------
             Tm (Δ ▹ Psh-Qσ A R σ) (Psh-QTy A R [ σ ∘P p {A = Psh-Qσ A R σ} ]Ty)
    Psh-qQ {A = A} {R = R} σ = subst (Tm _) (sym (qQ-ty σ)) (q {A = Psh-Qσ A R σ})

    Psh-qQ≡q : {A : Ty Γ} {R : Ty (Γ ▹ A ▹ A [ p ]Ty)} (σ : Δ ⟶ Γ)
             → ------------------------------------------------------
               Psh-qQ {R = R} σ ≡Tm q {A = Psh-Qσ A R σ}
    Psh-qQ≡q {A = A} {R = R} σ = subst≡Tm (sym (qQ-ty σ)) (q {A = Psh-Qσ A R σ})

    -- `qQ` at a stage is the variable moved along `Qeq`
    qQ-ob : {A : Ty Γ} (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (σ : Δ ⟶ Γ) (c : C .ob)
            (s : El ((Δ ▹ Psh-QTy (A [ σ ]Ty) (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty)) .F-ob c))
          → ---------------------------------------------------------------------------------------
            Psh-qQ {R = R} σ .N-ob (c , s) ttU ≡ subst⁻ El (Nat.Qeq R σ c (fstSigma s)) (sndSigma s)
    qQ-ob R σ c s =
      sym (fromPathP (ElPathP SU {e' = sym (Nat.Qeq R σ c (fstSigma s))}
                                 (symP (λ i → Psh-qQ≡q {R = R} σ .snd i .N-ob (c , s) ttU))))

    -- | The class of the last variable

    Psh-qClass : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
               → ------------------------------------------
                 Tm (Γ ▹ A) (Psh-QTy A R [ p ]Ty)
    Psh-qClass A R .N-ob x u = classQuot (sndSigma (x .snd))
    Psh-qClass A R .N-hom {x} (f , e) = funExt λ u →
      cong classQuot (funExt⁻ (q {A = A} .N-hom (f , e)) u)
      ∙ sym (quotMap-class hasQuotientSU _ _ (sndSigma (x .snd)))

    Psh-qClass≡ : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
                → ---------------------------------------------------------------------------------
                  Psh-qClass A R
                  ≡Tm Psh-Qclass {R = R [ ⟪ p {A = A} ⁺ ∘P p , Psh-q² {A = A} (p {A = A}) ⟫ ]Ty} (q {A = A})
    Psh-qClass≡ A R =
      Psh-Q[]Ty A R (p {A = A}) ,
      makeNatTransPathP refl (Psh-Q[]Ty A R (p {A = A}))
        (λ i x u → classQuot {R = relPath R (p {A = A}) (x .fst) (x .snd) i} (sndSigma (x .snd)))

    -- the class of the last variable as a substitution
    Psh-classSub : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
                 → ----------------------------------------
                   Γ ▹ A ⟶ Γ ▹ Psh-QTy A R
    Psh-classSub A R = ⟪ p , Psh-qClass A R ⟫

    -- | Related variables have equal classes

    -- the projections of two variables related by `R` to `Γ ▹ A`
    fstVarP sndVarP : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) → Γ ▹ A ▹ A [ p ]Ty ▹ R ⟶ Γ ▹ A
    fstVarP A R = p {A = A [ p ]Ty} ∘P p {A = R}
    sndVarP A R = p {A = A} ⁺ ∘P p {A = R}

    Qsound-ty : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
              → ----------------------------------------------------------------------
                Psh-QTy A R [ p {A = A} ]Ty [ fstVarP A R ]Ty ≡ Psh-QTy A R [ p {A = A} ]Ty [ sndVarP A R ]Ty
    Qsound-ty A R =
        sym ([][]Ty (Psh-QTy A R) (fstVarP A R) p)
      ∙ cong (Psh-QTy A R [_]Ty) pfs
      ∙ [][]Ty (Psh-QTy A R) (sndVarP A R) p
      where
        pfs : p {A = A} ∘P fstVarP A R ≡ p {A = A} ∘P sndVarP A R
        pfs = makeNatTransPath (funExt λ c → funExt λ z → sym (fstPairSigma _ _))

    Qsound-ob : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (c : C .ob)
                (z : El ((Γ ▹ A ▹ A [ p ]Ty ▹ R) .F-ob c))
              → -------------------------------------------------------------------------
                PathP (λ i → El (Qsound-ty A R i .F-ob (c , z)))
                      (Psh-qClass A R .N-ob (c , fstVarP A R .N-ob c z) ttU)
                      (Psh-qClass A R .N-ob (c , sndVarP A R .N-ob c z) ttU)
    Qsound-ob A R c z = ElPathP SU (St.sound-over R c z .Over.path)

    Psh-Qsound : (A : Ty Γ) (R : Ty (Γ ▹ A ▹ A [ p ]Ty))
               → ---------------------------------------------------------------
                 Psh-qClass A R [ fstVarP A R ]Tm ≡Tm Psh-qClass A R [ sndVarP A R ]Tm
    Psh-Qsound A R =
      Qsound-ty A R ,
      makeNatTransPathP refl (Qsound-ty A R) (λ i x u → Qsound-ob A R (x .fst) (x .snd) i)

    -- | Elimination: the fibrewise eliminator at each stage, its naturality,
    -- and its β-law.
    module _ {A : Ty Γ} (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (P : Ty (Γ ▹ Psh-QTy A R)) where
      private
        Q : Ty Γ
        Q = Psh-QTy A R

        Pᶜ : (c : C .ob) → El ((Γ ▹ Q) .F-ob c) → U
        Pᶜ c s = P .F-ob (c , s)

        Cases : Type (ℓ-max (ℓ-max ℓob ℓhom) ℓEl)
        Cases = Tm (Γ ▹ A) (P [ Psh-classSub A R ]Ty)

        cases : Cases → (c : C .ob) (u : El UnitU) (w : El ((Γ ▹ A) .F-ob c)) → El (Pᶜ c (St.cls R c w))
        cases m c u w = m .N-ob (c , w) u

      -- `m` respects `R` at every stage
      Psh-Respects : Cases → Type (ℓ-max ℓob ℓEl)
      Psh-Respects m = (c : C .ob) (u : El UnitU) → St.Respects R c (Pᶜ c) (cases m c u)

      -- the respect condition of the structure, at a stage
      Psh-respStage : (m : Cases) → m [ fstVarP A R ]Tm ≡Tm m [ sndVarP A R ]Tm → Psh-Respects m
      Psh-respStage m r c u =
        St.toRespects R c (Pᶜ c) (cases m c u) (λ z → ElPathP SU (λ i → r .snd i .N-ob (c , z) u))

      -- the class of the last variable commutes with the action of `f`
      clsNat : {c d : C .ob} (f : C [ d , c ]) (w : El ((Γ ▹ A) .F-ob c))
             → ------------------------------------------------------------------------------
               St.cls R d ((Γ ▹ A) .F-hom f w) ≡ (Γ ▹ Q) .F-hom f (St.cls R c w)
      clsNat f w = funExt⁻ (Psh-classSub A R .N-hom f) w

      private
        elimOb : (m : Cases) → Psh-Respects m → (c : C .ob) (u : El UnitU) (s : El ((Γ ▹ Q) .F-ob c)) → El (Pᶜ c s)
        elimOb m r c u = St.elim R c (Pᶜ c) (cases m c u) (r c u)

        elimOb-β : (m : Cases) (r : Psh-Respects m) (c : C .ob) (u : El UnitU) (w : El ((Γ ▹ A) .F-ob c))
                 → elimOb m r c u (St.cls R c w) ≡ cases m c u w
        elimOb-β m r c u = St.elim-β R c (Pᶜ c) (cases m c u) (r c u)

        module _ (m : Cases) (r : Psh-Respects m) {c d : C .ob} (f : C [ d , c ]) (u : El UnitU) where

          -- naturality at a class: both sides are the cases, by the
          -- β-law and the naturality of the cases
          elimNat-cls : (w : El ((Γ ▹ A) .F-ob c))
                      → elimOb m r d u ((Γ ▹ Q) .F-hom f (St.cls R c w))
                      ≡ P .F-hom (f , refl) (elimOb m r c u (St.cls R c w))
          elimNat-cls w = over≡ (Pᶜ d)
            (  congO (Pᶜ d) (elimOb m r d u) (sym (clsNat f w))
            ∙O overPath refl (elimOb-β m r d u ((Γ ▹ A) .F-hom f w))
            ∙O overPath refl (funExt⁻ (m .N-hom {c , w} {d , (Γ ▹ A) .F-hom f w} (f , refl)) u)
            ∙O homO P f _ refl (overPath refl (sym (elimOb-β m r c u w))))

          -- naturality along `(f , refl)` at every element, from the case of
          -- classes by `cls-ext`
          elimNat-pt : (s : El ((Γ ▹ Q) .F-ob c))
                     → elimOb m r d u ((Γ ▹ Q) .F-hom f s) ≡ P .F-hom (f , refl) (elimOb m r c u s)
          elimNat-pt = funExt⁻ (St.cls-ext R c (λ s → Pᶜ d ((Γ ▹ Q) .F-hom f s))
                                  (λ s → elimOb m r d u ((Γ ▹ Q) .F-hom f s))
                                  (λ s → P .F-hom (f , refl) (elimOb m r c u s))
                                  elimNat-cls)

          -- naturality along any morphism `(f , e)` of `∫U (Γ ▹ Q)`, from the case `e = refl`
          elimNat : {s : El ((Γ ▹ Q) .F-ob c)} {s' : El ((Γ ▹ Q) .F-ob d)} (e : (Γ ▹ Q) .F-hom f s ≡ s')
                  → elimOb m r d u s' ≡ P .F-hom (f , e) (elimOb m r c u s)
          elimNat {s} e = over≡ (Pᶜ d)
            (  congO (Pᶜ d) (elimOb m r d u) (sym e)
            ∙O overPath refl (elimNat-pt s)
            ∙O homO P f refl e (overPath refl refl))

      Psh-quotElim : (m : Cases) → Psh-Respects m → Tm (Γ ▹ Q) P
      Psh-quotElim m r .N-ob (c , s) u = elimOb m r c u s
      Psh-quotElim m r .N-hom (f , e)  = funExt λ u → elimNat m r f u e

      -- the β-law: the eliminator at classes is the cases
      Psh-quotElimβ : (m : Cases) (r : Psh-Respects m)
                    → ------------------------------------------
                      Psh-quotElim m r [ Psh-classSub A R ]Tm ≡ m
      Psh-quotElimβ m r = makeNatTransPath (funExt λ x → funExt λ u → elimOb-β m r (x .fst) u (x .snd))

    -- | Naturality of the eliminator
    module _ {A : Ty Γ} (R : Ty (Γ ▹ A ▹ A [ p ]Ty)) (P : Ty (Γ ▹ Psh-QTy A R))
             (m : Tm (Γ ▹ A) (P [ Psh-classSub A R ]Ty)) (r : Psh-Respects R P m)
             (σ : Δ ⟶ Γ)
             (m' : Tm (Δ ▹ A [ σ ]Ty)
                      (P [ ⟪ σ ∘P p , Psh-qQ {R = R} σ ⟫ ]Ty
                        [ Psh-classSub (A [ σ ]Ty) (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty) ]Ty))
             (pm : m [ σ ⁺ ]Tm ≡Tm m')
             (r' : Psh-Respects (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty) (P [ ⟪ σ ∘P p , Psh-qQ {R = R} σ ⟫ ]Ty) m')
             where

      -- the weakening at a stage is the one of `Nat`, up to `qQ-ob`
      ωeq : (c : C .ob) (s : El ((Δ ▹ Psh-QTy (A [ σ ]Ty) (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty)) .F-ob c))
          → Nat.wkQ R σ c s ≡ ⟪ σ ∘P p , Psh-qQ {R = R} σ ⟫ .N-ob c s
      ωeq c s = cong (pairSigma _) (sym (qQ-ob R σ c s))

      -- the cases agree along weakening, at a stage
      pmStage : (c : C .ob) (u : El UnitU) (w : El ((Δ ▹ A [ σ ]Ty) .F-ob c))
              → Over (λ s → P .F-ob (c , s)) (m .N-ob (c , Nat.wkA R σ c w) u) (m' .N-ob (c , w) u)
      pmStage c u w =
        overPath (sym (Nat.cls-nat R σ c w)
                 ∙ ωeq c (St.cls (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty) c w))
                 (ElPathP SU (λ i → pm .snd i .N-ob (c , w) u))

      Psh-quotElim[]Tm : Psh-quotElim R P m r [ ⟪ σ ∘P p , Psh-qQ {R = R} σ ⟫ ]Tm
                       ≡ Psh-quotElim (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty)
                                      (P [ ⟪ σ ∘P p , Psh-qQ {R = R} σ ⟫ ]Ty) m' r'
      Psh-quotElim[]Tm = makeNatTransPath (funExt λ x → funExt λ u →
        Nat.elim-nat-ω R σ (x .fst) (⟪ σ ∘P p , Psh-qQ {R = R} σ ⟫ .N-ob (x .fst)) (ωeq (x .fst))
                       (λ s → P .F-ob (x .fst , s)) (λ w → m .N-ob (x .fst , w) u) (r (x .fst) u)
                       (λ w → m' .N-ob (x .fst , w) u) (r' (x .fst) u) (pmStage (x .fst) u) (x .snd))

    Psh-Quot-Structure : Quot-Structure (Psh-CwF C SU hasUnitSU hasΣSU)
    Psh-Quot-Structure .Quot-Structure.QTy A R                   = Psh-QTy A R
    Psh-Quot-Structure .Quot-Structure.q² {A = A} σ              = Psh-q² {A = A} σ
    Psh-Quot-Structure .Quot-Structure.q²≡q {A = A} σ            = Psh-q²≡q {A = A} σ
    Psh-Quot-Structure .Quot-Structure.Q[]Ty A R σ               = Psh-Q[]Ty A R σ
    Psh-Quot-Structure .Quot-Structure.Qclass a                  = Psh-Qclass a
    Psh-Quot-Structure .Quot-Structure.Qclass[]Tm a σ            = Psh-Qclass[]Tm a σ
    Psh-Quot-Structure .Quot-Structure.qQ {A = A} {R = R} σ      = Psh-qQ {A = A} {R = R} σ
    Psh-Quot-Structure .Quot-Structure.qQ≡q {A = A} {R = R} σ    = Psh-qQ≡q {A = A} {R = R} σ
    Psh-Quot-Structure .Quot-Structure.qClass A R                = Psh-qClass A R
    Psh-Quot-Structure .Quot-Structure.qClass≡ A R               = Psh-qClass≡ A R
    Psh-Quot-Structure .Quot-Structure.Qsound A R                = Psh-Qsound A R
    Psh-Quot-Structure .Quot-Structure.Quot-elim A R P m r       = Psh-quotElim R P m (Psh-respStage R P m r)
    Psh-Quot-Structure .Quot-Structure.Quot-elimβ A R P m r      = Psh-quotElimβ R P m (Psh-respStage R P m r)
    Psh-Quot-Structure .Quot-Structure.Quot-elim[]Tm A R P m r σ {m'} pm r' =
      Psh-quotElim[]Tm R P m (Psh-respStage R P m r) σ m' pm
        (Psh-respStage (R [ ⟪ σ ⁺ ∘P p , Psh-q² {A = A} σ ⟫ ]Ty) (P [ ⟪ σ ∘P p , Psh-qQ {R = R} σ ⟫ ]Ty) m' r')
