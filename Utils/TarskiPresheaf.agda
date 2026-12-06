module Utils.TarskiPresheaf where

open import TarskiUniverse.Base

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import CategoryTheory.Category
open import CategoryTheory.Functor
open import CategoryTheory.NaturalTransformation
open import CategoryTheory.Instances.Functors
open import Utils.InternalCategory
open import TarskiUniverse.Solver

open import TarskiUniverse.Base
open import TarskiUniverse.Properties

open hasSigma
open [_]CodedCategory
open Category
open CategoryStr
open isCategory
open Functor
open FunctorStr
open isFunctor

module _ {ℓob ℓhom ℓU ℓEl : Level} (C : Category ℓob ℓhom) {U : Type ℓU} (TU : BareTarskiUniverse ℓEl U) where
  PresheafU = Functor (C ^op) (UCat TU)
  PRESHEAFU = FUNCTOR (C ^op) (UCat TU)

module _ {ℓob ℓhom ℓU ℓEl : Level} {C : Category ℓob ℓhom} {U : Type ℓU} {TU : BareTarskiUniverse ℓEl U} where
  open BareTarskiUniverse TU
  module Base (F : PresheafU C TU) where

    private
      ∫ob : Type (ℓ-max ℓob ℓEl)
      ∫ob = Σ[ c ∈ C .str .ob ] (El (F ⟅ c ⟆))

    private
      ∫Hom[_,_] : ∫ob → ∫ob → Type (ℓ-max ℓhom ℓEl)
      ∫Hom[_,_] (c , x) (d , y) = Σ[ f ∈ C [ d , c ] ] (F ⟪ f ⟫) x ≡ y

      _∫⋆_ : {x y z : ∫ob} → ∫Hom[ x , y ] → ∫Hom[ y , z ] → ∫Hom[ x , z ]
      _∫⋆_ f g .fst = (g .fst) ⋆⟨ C ⟩ (f .fst)
      _∫⋆_ {x} {y} {z} (f , p) (g , q) .snd =
        funExt⁻ (F .isFun .F-seq f g) (x .snd) ∙ cong (F .fun .F-hom g) p ∙ q

      ∫Hom≡ : {x y : ∫ob} {f g : ∫Hom[ x , y ]} → f .fst ≡ g .fst → f ≡ g
      ∫Hom≡ {x} {y} {f = (f , p)} {g = (g , q)} eq =
        ΣPathP (eq , (isProp→PathP (λ i → isSetEl (F .fun .F-ob (y .fst)) _ _) p q))
      ∫HomPathP : ∀ {x} {x'} {y} {y'} (f : ∫Hom[ x , y ]) (g : ∫Hom[ x' , y' ])
        → (x≡x' : x ≡ x') → (y≡y' : y ≡ y')
        → PathP (λ i → C [ y≡y' i .fst , x≡x' i .fst ]) (f .fst) (g .fst)
        → PathP (λ i → ∫Hom[ x≡x' i , y≡y' i ]) f g
      ∫HomPathP {y = y} f g x≡x' y≡y' path =
        ΣPathP (path , isProp→PathP (λ j → isSetEl (F .fun .F-ob (y≡y' j .fst)) _ _) (f .snd) (g .snd))

    ∫U : Category _ _
    ∫U .str .ob = ∫ob
    ∫U .str .Hom[_,_] = ∫Hom[_,_]
    ∫U .str .id .fst = C .str .id
    ∫U .str .id {x} .snd = funExt⁻ (F .isFun .F-id) (x .snd)
    ∫U .str ._⋆_ = _∫⋆_
    ∫U .isCat .⋆IdL {x} {y} f = ∫Hom≡ (C .isCat .⋆IdR (f .fst))
    ∫U .isCat .⋆IdR {x} {y} f = ∫Hom≡ (C .isCat .⋆IdL (f .fst))
    ∫U .isCat .⋆Assoc f g h =
      ∫Hom≡ ((C ^op) .isCat .⋆Assoc (f .fst) (g .fst) (h .fst))
    ∫U .isCat .isSetHom {a} {b} =
      isSetΣSndProp (C .isCat .isSetHom) λ f → isSetEl (F .fun .F-ob (b .fst)) _ _

    ∫U-Hom-PathP : ∀ {x} {x'} {y} {y'} (f : ∫U [ x , y ]) (g : ∫U [ x' , y' ])
      → (x≡x' : x ≡ x') → (y≡y' : y ≡ y')
      → PathP (λ i → C [ y≡y' i .fst , x≡x' i .fst ]) (f .fst) (g .fst)
      → PathP (λ i → ∫U [ x≡x' i , y≡y' i ]) f g
    ∫U-Hom-PathP = ∫HomPathP

  open Base public

  module Properties where
    -- The witness of ∫U-hom's action on morphisms.  It is an equation in a set,
    -- so nothing depends on what it is, and it is opaque: two morphisms of ∫U Γ
    -- built by ∫U-hom are then compared on their arguments, and not by
    -- unfolding this composite on both sides.
    opaque
      ∫U-hom-witness : {Γ Δ : PresheafU C TU} (η : NatTrans Δ Γ) {I J : C .str .ob} (f : C [ J , I ])
                       {x : El (Δ ⟅ I ⟆)} {y : El (Δ ⟅ J ⟆)}
                     → (Δ ⟪ f ⟫) x ≡ y
                     → (Γ ⟪ f ⟫) (NatTrans.N-ob η I x) ≡ NatTrans.N-ob η J y
      ∫U-hom-witness {Γ} {Δ} η {I} {J} f {x} {y} p =
              (Γ ⟪ f ⟫) (NatTrans.N-ob η I x)
            ≡⟨ funExt⁻ (sym (η .NatTrans.isNat .isNatTrans.N-hom f)) x ⟩
              η .NatTrans.N-ob J (Δ .fun .F-hom f x)
            ≡⟨ cong (η .NatTrans.N-ob J) p ⟩
              η .NatTrans.N-ob J y
            ∎

    ∫U-hom : {Γ Δ : PresheafU C TU} → NatTrans Δ Γ → Functor (∫U Δ) (∫U Γ)
    ∫U-hom {Γ} {Δ} η .fun .F-ob (I , x) = I , η . NatTrans.N-ob I x
    ∫U-hom {Γ} {Δ} η .fun .F-hom {I , x} {J , y} (f , p) = f , ∫U-hom-witness η f p
    ∫U-hom {Γ} {Δ} η .isFun .F-id {c , _} = ΣPathP ( refl , isSetEl (Γ ⟅ c ⟆) _ _ _ _)
    ∫U-hom {Γ} {Δ} η .isFun .F-seq {z = c , _} f g = ΣPathP ( refl , isSetEl (Γ ⟅ c ⟆) _ _ _ _)

    ∫U-id : {Γ : PresheafU C TU} → ∫U-hom (idTrans Γ) ≡ Id
    ∫U-id {Γ} = Functor≡
      (λ _ → refl)
      (λ {_} {c'} (f , p) → ΣPathP (refl , isSetEl (Γ .fun .F-ob (c' .fst)) _ _ _ _))

    ∫U-seq : {Γ Δ Ε : PresheafU C TU} {f : NatTrans Γ Δ} {g : NatTrans Δ Ε}
      → ∫U-hom (f ⋆⟨ PRESHEAFU C TU ⟩ g) ≡ (∫U-hom g) ∘F (∫U-hom f)
    ∫U-seq {_} {_} {Ε}= Functor≡
      (λ _ → refl)
      (λ {_} {c'} (f , p) → ΣPathP (refl , isSetEl (Ε .fun .F-ob (c' .fst)) _ _ _ _))

  open Properties public

-- ∫U is functorial in the *base* category, dually to ∫U-hom above (which varies
-- the presheaf and keeps the base fixed).  A functor of bases J and a presheaf R
-- on the target induce an inclusion of Grothendieck constructions; every proof
-- component passes through unchanged, since (R ∘F J) ⟪ m ⟫ is R ⟪ J ⟪ m ⟫ ⟫.
module _ {ℓob ℓhom ℓob' ℓhom' ℓU ℓEl : Level}
         {C : Category ℓob ℓhom} {D : Category ℓob' ℓhom'}
         {U : Type ℓU} {TU : BareTarskiUniverse ℓEl U}
         (J : Functor (D ^op) (C ^op)) (R : PresheafU C TU) where

  ∫U-base : Functor (∫U (R ∘F J)) (∫U R)
  ∫U-base .fun .F-ob (d , v) = J .fun .F-ob d , v
  ∫U-base .fun .F-hom (m , p) = J .fun .F-hom m , p
  ∫U-base .isFun .F-id = ∫U-Hom-PathP R _ _ refl refl (J .isFun .F-id)
  ∫U-base .isFun .F-seq _ _ = ∫U-Hom-PathP R _ _ refl refl (J .isFun .F-seq _ _)

module _ {ℓob ℓhom ℓU ℓEl : Level} {C : Category ℓob ℓhom} {U : Type ℓU} {TU : BareTarskiUniverse ℓEl U} {Γ : PresheafU C TU}
         (A : Functor (∫U Γ) (UCat TU)) where
  open BareTarskiUniverse TU

  -- A.F-hom depends only on the C-morphism, not the proof in ∫V Γ
  F-hom-PathP : {x x' y y' : (∫U Γ) .str .ob}
              → (f : ∫U Γ [ x , y ]) (g : ∫U Γ [ x' , y' ])
              → (x≡x' : x ≡ x') (y≡y' : y ≡ y')
              → PathP (λ i → Hom[ C .str , y≡y' i .fst ] (x≡x' i .fst)) (f .fst) (g .fst)   -- always refl when same C-arrow
              → PathP (λ i → El (A .fun .F-ob (x≡x' i)) → El (A .fun .F-ob (y≡y' i)))
                      (A .fun .F-hom f) (A .fun .F-hom g)
  F-hom-PathP f g x≡x' y≡y' p i = A .fun .F-hom (∫U-Hom-PathP Γ f g x≡x' y≡y' p i)

  F-id-PathP : ∀ {ob} proof → A .fun .F-hom {ob} (C .str .id , proof) ≡ λ x → x
  F-id-PathP proof = F-hom-PathP (C .str .id , proof) _ refl refl refl ∙ A .isFun .F-id

module _ {ℓob ℓhom ℓU ℓEl : Level}
    {U : Type ℓU} {TU : BareTarskiUniverse ℓEl U}
    {C : Category ℓob ℓhom} {Γ : PresheafU C TU}
    (coded : [ TU ]CodedCategory C)
    (hasSigmaTU : hasSigma TU)
    (hasEqTU : hasEq TU)
    where

    ∫-Coded : [ TU ]CodedCategory (∫U Γ)
    ∫-Coded .[_]CodedCategory.isSmallOb =
      solveCode (hasSigmaTU ◂ coded .isSmallOb ◂ ε)
    ∫-Coded .[_]CodedCategory.isSmallHom x y =
      solveCode (hasSigmaTU ◂ hasEqTU ◂ coded .isSmallHom ◂ ε)
