module ACwF.Instances.TarskiPresheaf.Pi.Definitions where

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
open import CategoryTheory.Instances.Slice.Functor using (∑_)
open import TarskiUniverse.Base
open import TarskiUniverse.Properties
open import Utils.TarskiPresheaf
open import ACwF.Base
open import ACwF.Pi
open import TarskiUniverse.Solver
open import Utils.InternalCategory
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

  open [_]CodedCategory
  module PiDefs (hasPiTU : hasPi TU) (hasEqTU : hasEq TU) (coded : [ TU ]CodedCategory C) where
    -- The Γ-free fibre of the index category over I : C .ob: the slice C / I.
    -- Restriction is the *opposite* direction, so PresheafU (Fib I) TU is exactly
    -- the restriction functor and ∫U applies to it directly.
    Fib : C .str .ob → Category (ℓ-max ℓob ℓhom) ℓhom
    Fib I = SliceCat C I

    -- solveCode cannot see inside the records SliceOb/SliceHom, so their codes
    -- are the Σ-codes moved across the evident isos, and passed to it as hints.
    private
      SliceOb-Σ-Iso : {I : C .str .ob} → Iso (Σ[ J ∈ C .str .ob ] C [ J , I ]) (SliceOb C I)
      SliceOb-Σ-Iso .Iso.fun (J , f) = sliceob f
      SliceOb-Σ-Iso .Iso.inv s = S-ob s , S-arr s
      SliceOb-Σ-Iso .Iso.sec _ = refl
      SliceOb-Σ-Iso .Iso.ret _ = refl

      sliceObCode : (I : C .str .ob) → TU hasCodeFor (SliceOb C I)
      sliceObCode I = code .fst , code .snd ∙ₑ isoToEquiv SliceOb-Σ-Iso
        where code : TU hasCodeFor (Σ[ J ∈ C .str .ob ] C [ J , I ])
              code = solveCode (coded .isSmallOb ◂ coded .isSmallHom ◂ hasSigmaTU ◂ ε)

      sliceHomCode : (I : C .str .ob) (a b : SliceOb C I) → TU hasCodeFor (SliceHom C I a b)
      sliceHomCode I a b = code .fst , code .snd ∙ₑ isoToEquiv (invIso (SliceHom-Σ-Iso C I))
        where code : TU hasCodeFor (Σ[ h ∈ C [ S-ob a , S-ob b ] ] h ⋆⟨ C ⟩ S-arr b ≡ S-arr a)
              code = solveCode (coded .isSmallHom ◂ hasSigmaTU ◂ hasEqTU ◂ ε)

    private
      -- named so that unification can recover Γ: in the raw Σ, Γ occurs only under
      -- ∫U Γ [ _ , _ ], which reduces away and is not invertible
      IdxHom : (Γ : Ctx) (Iρ I'ρ' : ∫U Γ .str .ob)
             → Fib (Iρ .fst) .str .ob → Fib (I'ρ' .fst) .str .ob → Type (ℓ-max ℓhom ℓEl)
      IdxHom Γ (I , ρ) (I' , ρ') s s' =
        Σ[ f ∈ ∫U Γ [ (I' , ρ') , (I , ρ) ] ] (Fib I' [ s' , (∑ f .fst) .fun .F-ob s ])

      IdxHom≡ : (Γ : Ctx) {Iρ I'ρ' : ∫U Γ .str .ob}
                {s : Fib (Iρ .fst) .str .ob} {s' : Fib (I'ρ' .fst) .str .ob}
                {m m' : IdxHom Γ Iρ I'ρ' s s'}
              → m .fst .fst ≡ m' .fst .fst → m .snd .S-hom ≡ m' .snd .S-hom → m ≡ m'
      IdxHom≡ Γ {Iρ} {m = m} {m'} p q = ΣPathP
        ( ∫U-Hom-PathP Γ _ _ refl refl p
        , congP (λ _ → Iso.inv (SliceHom-Σ-Iso C _))
            (ΣPathP (q , isProp→PathP (λ _ → C .isCat .isSetHom _ _) _ _)) )

    -- The total index category, oriented like Fib: restriction runs from (Iρ , s) to
    -- (I'ρ' , s'), i.e. backwards in Idx, so that PresheafU (Idx Γ) TU is the
    -- restriction functor.  Idx Γ ^op is equivalent to, but deliberately not,
    -- the library's TwistedArrowCategory (∫U Γ): there an object is an ∫U Γ-arrow,
    -- carrying an El-equality, whereas here the fibre over Iρ mentions only C.
    Idx : Ctx → Category (ℓ-max (ℓ-max ℓob ℓhom) ℓEl) (ℓ-max ℓhom ℓEl)
    Idx Γ .str .ob = Σ[ Iρ ∈ ∫U Γ .str .ob ] Fib (Iρ .fst) .str .ob
    Idx Γ .str .Hom[_,_] (I'ρ' , s') (Iρ , s) = IdxHom Γ Iρ I'ρ' s s'
    Idx Γ .str .id = ∫U Γ .str .id , slicehom (C .str .id) (C .isCat .⋆IdL _ ∙ C .isCat .⋆IdR _)
    Idx Γ .str ._⋆_ m m' =
        (m .fst ⋆⟨ ∫U Γ ⟩ m' .fst)
      , slicehom (m .snd .S-hom ⋆⟨ C ⟩ m' .snd .S-hom)
        ( C .isCat .⋆Assoc _ _ _
        ∙ cong (λ z → m .snd .S-hom ⋆⟨ C ⟩ (m' .snd .S-hom ⋆⟨ C ⟩ z)) (sym (C .isCat .⋆Assoc _ _ _))
        ∙ cong (λ z → m .snd .S-hom ⋆⟨ C ⟩ z) (sym (C .isCat .⋆Assoc _ _ _))
        ∙ cong (λ z → m .snd .S-hom ⋆⟨ C ⟩ (z ⋆⟨ C ⟩ m .fst .fst)) (m' .snd .S-comm)
        ∙ m .snd .S-comm )
    Idx Γ .isCat .⋆IdL _ = IdxHom≡ Γ (C .isCat .⋆IdR _) (C .isCat .⋆IdL _)
    Idx Γ .isCat .⋆IdR _ = IdxHom≡ Γ (C .isCat .⋆IdL _) (C .isCat .⋆IdR _)
    Idx Γ .isCat .⋆Assoc _ _ _ = IdxHom≡ Γ (sym (C .isCat .⋆Assoc _ _ _)) (C .isCat .⋆Assoc _ _ _)
    Idx Γ .isCat .isSetHom =
      isSetΣ (∫U Γ .isCat .isSetHom) λ _ → SliceCat C _ .isCat .isSetHom

    κ : ∀ Γ → Functor (Idx Γ ^op) (∫U Γ)
    κ Γ .fun .F-ob ((I , ρ) , s) = S-ob s , Γ .fun .F-hom (S-arr s) ρ
    κ Γ .fun .F-hom (F , slicehom h e) .fst = h
    κ Γ .fun .F-hom {(I , ρ) , s} {(I' , ρ') , s'} (F , slicehom h e) .snd =
        sym (funExt⁻ (Γ .isFun .F-seq (S-arr s) h) ρ)
      ∙ cong (Γ .fun .F-hom (h ⋆⟨ C ⟩ S-arr s)) (sym (F .snd))
      ∙ sym (funExt⁻ (Γ .isFun .F-seq (F .fst) (h ⋆⟨ C ⟩ S-arr s)) ρ')
      ∙ cong (λ z → Γ .fun .F-hom z ρ') (C .isCat .⋆Assoc h (S-arr s) (F .fst) ∙ e)
    κ Γ .isFun .F-id = ∫U-Hom-PathP Γ _ _ refl refl refl
    κ Γ .isFun .F-seq _ _ = ∫U-Hom-PathP Γ _ _ refl refl refl

    -- κ's naturality in a context map σ : Δ ⟶ Γ, read off at a fibre object s
    -- lying over Iρ.  Unlike the fibre reindexing ∑ (φ .fst) that restrict uses
    -- (Restrict.agda), which stays inside one fixed context, σ never moves the
    -- C-index — ∫U-hom σ .F-ob (I , ρ) is (I , σ ρ) — so this single square is
    -- the whole difference between the two sides.  PPathσ (Nat.agda) is built
    -- out of it.
    κσ : {Γ Δ : Ctx} (σ : Δ ⟶ Γ) (Iρ : ∫U Δ .str .ob) (s : Fib (Iρ .fst) .str .ob)
       → Γ .fun .F-hom (S-arr s) (σ .N-ob (Iρ .fst) (Iρ .snd))
           ≡ σ .N-ob (S-ob s) (Δ .fun .F-hom (S-arr s) (Iρ .snd))
    κσ σ Iρ s = sym (funExt⁻ (σ .isNat .N-hom (S-arr s)) (Iρ .snd))

    ι : ∀ {Γ} (Iρ : ∫U Γ .str .ob) → Functor (Fib (Iρ .fst) ^op) (Idx Γ ^op)
    ι {Γ} Iρ .fun .F-ob s = Iρ , s
    ι {Γ} Iρ .fun .F-hom (slicehom f p) = ∫U Γ .str .id , slicehom f (cong (λ z → f ⋆⟨ C ⟩ z) (C .isCat .⋆IdR _) ∙ p)
    ι {Γ} Iρ .isFun .F-id = IdxHom≡ Γ refl refl
    ι {Γ} Iρ .isFun .F-seq f g = IdxHom≡ Γ (sym (C .isCat .⋆IdL _)) refl

    -- The witness that (Γ ▹ A) ⟪ n .fst ⟫ transports a pairSigma along n.  Used both
    -- by κ▹ and by the path WPath below, which is κ▹ reindexed along PPath.
    --
    -- Opaque, like ∫U-hom-witness (Utils/TarskiPresheaf.agda): it is an equation
    -- in a set, and unfolding it to compare two morphisms of ∫U (Γ ▹ A) is slow.
    opaque
      ▹witness : ∀ Γ (A : Functor (∫U Γ) (UCat TU)) {Iρ I'ρ' : ∫U Γ .str .ob}
                 (n : ∫U Γ [ Iρ , I'ρ' ]) (v : El (A .fun .F-ob Iρ)) (w : El (A .fun .F-ob I'ρ'))
               → A .fun .F-hom n v ≡ w
               → (Γ ▹ A) .fun .F-hom (n .fst) (pairSigma (Iρ .snd) v) ≡ pairSigma (I'ρ' .snd) w
      ▹witness Γ A {Iρ} {I'ρ'@(I' , ρ')} n v w p =
        cong₂ pairSigma
          (cong (Γ .fun .F-hom (n .fst)) (fstPairSigma _ _) ∙ n .snd)
          (compPathP' {B = λ z → El (A .fun .F-ob (I' , z))}
            (congP (λ i z → A .fun .F-hom (n .fst , refl) z) (sndPairSigma _ _))
            ((λ i → F-hom-PathP A (n .fst , refl) n refl (ΣPathP (refl , n .snd)) refl i v) ▷ p))

    κ▹ : ∀ Γ A → Functor (∫U (A ∘F κ Γ)) (∫U (Γ ▹ A))
    κ▹ Γ A .fun .F-ob (((I , ρ) , sliceob {J} f) , a) = J , pairSigma (Γ .fun .F-hom f ρ) a
    κ▹ Γ A .fun .F-hom (m , p) .fst = m .snd .S-hom
    κ▹ Γ A .fun .F-hom (m , p) .snd = ▹witness Γ A (κ Γ .fun .F-hom m) _ _ p
    κ▹ Γ A .isFun .F-id = ∫U-Hom-PathP (Γ ▹ A) _ _ refl refl refl
    κ▹ Γ A .isFun .F-seq _ _ = ∫U-Hom-PathP (Γ ▹ A) _ _ refl refl refl
    ∫ι  : ∀ {Γ} (Iρ : ∫U Γ .str .ob) (R : PresheafU (Idx Γ) TU)
      → Functor (∫U (R ∘F ι Iρ)) (∫U R)
    ∫ι Iρ R = ∫U-base (ι Iρ) R

    -- The type of indexed Πs and its code, stated on the *data* that they depend
    -- on: the actions of P and Q on objects and morphisms, not the functors.
    -- The code is opaque.  Nothing below uses what it is, only that it is a
    -- function of this data, and unfolding it was the cost of the whole Π
    -- construction: it is a large term, and Π[]Ty compares it with itself at two
    -- contexts.  It takes the actions rather than the functors because functors
    -- have no η: `(B ∘F F) ∘F G` and `B ∘F (F ∘F G)` are different functors with
    -- the same actions, and Π[]Ty (Nat.agda) needs their codes to agree on the
    -- nose.
    module _ (I : C .str .ob) (Pob : Fib I .str .ob → U)
             (Phom : {s t : Fib I .str .ob} → Fib I [ t , s ] → El (Pob s) → El (Pob t))
             (Qob : (s : Fib I .str .ob) → El (Pob s) → U)
             (Qhom : {s t : Fib I .str .ob} (m : Fib I [ t , s ]) (a : El (Pob s))
                   → El (Qob s a) → El (Qob t (Phom m a))) where
      rawΠ : Type _
      rawΠ = Σ[ w ∈ ((s : Fib I .str .ob) (a : El (Pob s)) → El (Qob s a)) ]
               ((s t : Fib I .str .ob) (m : Fib I [ t , s ]) (a : El (Pob s))
                 → Qhom m a (w s a) ≡ w t (Phom m a))

      opaque
        rawΠcode : TU hasCodeFor rawΠ
        rawΠcode = solveCode (sliceObCode I ◂ sliceHomCode I ◂ hasSigmaTU ◂ hasPiTU ◂ hasEqTU ◂ ε)

    module _ (I : C .str .ob) (P : PresheafU (Fib I) TU) (Q : Functor (∫U P) (UCat TU)) where
      indexed-Πdata : Type _
      indexed-Πdata = (s : Fib I .str .ob) (a : El (P .fun .F-ob s)) → El (Q .fun .F-ob (s , a))
      indexed-Πnat : indexed-Πdata → Type _
      indexed-Πnat w = (s t : Fib I .str .ob) (m : Fib I [ t , s ]) (a : El (P .fun .F-ob s))
        → Q .fun .F-hom (m , refl) (w s a) ≡  w t (P .fun .F-hom m a)

      indexed-Π : Type _
      indexed-Π = Σ indexed-Πdata indexed-Πnat

      -- Naturality is an equation in El, so it is a proposition: a path of indexed
      -- Πs is exactly a path of its data.  Every law about ΠTy factors through this.
      isProp-indexed-Πnat : (w : indexed-Πdata) → isProp (indexed-Πnat w)
      isProp-indexed-Πnat w =
        isPropΠ4 λ s t m a → isSetEl (Q .fun .F-ob (t , P .fun .F-hom m a)) _ _

      indexed-Π≡ : {u v : indexed-Π} → u .fst ≡ v .fst → u ≡ v
      indexed-Π≡ = Σ≡Prop isProp-indexed-Πnat

      indexed-Πcode : TU hasCodeFor indexed-Π
      indexed-Πcode = rawΠcode I (P .fun .F-ob) (P .fun .F-hom)
                        (λ s a → Q .fun .F-ob (s , a)) (λ m a → Q .fun .F-hom (m , refl))

    -- Dependent version of indexed-Π≡, for comparing indexed-Πs over genuinely
    -- different (P , Q) — needed by Π[]Ty (Pi.agda), which relates indexed-Πs
    -- reindexed by a context map to indexed-Πs at the substituted context.
    -- Naturality stays a proposition all along a path of (P , Q), so a PathP of
    -- indexed-Πs is still exactly a PathP of their data.
    indexed-Π≡P : {Iob : C .str .ob}
                  {P0 P1 : PresheafU (Fib Iob) TU} (Ppath : P0 ≡ P1)
                  {Q0 : Functor (∫U P0) (UCat TU)} {Q1 : Functor (∫U P1) (UCat TU)}
                  (Qpath : PathP (λ i → Functor (∫U (Ppath i)) (UCat TU)) Q0 Q1)
                  {u : indexed-Π Iob P0 Q0} {v : indexed-Π Iob P1 Q1}
                → PathP (λ i → indexed-Πdata Iob (Ppath i) (Qpath i)) (u .fst) (v .fst)
                → PathP (λ i → indexed-Π Iob (Ppath i) (Qpath i)) u v
    indexed-Π≡P {Iob = Iob} Ppath Qpath dataP = ΣPathP
      (dataP , isProp→PathP (λ i → isProp-indexed-Πnat Iob (Ppath i) (Qpath i) (dataP i)) _ _)

    module PiFam {Γ : Ctx} (A : Functor (∫U Γ) (UCat TU)) (B : Functor (∫U (Γ ▹ A)) (UCat TU)) where
      Πtype : ∫U Γ .str .ob → Type _
      Πtype Iρ = indexed-Π (Iρ .fst) ((A ∘F κ Γ) ∘F ι Iρ) (B ∘F κ▹ Γ A ∘F ∫ι Iρ (A ∘F κ Γ))
      Πcode : (Iρ : ∫U Γ .str .ob) → TU hasCodeFor (Πtype Iρ)
      Πcode Iρ = indexed-Πcode (Iρ .fst) ((A ∘F κ Γ) ∘F ι Iρ) (B ∘F κ▹ Γ A ∘F ∫ι Iρ (A ∘F κ Γ))
