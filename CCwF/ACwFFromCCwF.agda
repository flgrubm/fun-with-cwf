module CCwF.ACwFFromCCwF where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport

open import Cubical.Data.Sigma

open import CategoryTheory.Category
open import CategoryTheory.Limits.Terminal

open import CategoryTheory.Presheaf
open import CategoryTheory.Functor
import CategoryTheory.Instances.Elements as Els
open Els.Contravariant

open import ACwF.Base
open import CCwF.Base

module _ {ℓOb ℓHom ℓTy ℓTm : Level} (C : Category ℓOb ℓHom) (X : Categorical.CwF C ℓTy ℓTm) where

  open CategoryStr (Category.str C) hiding (_⋆_)
  open isCategory (Category.isCat C)

  open Categorical.CwF X
  open Functor
  open FunctorStr
  open isFunctor
  open Iso

  -- Everything lives in this block; the record below is nothing but
  -- `field = lemma`.  That is not just tidiness: a proof may not refer to
  -- `CCwF→ACwF` while defining it, so `wk`/`ext` and the coherences that
  -- mention them have to be defined first.
  --
  -- `Algebraic.CwF` is deliberately opened only *after* the block: with both
  -- presentations in scope, `_▹_`, `p` and `q` are ambiguous overloaded
  -- projections.  Here they are unqualified and always `X`'s.
  private
    variable
      Θ Δ Γ : ob

    -- Presheaf notation: `TyP.⋆IdL` / `TyP.⋆Assoc` *are* the type substitution
    -- laws, and `TmP.⋆IdL` / `TmP.⋆Assoc` are functoriality of Tm over ∫ Ty.
    module ∫Ty = CategoryStr (Category.str (∫ Ty))
    module TyP = PresheafNotation Ty
    module TmP = PresheafNotation Tm

    -- | Context extension as an equivalence.

    ⟨p,q⟩equiv : (A : Ty[ Γ ])
               → Hom[ Δ , Γ ▹ A ] ≃ (Σ[ σ ∈ Hom[ Δ , Γ ] ] Tm[ Δ , A [ σ ]Ty ])
    ⟨p,q⟩equiv A = ⟨p,q⟩ A , ctxExtRepr A

    ⟨p,q⟩inv : (A : Ty[ Γ ])
             → (Σ[ σ ∈ Hom[ Δ , Γ ] ] Tm[ Δ , A [ σ ]Ty ]) → Hom[ Δ , Γ ▹ A ]
    ⟨p,q⟩inv A = invEq (⟨p,q⟩equiv A)

    -- contravariant functoriality of `Ty`, in the direction that undoes the
    -- coercion `⟨p,q⟩` carries
    Ty-∘ : (A : Ty[ Γ ]) (σ : Hom[ Δ , Γ ]) (ρ : Hom[ Θ , Δ ])
         → A [ σ ]Ty [ ρ ]Ty ≡ A [ σ ∘ ρ ]Ty
    Ty-∘ A σ ρ = sym (TyP.⋆Assoc ρ σ A)

    -- weakening
    wk : {A : Ty[ Γ ]} (σ : Hom[ Δ , Γ ]) → Hom[ Δ ▹ A [ σ ]Ty , Γ ▹ A ]
    wk {A = A} σ = ⟨p,q⟩inv A (σ ∘ p , subst (λ T → Tm[ _ , T ]) (Ty-∘ A σ p) q)

    -- section associated to a term
    ext : {A : Ty[ Γ ]} (a : Tm[ Γ , A ]) → Hom[ Γ , Γ ▹ A ]
    ext {A = A} a = ⟨p,q⟩inv A (id , a [ id ]Tm)

    -- | Equality of terms over some path between their types.

    -- The counterpart of `_≡Tm_` in `ACwF.Base`.  Ty[ Γ ] is a set, so which path
    -- is immaterial: each lemma below builds whichever is convenient, and
    -- `≡Tm→PathP` moves the result onto the one a use site needs.
    infix 4 _≡Tm_
    _≡Tm_ : {A B : Ty[ Γ ]} → Tm[ Γ , A ] → Tm[ Γ , B ] → Type (ℓ-max ℓTy ℓTm)
    _≡Tm_ {Γ = Γ} {A} {B} a b = Σ[ e ∈ A ≡ B ] PathP (λ i → Tm[ Γ , e i ]) a b

    ≡Tm→PathP : {A B : Ty[ Γ ]} {a : Tm[ Γ , A ]} {b : Tm[ Γ , B ]}
              → a ≡Tm b → (e : A ≡ B) → PathP (λ i → Tm[ Γ , e i ]) a b
    ≡Tm→PathP {a = a} {b} (e' , h) e =
      subst (λ ε → PathP (λ i → Tm[ _ , ε i ]) a b) (TyP.isSetPsh _ _ e' e) h

    symTm : {A B : Ty[ Γ ]} {a : Tm[ Γ , A ]} {b : Tm[ Γ , B ]} → a ≡Tm b → b ≡Tm a
    symTm (e , h) = sym e , symP h

    infixr 30 _∙Tm_
    _∙Tm_ : {A B B' : Ty[ Γ ]} {a : Tm[ Γ , A ]} {b : Tm[ Γ , B ]} {c : Tm[ Γ , B' ]}
          → a ≡Tm b → b ≡Tm c → a ≡Tm c
    _∙Tm_ {Γ = Γ} (e , h) (e' , h') = e ∙ e' , compPathP' {B = λ T → Tm[ Γ , T ]} h h'

    cong[]Tm : {A B : Ty[ Γ ]} {a : Tm[ Γ , A ]} {b : Tm[ Γ , B ]}
             → a ≡Tm b → (σ : Hom[ Δ , Γ ]) → a [ σ ]Tm ≡Tm b [ σ ]Tm
    cong[]Tm (e , h) σ = cong (_[ σ ]Ty) e , congP (λ _ x → x [ σ ]Tm) h

    -- Term substitution only depends on the C-part of a ∫ Ty-morphism (the
    -- other component is a path in a set), and is a congruence in the term.
    substTmPathP : {A A' : Ty[ Γ ]} {B B' : Ty[ Δ ]} (eA : A ≡ A') (eB : B ≡ B')
                   (m : ∫ Ty [ (Δ , B) , (Γ , A) ])
                   (m' : ∫ Ty [ (Δ , B') , (Γ , A') ])
                 → m .fst ≡ m' .fst
                 → {a : Tm[ Γ , A ]} {a' : Tm[ Γ , A' ]}
                 → PathP (λ i → Tm[ Γ , eA i ]) a a'
                 → PathP (λ i → Tm[ Δ , eB i ]) (m TmP.⋆ a) (m' TmP.⋆ a')
    substTmPathP eA eB m m' r =
      congP₂ (λ _ n b → n TmP.⋆ b)
             (ElementHomPathP Ty m m' (λ i → _ , eB i) (λ i → _ , eA i) r)

    -- `_[_]Tm` picks the ∫ Ty-morphism with a `refl` witness, whereas
    -- functoriality of `Tm` speaks about the identity of ∫ Ty, whose witness is
    -- the type law.  The two differ only in their source object, so
    -- `substTmPathP` relates them and functoriality finishes the job.  (The
    -- corresponding statement for composition is inlined into `[][]Tm`.)
    Tm-id : {A : Ty[ Γ ]} (a : Tm[ Γ , A ]) → a [ id ]Tm ≡Tm a
    Tm-id {A = A} a =
      TyP.⋆IdL A ,
      ( substTmPathP refl (TyP.⋆IdL A) (id , refl) ∫Ty.id refl (refl {x = a})
      ▷ TmP.⋆IdL a)

    -- | The generic variable substituted along an arbitrary τ : Δ ⟶ Γ ▹ A.

    qv[_] : {A : Ty[ Γ ]} (τ : Hom[ Δ , Γ ▹ A ]) → Tm[ Δ , A [ p ∘ τ ]Ty ]
    qv[_] {A = A} τ = (τ , Ty-∘ A p τ) TmP.⋆ q

    -- `⟨p,q⟩` sends τ to (p ∘ τ , qv[ τ ]).  This is *almost* definitional: its
    -- second component is `q [ τ ]Tm` transported along `Ty-∘`, and transporting
    -- along the witness is the same as carrying it in the morphism.
    funIsPQ : (A : Ty[ Γ ]) (τ : Hom[ Δ , Γ ▹ A ]) → ⟨p,q⟩ A τ ≡ (p ∘ τ , qv[ τ ])
    funIsPQ A τ =
      ΣPathP (refl , fromPathP (substTmPathP refl (Ty-∘ A p τ)
                                             (τ , refl) (τ , Ty-∘ A p τ) refl refl))

    -- ... so the morphism classified by (σ , a) is characterised by σ and a.
    invChar : {A : Ty[ Γ ]} (σ : Hom[ Δ , Γ ]) (a : Tm[ Δ , A [ σ ]Ty ])
            → (p ∘ ⟨p,q⟩inv A (σ , a) , qv[ ⟨p,q⟩inv A (σ , a) ]) ≡ (σ , a)
    invChar {A = A} σ a = sym (funIsPQ A _) ∙ secEq (⟨p,q⟩equiv A) (σ , a)

    -- ... and morphisms into Γ ▹ A are determined by p ∘ τ together with qv[ τ ].
    ctxExtη : {A : Ty[ Γ ]} {τ τ' : Hom[ Δ , Γ ▹ A ]} (e : p ∘ τ ≡ p ∘ τ')
            → qv[ τ ] ≡Tm qv[ τ' ]
            → τ ≡ τ'
    ctxExtη {A = A} {τ} {τ'} e h =
      isoFunInjective (equivToIso (⟨p,q⟩equiv A)) τ τ'
        (funIsPQ A τ ∙∙ ΣPathP (e , ≡Tm→PathP h (cong (A [_]Ty) e)) ∙∙ sym (funIsPQ A τ'))

    -- the generic variable of a classified morphism
    qvInv : {A : Ty[ Γ ]} (σ : Hom[ Δ , Γ ]) (a : Tm[ Δ , A [ σ ]Ty ])
          → qv[ ⟨p,q⟩inv A (σ , a) ] ≡Tm a
    qvInv {A = A} σ a = (λ i → A [ invChar σ a i .fst ]Ty) , (λ i → invChar σ a i .snd)

    -- | The projection laws.

    p∘wk : {A : Ty[ Γ ]} (σ : Hom[ Δ , Γ ]) → p {A = A} ∘ wk σ ≡ σ ∘ p
    p∘wk σ = cong fst (invChar (σ ∘ p) _)

    p∘ext : {A : Ty[ Γ ]} (a : Tm[ Γ , A ]) → p ∘ ext a ≡ id
    p∘ext a = cong fst (invChar id _)

    -- | Computing the generic variable.

    -- `q [ τ ]Tm` and `qv[ τ ]` differ only in the witness carried by the morphism.
    qv[]≡ : {A : Ty[ Γ ]} (τ : Hom[ Δ , Γ ▹ A ]) → q [ τ ]Tm ≡Tm qv[ τ ]
    qv[]≡ {A = A} τ =
      Ty-∘ A p τ ,
      substTmPathP refl (Ty-∘ A p τ) (τ , refl) (τ , Ty-∘ A p τ) refl refl

    qvWk : {A : Ty[ Γ ]} (σ : Hom[ Δ , Γ ]) → qv[ wk σ ] ≡Tm q {A = A [ σ ]Ty}
    qvWk {A = A} σ =
      qvInv (σ ∘ p) _
      ∙Tm (sym (Ty-∘ A σ p) , symP (subst-filler (λ T → Tm[ _ , T ]) (Ty-∘ A σ p) q))

    qvExt : {A : Ty[ Γ ]} (a : Tm[ Γ , A ]) → qv[ ext a ] ≡Tm a
    qvExt a = qvInv id _ ∙Tm Tm-id a

    qvId : {A : Ty[ Γ ]} → qv[ id ] ≡Tm q {A = A}
    qvId {A = A} =
      TyP.⟨ ⋆IdL p ⟩⋆⟨⟩ ,
      ( substTmPathP refl (TyP.⟨ ⋆IdL p ⟩⋆⟨⟩) (id , Ty-∘ A p id) ∫Ty.id refl refl
      ▷ TmP.⋆IdL q)

    -- naturality of qv[_]
    qv[]∘ : {A : Ty[ Γ ]} (τ : Hom[ Δ , Γ ▹ A ]) (ρ : Hom[ Θ , Δ ])
          → qv[ τ ∘ ρ ] ≡Tm qv[ τ ] [ ρ ]Tm
    qv[]∘ {A = A} τ ρ =
      eT ,
      ( substTmPathP refl eT (τ ∘ ρ , Ty-∘ A p (τ ∘ ρ))
                     ((ρ , refl) ∫Ty.⋆ (τ , Ty-∘ A p τ)) refl refl
      ▷ TmP.⋆Assoc (ρ , refl) (τ , Ty-∘ A p τ) q)
      where
        eT : A [ p ∘ (τ ∘ ρ) ]Ty ≡ A [ p ∘ τ ]Ty [ ρ ]Ty
        eT = TyP.⟨ ⋆Assoc ρ τ p ⟩⋆⟨⟩ ∙ TyP.⋆Assoc ρ (p ∘ τ) A

    -- | The generic variable under weakening and under a section.

    q[wk] : {A : Ty[ Γ ]} (σ : Hom[ Δ , Γ ]) → q [ wk σ ]Tm ≡Tm q {A = A [ σ ]Ty}
    q[wk] σ = qv[]≡ (wk σ) ∙Tm qvWk σ

    q[ext] : {A : Ty[ Γ ]} (a : Tm[ Γ , A ]) → q [ ext a ]Tm ≡Tm a
    q[ext] a = qv[]≡ (ext a) ∙Tm qvExt a

    -- | `ctxExtη` over a path of contexts.

    -- The laws `∘⁺` and `id⁺` compare two morphisms whose *sources* differ by a
    -- path of types, so `ctxExtη` cannot be applied directly.  Path induction on
    -- that path puts both morphisms back in the same hom-set; what survives is
    -- the requirement that each of the two generic variables be *the* generic
    -- variable of its own context, which is exactly what `qvWk` / `qvId` /
    -- `qv[]∘` produce.
    ctxExtηP : {A : Ty[ Γ ]} {B B' : Ty[ Δ ]} (eB : B ≡ B')
               {τ : Hom[ Δ ▹ B , Γ ▹ A ]} {τ' : Hom[ Δ ▹ B' , Γ ▹ A ]}
               (e : PathP (λ i → Hom[ Δ ▹ eB i , Γ ]) (p ∘ τ) (p ∘ τ'))
             → qv[ τ ] ≡Tm q
             → qv[ τ' ] ≡Tm q
             → PathP (λ i → Hom[ Δ ▹ eB i , Γ ▹ A ]) τ τ'
    ctxExtηP {Γ = Γ} {Δ = Δ} {A = A} {B = B} eB {τ = τ} e h =
      J (λ B'' eB'' → {τ'' : Hom[ Δ ▹ B'' , Γ ▹ A ]}
                      (e'' : PathP (λ i → Hom[ Δ ▹ eB'' i , Γ ]) (p ∘ τ) (p ∘ τ''))
                    → qv[ τ'' ] ≡Tm q
                    → PathP (λ i → Hom[ Δ ▹ eB'' i , Γ ▹ A ]) τ τ'')
        (λ e'' h'' → ctxExtη e'' (h ∙Tm symTm h''))
        eB e

    -- | The four coherences relating weakening and sections.

    -- Two morphisms into Γ ▹ A agree as soon as their projections and their
    -- generic variables do (`ctxExtη`); in every case the projections compose
    -- away by `p∘wk`/`p∘ext`, and the generic variables are computed by pushing
    -- `qv[_]` through the composite (`qv[]∘`) and then through each factor
    -- (`qvWk`, `qvExt`, `q[ext]`, `qvId`).
    wkP∘extQ : {A : Ty[ Γ ]} → wk p ∘ ext q ≡ id {x = Γ ▹ A}
    wkP∘extQ =
      ctxExtη ( ⋆Assoc (ext q) (wk p) p
              ∙ ⟨⟩⋆⟨ p∘wk p ⟩
              ∙ sym (⋆Assoc (ext q) p p)
              ∙ ⟨ p∘ext q ⟩⋆⟨⟩)
              ( qv[]∘ (wk p) (ext q)
              ∙Tm cong[]Tm (qvWk p) (ext q)
              ∙Tm q[ext] q
              ∙Tm symTm qvId)

    ext∘ : {A : Ty[ Γ ]} (a : Tm[ Γ , A ]) (σ : Hom[ Δ , Γ ])
         → ext a ∘ σ ≡ wk σ ∘ ext (a [ σ ]Tm)
    ext∘ a σ =
      ctxExtη (prExt ∙ sym prWk)
              ( qv[]∘ (ext a) σ
              ∙Tm cong[]Tm (qvExt a) σ
              ∙Tm symTm ( qv[]∘ (wk σ) (ext (a [ σ ]Tm))
                        ∙Tm cong[]Tm (qvWk σ) (ext (a [ σ ]Tm))
                        ∙Tm q[ext] (a [ σ ]Tm)))
      where
        prExt : p ∘ (ext a ∘ σ) ≡ σ
        prExt = ⋆Assoc σ (ext a) p ∙ ⟨⟩⋆⟨ p∘ext a ⟩ ∙ ⋆IdR σ

        prWk : p ∘ (wk σ ∘ ext (a [ σ ]Tm)) ≡ σ
        prWk = ⋆Assoc (ext (a [ σ ]Tm)) (wk σ) p
             ∙ ⟨⟩⋆⟨ p∘wk σ ⟩
             ∙ sym (⋆Assoc (ext (a [ σ ]Tm)) p σ)
             ∙ ⟨ p∘ext (a [ σ ]Tm) ⟩⋆⟨⟩
             ∙ ⋆IdL σ

    -- Same idea one level up: the projections compose away, and each generic
    -- variable is computed in its own (fixed) context.
    ∘wk : {A : Ty[ Γ ]} (σ' : Hom[ Θ , Δ ]) (σ : Hom[ Δ , Γ ])
        → PathP (λ i → Hom[ Θ ▹ TyP.⋆Assoc σ' σ A i , Γ ▹ A ])
                (wk (σ ∘ σ')) (wk σ ∘ wk σ')
    ∘wk {Γ = Γ} {Θ = Θ} {A = A} σ' σ =
      ctxExtηP (TyP.⋆Assoc σ' σ A) prPath
               (qvWk (σ ∘ σ'))
               ( qv[]∘ (wk σ) (wk σ')
             ∙Tm cong[]Tm (qvWk σ) (wk σ')
             ∙Tm q[wk] σ')
      where
        prPath : PathP (λ i → Hom[ Θ ▹ TyP.⋆Assoc σ' σ A i , Γ ])
                       (p ∘ wk (σ ∘ σ')) (p ∘ (wk σ ∘ wk σ'))
        prPath = (p∘wk (σ ∘ σ') ∙ sym (⋆Assoc p σ' σ))
               ◁ cong (λ B → σ ∘ (σ' ∘ p {A = B})) (TyP.⋆Assoc σ' σ A)
               ▷ sym ( ⋆Assoc (wk σ') (wk σ) p
                     ∙ ⟨⟩⋆⟨ p∘wk σ ⟩
                     ∙ sym (⋆Assoc (wk σ') p σ)
                     ∙ ⟨ p∘wk σ' ⟩⋆⟨⟩)

    idWk : {A : Ty[ Γ ]} → PathP (λ i → Hom[ Γ ▹ TyP.⋆IdL A i , Γ ▹ A ]) (wk id) id
    idWk {Γ = Γ} {A = A} =
      ctxExtηP (TyP.⋆IdL A) prPath (qvWk id) qvId
      where
        prPath : PathP (λ i → Hom[ Γ ▹ TyP.⋆IdL A i , Γ ]) (p ∘ wk id) (p ∘ id)
        prPath = (p∘wk id ∙ ⋆IdR p)
               ◁ cong (λ B → p {A = B}) (TyP.⋆IdL A)
               ▷ sym (⋆IdL p)

    -- | Pairing: the inverse of `⟨p,q⟩`.

    pairing : {A : Ty[ Γ ]} (σ : Hom[ Δ , Γ ]) (a : Tm[ Δ , A [ σ ]Ty ]) → Hom[ Δ , Γ ▹ A ]
    pairing {A = A} σ a = ⟨p,q⟩inv A (σ , a)

    p∘pairing : {A : Ty[ Γ ]} (σ : Hom[ Δ , Γ ]) (a : Tm[ Δ , A [ σ ]Ty ])
              → p ∘ pairing σ a ≡ σ
    p∘pairing σ a = cong fst (invChar σ a)

    q[pairing] : {A : Ty[ Γ ]} (σ : Hom[ Δ , Γ ]) (a : Tm[ Δ , A [ σ ]Ty ])
               → q [ pairing σ a ]Tm ≡Tm a
    q[pairing] σ a = qv[]≡ (pairing σ a) ∙Tm qvInv σ a

    pairing∘ : {A : Ty[ Γ ]} (σ' : Hom[ Θ , Δ ]) (σ : Hom[ Δ , Γ ])
               (a : Tm[ Δ , A [ σ ]Ty ]) {a' : Tm[ Θ , A [ σ ∘ σ' ]Ty ]}
             → a' ≡Tm a [ σ' ]Tm
             → pairing σ a ∘ σ' ≡ pairing (σ ∘ σ') a'
    pairing∘ σ' σ a {a'} pa' =
      ctxExtη ( ⋆Assoc σ' (pairing σ a) p
              ∙ ⟨⟩⋆⟨ p∘pairing σ a ⟩
              ∙ sym (p∘pairing (σ ∘ σ') a'))
              ( qv[]∘ (pairing σ a) σ'
              ∙Tm cong[]Tm (qvInv σ a) σ'
              ∙Tm symTm pa'
              ∙Tm symTm (qvInv (σ ∘ σ') a'))

    pairingPQ : {A : Ty[ Γ ]} → pairing (p {A = A}) q ≡ id
    pairingPQ =
      ctxExtη (p∘pairing p q ∙ sym (⋆IdL p)) (qvInv p q ∙Tm symTm qvId)

  open Algebraic.CwF hiding (_[_]Ty ; _[_]Tm)

  -- the interesting computational part
  CCwF→ACwF : Algebraic.CwF C ℓTy ℓTm
  CCwF→ACwF .⟨⟩ = emptyContext
  CCwF→ACwF .Ty Γ = X .Ty .fun .F-ob Γ .fst
  CCwF→ACwF .Algebraic.CwF._[_]Ty A σ = X .Ty .fun .F-hom σ A
  CCwF→ACwF .Tm Γ A = X .Tm .fun .F-ob (Γ , A) .fst
  CCwF→ACwF .Algebraic.CwF._[_]Tm x σ = X .Tm .fun .F-hom (σ , refl) x
  CCwF→ACwF ._▹_ = X ._▹_
  CCwF→ACwF .p = X .p
  CCwF→ACwF .q = X .q
  CCwF→ACwF .⟨_⟩ = ext
  CCwF→ACwF ._⁺ = wk

  -- now let's prove the laws and coherences
  CCwF→ACwF .isSetTy Γ = X .Ty .fun .F-ob Γ .snd
  CCwF→ACwF .isSetTm Γ A = X .Tm .fun .F-ob (Γ , A) .snd
  CCwF→ACwF .[id]Ty A = funExt⁻ (X .Ty .isFun .F-id) A
  CCwF→ACwF .[][]Ty A σ' σ = funExt⁻ (X .Ty .isFun .F-seq σ σ') A
  CCwF→ACwF .[id]Tm = Tm-id
  CCwF→ACwF .[][]Tm {A = A} a σ' σ =
    _ ,
    substTmPathP refl (TyP.⋆Assoc σ' σ A) (σ ∘ σ' , refl)
                 ((σ' , refl) ∫Ty.⋆ (σ , refl)) refl (refl {x = a})
    ▷ TmP.⋆Assoc (σ' , refl) (σ , refl) a

  CCwF→ACwF .p∘⁺ = p∘wk
  CCwF→ACwF .p∘⟨⟩≡id = p∘ext
  CCwF→ACwF .q[⁺]Tm = q[wk]
  CCwF→ACwF .q[⟨⟩]Tm = q[ext]

  CCwF→ACwF .p⁺∘⟨q⟩≡id = wkP∘extQ
  CCwF→ACwF .⟨⟩∘ = ext∘
  CCwF→ACwF .∘⁺ = ∘wk
  CCwF→ACwF .id⁺ = idWk

  CCwF→ACwF .⟪_,_⟫ = pairing
  CCwF→ACwF .p⟪⟫ = p∘pairing
  CCwF→ACwF .q⟪⟫ = q[pairing]
  CCwF→ACwF .⟪⟫∘ = pairing∘
  CCwF→ACwF .⟪p,q⟫ A = pairingPQ
