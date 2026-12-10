module ACwF.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism

open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.Terminal

module Algebraic {ℓOb ℓHom : Level} (C : Category ℓOb ℓHom) where

  open Category C hiding (_⋆_)

  Ctx = Category.ob C

  -- potentially rename
  _⟶_ : (Δ Γ : Ctx) → Type ℓHom
  Δ ⟶ Γ = C [ Δ , Γ ]

  infix 20 _⟶_

  private variable
    Θ Δ Γ : Ctx

  record CwF (ℓTy ℓTm : Level) :
             Type (ℓ-suc (ℓ-max ℓOb (ℓ-max ℓHom (ℓ-max ℓTy  ℓTm)))) where

    no-eta-equality

    field
      -- Empty context
      ⟨⟩ : Terminal C

      -- | Types

      Ty : (Γ : Ctx) → Type ℓTy

      isSetTy : (Γ : Ctx) → isSet (Ty Γ)

      _[_]Ty : (A : Ty Γ) (σ : Δ ⟶ Γ)
             → ----------------------
               Ty Δ

      [id]Ty : (A : Ty Γ)
             → ----------------
               A [ id ]Ty ≡ A

      [][]Ty : (A : Ty Γ) (σ' : Θ ⟶ Δ) (σ : Δ ⟶ Γ)
             → -------------------------------------------
               A [ σ ∘ σ' ]Ty ≡ (A [ σ ]Ty ) [ σ' ]Ty

      -- | Terms

      Tm : (Γ : Ctx) (A : Ty Γ) → Type ℓTm

      isSetTm : (Γ : Ctx) (A : Ty Γ) → isSet (Tm Γ A)

      _[_]Tm : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
             → -----------------------------------
               Tm Δ (A [ σ ]Ty)

    -- Equality of terms whose types are only equal up to a path. As
    -- types form a set, the path is irrelevant and the relation is a
    -- proposition. Laws stated with it never have to name a coercion
    -- path: whoever proves one picks the path and whoever uses one
    -- gets it over any path they like through ≡Tm→PathP.
    infix 4 _≡Tm_

    _≡Tm_ : {A B : Ty Γ} → Tm Γ A → Tm Γ B → Type (ℓ-max ℓTy ℓTm)
    _≡Tm_ {Γ = Γ} {A} {B} a b = Σ[ e ∈ A ≡ B ] PathP (λ i → Tm Γ (e i)) a b

    field
      [id]Tm : {A : Ty Γ} (a : Tm Γ A)
             → -----------------------
               a [ id ]Tm ≡Tm a

      [][]Tm : {A : Ty Γ} (a : Tm Γ A) (σ' : Θ ⟶ Δ) (σ : Δ ⟶ Γ)
             → ------------------------------------------------
               a [ σ ∘ σ' ]Tm ≡Tm a [ σ ]Tm [ σ' ]Tm

      -- | Context extension

      _▹_ : (Γ : Ctx) (A : Ty Γ) → Ctx

      p : {A : Ty Γ} → Γ ▹ A ⟶ Γ

      q : {A : Ty Γ} → Tm (Γ ▹ A) (A [ p ]Ty)

    infix  40 _[_]Ty
    infix  40 _[_]Tm
    infixl 30 _▹_

    -- | Single substitutions calculus
    field
      _⁺ : {A : Ty Γ} (σ : Δ ⟶ Γ)
         → ----------------------
           Δ ▹ A [ σ ]Ty ⟶ Γ ▹ A

      ⟨_⟩ : {A : Ty Γ} (a : Tm Γ A)
          → -----------------------
            Γ ⟶ (Γ ▹ A)

      ⟨⟩∘ : {A : Ty Γ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
          → -----------------------------------
            ⟨ a ⟩ ∘ σ ≡ σ ⁺ ∘ ⟨ a [ σ ]Tm ⟩

      p⁺∘⟨q⟩≡id : {A : Ty Γ}
                → ------------------------
                  p ⁺ ∘ ⟨ q ⟩ ≡ id {Γ ▹ A}

      ∘⁺ : {A : Ty Γ} (σ' : Θ ⟶ Δ) (σ : Δ ⟶ Γ)
         → -------------------------------------------------------------------
           PathP (λ i → Θ ▹ [][]Ty A σ' σ i ⟶ Γ ▹ A) ((σ ∘ σ') ⁺) (σ ⁺ ∘ σ' ⁺)

      id⁺ : {A : Ty Γ}
          → ----------------------------------------------
            PathP (λ i → Γ ▹ [id]Ty A i ⟶ Γ ▹ A) (id ⁺) id

      p∘⁺ : {A : Ty Γ} (σ : Δ ⟶ Γ)
          → -----------------------
            p {A = A} ∘ σ ⁺ ≡ σ ∘ p

      q[⁺]Tm : {A : Ty Γ} (σ : Δ ⟶ Γ)
             → ----------------------------------
               q [ σ ⁺ ]Tm ≡Tm q {A = A [ σ ]Ty}

      p∘⟨⟩≡id : {A : Ty Γ} (a : Tm Γ A)
              → -----------------------
                p ∘ ⟨ a ⟩ ≡ id

      q[⟨⟩]Tm : {A : Ty Γ} (a : Tm Γ A)
              → -----------------------
                q [ ⟨ a ⟩ ]Tm ≡Tm a


    -- Pairing; this is redundant data, but included for convenience (e.g. to define Id types)
    field
      ⟪_,_⟫ : {A : Ty Γ} (σ : Δ ⟶ Γ) (a : Tm Δ (A [ σ ]Ty))
            → ---------------------------------------------
              Δ ⟶ Γ ▹ A

      p⟪⟫ : {A : Ty Γ} (σ : Δ ⟶ Γ) (a : Tm Δ (A [ σ ]Ty))
          → ---------------------------------------------
            p ∘ ⟪ σ , a ⟫ ≡ σ

      q⟪⟫ : {A : Ty Γ} (σ : Δ ⟶ Γ) (a : Tm Δ (A [ σ ]Ty))
          → ---------------------------------------------
            q [ ⟪ σ , a ⟫ ]Tm ≡Tm a

      ⟪⟫∘ : {A : Ty Γ} (σ' : Θ ⟶ Δ) (σ : Δ ⟶ Γ) (a : Tm Δ (A [ σ ]Ty))
            -- Used to present a[σ'] so that we don't need subst/transport
            {a' : Tm Θ (A [ σ ∘ σ' ]Ty)}
          → a' ≡Tm a [ σ' ]Tm
          → -------------------------------
            ⟪ σ , a ⟫ ∘ σ' ≡ ⟪ σ ∘ σ' , a' ⟫

      ⟪p,q⟫ : (A : Ty Γ)
            → ------------------------
              ⟪ p {A = A} , q ⟫ ≡ id


    -- | Reasoning with `_≡Tm_`

    -- `Ty Γ` is a set, so a dependent path of terms may be reindexed along *any*
    -- other type-path with the same endpoints.
    reindex : {A B : Ty Γ} {e e' : A ≡ B} {x : Tm Γ A} {y : Tm Γ B}
            → PathP (λ i → Tm Γ (e i)) x y → PathP (λ i → Tm Γ (e' i)) x y
    reindex {Γ = Γ} {e = e} {e' = e'} {x = x} {y = y} =
      subst (λ ε → PathP (λ i → Tm Γ (ε i)) x y) (isSetTy Γ _ _ e e')

    isProp≡Tm : {A B : Ty Γ} (a : Tm Γ A) (b : Tm Γ B) → isProp (a ≡Tm b)
    isProp≡Tm {Γ = Γ} a b =
      isPropΣ (isSetTy Γ _ _) λ _ → isOfHLevelPathP' 1 (isSetTm Γ _) _ _

    -- an equality of terms lies over any path between their types...
    ≡Tm→PathP : {A B : Ty Γ} {a : Tm Γ A} {b : Tm Γ B}
              → a ≡Tm b → (e : A ≡ B) → PathP (λ i → Tm Γ (e i)) a b
    ≡Tm→PathP h e = reindex (h .snd)

    -- ... in particular over `refl`, when the types agree
    ≡Tm→≡ : {A : Ty Γ} {a b : Tm Γ A} → a ≡Tm b → a ≡ b
    ≡Tm→≡ h = ≡Tm→PathP h refl

    ≡→≡Tm : {A : Ty Γ} {a b : Tm Γ A} → a ≡ b → a ≡Tm b
    ≡→≡Tm h = refl , h

    reflTm : {A : Ty Γ} {a : Tm Γ A} → a ≡Tm a
    reflTm = refl , refl

    symTm : {A B : Ty Γ} {a : Tm Γ A} {b : Tm Γ B} → a ≡Tm b → b ≡Tm a
    symTm (e , h) = sym e , symP h

    infixr 30 _∙Tm_
    _∙Tm_ : {A B B' : Ty Γ} {a : Tm Γ A} {b : Tm Γ B} {c : Tm Γ B'}
          → a ≡Tm b → b ≡Tm c → a ≡Tm c
    _∙Tm_ {Γ = Γ} (e , h) (e' , h') = e ∙ e' , compPathP' {B = Tm Γ} h h'

    -- transporting a term along a path of types does not change it
    subst≡Tm : {A B : Ty Γ} (e : A ≡ B) (a : Tm Γ A) → subst (Tm Γ) e a ≡Tm a
    subst≡Tm {Γ = Γ} e a = sym e , symP (subst-filler (Tm Γ) e a)

    -- substitution respects equality of terms (and of substitutions)
    cong[]Tm : {A B : Ty Γ} {a : Tm Γ A} {b : Tm Γ B} {σ τ : Δ ⟶ Γ}
             → a ≡Tm b → σ ≡ τ → a [ σ ]Tm ≡Tm b [ τ ]Tm
    cong[]Tm (e , h) s = (λ i → e i [ s i ]Ty) , (λ i → h i [ s i ]Tm)

    -- weakening a term and instantiating the new variable gives the term back
    [p][⟨⟩]Tm : {A B : Ty Γ} (b : Tm Γ B) (a : Tm Γ A)
              → b [ p ]Tm [ ⟨ a ⟩ ]Tm ≡Tm b
    [p][⟨⟩]Tm b a =
      symTm ([][]Tm b ⟨ a ⟩ p) ∙Tm cong[]Tm reflTm (p∘⟨⟩≡id a) ∙Tm [id]Tm b

    -- weakening a term commutes with weakening a substitution
    [p][⁺]Tm : {A B : Ty Γ} (b : Tm Γ B) (σ : Δ ⟶ Γ)
             → b [ p {A = A} ]Tm [ σ ⁺ ]Tm ≡Tm b [ σ ]Tm [ p ]Tm
    [p][⁺]Tm b σ =
      symTm ([][]Tm b (σ ⁺) p) ∙Tm cong[]Tm reflTm (p∘⁺ σ) ∙Tm [][]Tm b p σ

    -- | Extensionality for substitutions into `Γ ▹ A`

    -- every substitution into `Γ ▹ A` is a pairing
    ⟪⟫η : {A : Ty Γ} (τ : Δ ⟶ Γ ▹ A) {a : Tm Δ (A [ p ∘ τ ]Ty)}
        → q [ τ ]Tm ≡Tm a
        → -------------------
          ⟪ p ∘ τ , a ⟫ ≡ τ
    ⟪⟫η {A = A} τ h = sym (⟪⟫∘ τ p q (symTm h)) ∙ cong (_∘ τ) (⟪p,q⟫ A) ∙ ⋆IdR τ

    -- two substitutions into `Γ ▹ A` are equal if their components are
    ⟪⟫-ext : {A : Ty Γ} {τ τ' : Δ ⟶ Γ ▹ A}
           → p ∘ τ ≡ p ∘ τ'
           → q [ τ ]Tm ≡Tm q [ τ' ]Tm
           → -------------------------
             τ ≡ τ'
    ⟪⟫-ext {Δ = Δ} {A = A} {τ} {τ'} e h =
      sym (⟪⟫η τ (symTm qτ)) ∙ (λ i → ⟪ e i , r i ⟫) ∙ ⟪⟫η τ' (symTm qτ')
      where
        -- `q [ τ ]Tm` and `q [ τ' ]Tm`, retyped
        qτ : subst (Tm Δ) (sym ([][]Ty A τ p)) (q [ τ ]Tm) ≡Tm q [ τ ]Tm
        qτ = subst≡Tm _ _

        qτ' : subst (Tm Δ) (sym ([][]Ty A τ' p)) (q [ τ' ]Tm) ≡Tm q [ τ' ]Tm
        qτ' = subst≡Tm _ _

        r : PathP (λ i → Tm Δ (A [ e i ]Ty)) _ _
        r = ≡Tm→PathP (qτ ∙Tm h ∙Tm symTm qτ') _

    -- pairing is weakening followed by instantiation
    ⟪⟫≡⁺∘⟨⟩ : {A : Ty Γ} (σ : Δ ⟶ Γ) (a : Tm Δ (A [ σ ]Ty))
            → --------------------------
              ⟪ σ , a ⟫ ≡ σ ⁺ ∘ ⟨ a ⟩
    ⟪⟫≡⁺∘⟨⟩ σ a =
      ⟪⟫-ext ( p⟪⟫ σ a
             ∙ sym ( ⋆Assoc ⟨ a ⟩ (σ ⁺) p ∙ cong (_∘ ⟨ a ⟩) (p∘⁺ σ) ∙ sym (⋆Assoc ⟨ a ⟩ p σ)
                   ∙ cong (σ ∘_) (p∘⟨⟩≡id a) ∙ ⋆IdL σ))
             ( q⟪⟫ σ a
             ∙Tm symTm ([][]Tm q ⟨ a ⟩ (σ ⁺) ∙Tm cong[]Tm (q[⁺]Tm σ) refl ∙Tm q[⟨⟩]Tm a))

    -- instantiation commutes with a weakening given as a pairing
    ⟨⟩∘⟪⟫ : {A : Ty Γ} {A' : Ty Δ} (a : Tm Γ A) (σ : Δ ⟶ Γ)
            (v : Tm (Δ ▹ A') (A [ σ ∘ p ]Ty)) (a' : Tm Δ A')
          → v ≡Tm q
          → a [ σ ]Tm ≡Tm a'
          → ---------------------------------------
            ⟨ a ⟩ ∘ σ ≡ ⟪ σ ∘ p , v ⟫ ∘ ⟨ a' ⟩
    ⟨⟩∘⟪⟫ a σ v a' hv ha =
      ⟪⟫-ext ( (⋆Assoc σ ⟨ a ⟩ p ∙ cong (_∘ σ) (p∘⟨⟩≡id a) ∙ ⋆IdR σ)
             ∙ sym ( ⋆Assoc ⟨ a' ⟩ ⟪ σ ∘ p , v ⟫ p
                   ∙ cong (_∘ ⟨ a' ⟩) (p⟪⟫ (σ ∘ p) v)
                   ∙ sym (⋆Assoc ⟨ a' ⟩ p σ)
                   ∙ cong (σ ∘_) (p∘⟨⟩≡id a')
                   ∙ ⋆IdL σ))
             (     [][]Tm q σ ⟨ a ⟩
               ∙Tm cong[]Tm (q[⟨⟩]Tm a) refl
               ∙Tm ha
               ∙Tm symTm (     [][]Tm q ⟨ a' ⟩ ⟪ σ ∘ p , v ⟫
                           ∙Tm cong[]Tm (q⟪⟫ (σ ∘ p) v) refl
                           ∙Tm cong[]Tm hv refl
                           ∙Tm q[⟨⟩]Tm a'))

    -- | Equality of terms over a path of contexts

    -- Contexts need not form a set, so the path between them is given; the
    -- path between the types is still immaterial
    _≡Tm[_]_ : {Γ Γ' : Ctx} {A : Ty Γ} {B : Ty Γ'} → Tm Γ A → Γ ≡ Γ' → Tm Γ' B → Type (ℓ-max ℓTy ℓTm)
    _≡Tm[_]_ {A = A} {B} a e b =
      Σ[ S ∈ PathP (λ i → Ty (e i)) A B ] PathP (λ i → Tm (e i) (S i)) a b

    -- composition with equalities in a fixed context...
    _◁Tm_ : {Γ Γ' : Ctx} {A A' : Ty Γ} {B : Ty Γ'} {a : Tm Γ A} {a' : Tm Γ A'} {b : Tm Γ' B}
            {e : Γ ≡ Γ'}
          → a ≡Tm a' → a' ≡Tm[ e ] b → a ≡Tm[ e ] b
    _◁Tm_ {a = a} {a'} {e = e} h =
      J (λ Γ' e → {B : Ty Γ'} {b : Tm Γ' B} → a' ≡Tm[ e ] b → a ≡Tm[ e ] b)
        (λ k → h ∙Tm k) e

    _▷Tm_ : {Γ Γ' : Ctx} {A : Ty Γ} {B B' : Ty Γ'} {a : Tm Γ A} {b : Tm Γ' B} {b' : Tm Γ' B'}
            {e : Γ ≡ Γ'}
          → a ≡Tm[ e ] b → b ≡Tm b' → a ≡Tm[ e ] b'
    _▷Tm_ {a = a} {e = e} =
      J (λ Γ' e → {B B' : Ty Γ'} {b : Tm Γ' B} {b' : Tm Γ' B'}
                → a ≡Tm[ e ] b → b ≡Tm b' → a ≡Tm[ e ] b')
        (λ k h → k ∙Tm h) e

    -- ... and with each other
    _∙Tm[]_ : {Γ Γ' Γ'' : Ctx} {A : Ty Γ} {B : Ty Γ'} {B' : Ty Γ''}
              {a : Tm Γ A} {b : Tm Γ' B} {c : Tm Γ'' B'} {e : Γ ≡ Γ'} {e' : Γ' ≡ Γ''}
            → a ≡Tm[ e ] b → b ≡Tm[ e' ] c → a ≡Tm[ e ∙ e' ] c
    _∙Tm[]_ {a = a} {b} {e = e} {e'} k =
      J (λ Γ'' e' → {B' : Ty Γ''} {c : Tm Γ'' B'} → b ≡Tm[ e' ] c → a ≡Tm[ e ∙ e' ] c)
        (λ {_} {c} h → subst (λ r → a ≡Tm[ r ] c) (rUnit e) (k ▷Tm h)) e'

    -- Extensionality for substitutions over paths of contexts: the codomain
    -- is only equal to an extended context, along a path `e` that carries the
    -- projection and the variable
    ⟪⟫-extP : {A : Ty Γ} {Ξ Θ Θ' : Ctx} (d : Θ ≡ Θ') (e : Ξ ≡ Γ ▹ A)
              {π : Ξ ⟶ Γ} (pπ : PathP (λ i → e i ⟶ Γ) π p)
              {T : Ty Ξ} {v : Tm Ξ T} (pv : v ≡Tm[ e ] q)
              {τ : Θ ⟶ Ξ} {τ' : Θ' ⟶ Γ ▹ A}
            → PathP (λ i → d i ⟶ Γ) (π ∘ τ) (p ∘ τ')
            → v [ τ ]Tm ≡Tm[ d ] q [ τ' ]Tm
            → -------------------------------------
              PathP (λ i → d i ⟶ e i) τ τ'
    ⟪⟫-extP {Γ = Γ} {A = A} {Θ = Θ} d e {π} pπ {v = v} pv {τ} =
      J (λ Θ' d → {τ' : Θ' ⟶ Γ ▹ A}
                → PathP (λ i → d i ⟶ Γ) (π ∘ τ) (p ∘ τ')
                → v [ τ ]Tm ≡Tm[ d ] q [ τ' ]Tm
                → PathP (λ i → d i ⟶ e i) τ τ')
        (λ g1 g2 → f ▷ ⟪⟫-ext (sym (λ i → pπ i ∘ f i) ∙ g1)
                              (symTm ((λ i → pv .fst i [ f i ]Ty) , (λ i → pv .snd i [ f i ]Tm)) ∙Tm g2))
        d
      where
        -- τ, moved to `Γ ▹ A`
        f : PathP (λ i → Θ ⟶ e i) τ (subst (Θ ⟶_) e τ)
        f = subst-filler (Θ ⟶_) e τ

    -- substituting into an instantiation
    [⟨⟩][]Ty : {A : Ty Γ} (B : Ty (Γ ▹ A)) (a : Tm Γ A) (σ : Δ ⟶ Γ)
             → ------------------------------------------------------
               B [ ⟨ a ⟩ ]Ty [ σ ]Ty ≡ B [ σ ⁺ ]Ty [ ⟨ a [ σ ]Tm ⟩ ]Ty
    [⟨⟩][]Ty B a σ =
      sym ([][]Ty B σ ⟨ a ⟩) ∙ cong (B [_]Ty) (⟨⟩∘ a σ) ∙ [][]Ty B ⟨ a [ σ ]Tm ⟩ (σ ⁺)


  open CwF

  -- | Two CwFs on the same base category are equal as soon as their
  -- *computational* parts agree: the empty context, types and terms with their
  -- substitution, context extension with its projection, generic variable,
  -- weakening and sections.  Everything else — the h-level fields and all the
  -- laws and coherences — is a proposition (equations in the sets `Ty`, `Tm`
  -- and `C [_,_]`), hence transported for free by `isProp→PathP`.
  module _ {ℓTy ℓTm : Level} (Cw Cw' : CwF ℓTy ℓTm)
    (⟨⟩≡ : Cw .⟨⟩ .fst ≡ Cw' .⟨⟩ .fst)
    (Ty≡ : Cw .Ty ≡ Cw' .Ty)
    ([]Ty≡ : PathP (λ i → {Γ Δ : Ctx} → Ty≡ i Γ → Δ ⟶ Γ → Ty≡ i Δ)
                   (Cw ._[_]Ty) (Cw' ._[_]Ty))
    (Tm≡ : PathP (λ i → (Γ : Ctx) → Ty≡ i Γ → Type ℓTm) (Cw .Tm) (Cw' .Tm))
    ([]Tm≡ : PathP (λ i → {Γ Δ : Ctx} {A : Ty≡ i Γ}
                        → Tm≡ i Γ A → (σ : Δ ⟶ Γ) → Tm≡ i Δ ([]Ty≡ i A σ))
                   (Cw ._[_]Tm) (Cw' ._[_]Tm))
    (▹≡ : PathP (λ i → (Γ : Ctx) → Ty≡ i Γ → Ctx) (Cw ._▹_) (Cw' ._▹_))
    (p≡ : PathP (λ i → {Γ : Ctx} {A : Ty≡ i Γ} → ▹≡ i Γ A ⟶ Γ) (Cw .p) (Cw' .p))
    (q≡ : PathP (λ i → {Γ : Ctx} {A : Ty≡ i Γ}
                     → Tm≡ i (▹≡ i Γ A) ([]Ty≡ i A (p≡ i)))
                (Cw .q) (Cw' .q))
    (⁺≡ : PathP (λ i → {Γ Δ : Ctx} {A : Ty≡ i Γ} (σ : Δ ⟶ Γ)
                     → ▹≡ i Δ ([]Ty≡ i A σ) ⟶ ▹≡ i Γ A)
                (Cw ._⁺) (Cw' ._⁺))
    (⟨⟩'≡ : PathP (λ i → {Γ : Ctx} {A : Ty≡ i Γ} → Tm≡ i Γ A → Γ ⟶ ▹≡ i Γ A)
                  (Cw .⟨_⟩) (Cw' .⟨_⟩))
    (⟪⟫≡ : PathP (λ i → {Γ Δ : Ctx} {A : Ty≡ i Γ} (σ : Δ ⟶ Γ)
                      → Tm≡ i Δ ([]Ty≡ i A σ) → Δ ⟶ ▹≡ i Γ A)
                 (Cw .⟪_,_⟫) (Cw' .⟪_,_⟫))
    where

    private
      -- The propositional fields, in dependency order: each one is stated as a
      -- `PathP` over the computational data above and filled by `isProp→PathP`.
      -- They are defined *before* the record so that no clause of
      -- `makeACwFPath` refers to `makeACwFPath` itself.

      isSetTy≡ : PathP (λ i → (Γ : Ctx) → isSet (Ty≡ i Γ))
                       (Cw .isSetTy) (Cw' .isSetTy)
      isSetTy≡ = isProp→PathP (λ i → isPropΠ λ _ → isPropIsSet) _ _

      isSetTm≡ : PathP (λ i → (Γ : Ctx) (A : Ty≡ i Γ) → isSet (Tm≡ i Γ A))
                       (Cw .isSetTm) (Cw' .isSetTm)
      isSetTm≡ = isProp→PathP (λ i → isPropΠ2 λ _ _ → isPropIsSet) _ _

      [id]Ty≡ : PathP (λ i → {Γ : Ctx} (A : Ty≡ i Γ) → []Ty≡ i A id ≡ A)
                      (Cw .[id]Ty) (Cw' .[id]Ty)
      [id]Ty≡ = isProp→PathP
        (λ i → isPropImplicitΠ λ _ → isPropΠ λ _ → isSetTy≡ i _ _ _) _ _

      [][]Ty≡ : PathP (λ i → {Γ Θ Δ : Ctx} (A : Ty≡ i Γ) (σ' : Θ ⟶ Δ) (σ : Δ ⟶ Γ)
                           → []Ty≡ i A (σ ∘ σ') ≡ []Ty≡ i ([]Ty≡ i A σ) σ')
                      (Cw .[][]Ty) (Cw' .[][]Ty)
      [][]Ty≡ = isProp→PathP
        (λ i → isPropImplicitΠ3 λ _ _ _ → isPropΠ3 λ _ _ _ → isSetTy≡ i _ _ _) _ _

      -- `_≡Tm_` at stage `i` of the path, and its propositionality
      EqTm : (i : I) {Γ : Ctx} {A B : Ty≡ i Γ} → Tm≡ i Γ A → Tm≡ i Γ B → Type (ℓ-max ℓTy ℓTm)
      EqTm i {Γ} {A} {B} a b = Σ[ e ∈ A ≡ B ] PathP (λ j → Tm≡ i Γ (e j)) a b

      isPropEqTm : (i : I) {Γ : Ctx} {A B : Ty≡ i Γ} (a : Tm≡ i Γ A) (b : Tm≡ i Γ B)
                 → isProp (EqTm i a b)
      isPropEqTm i a b =
        isPropΣ (isSetTy≡ i _ _ _) λ _ → isOfHLevelPathP' 1 (isSetTm≡ i _ _) _ _

      [id]Tm≡ : PathP (λ i → {Γ : Ctx} {A : Ty≡ i Γ} (a : Tm≡ i Γ A)
                           → EqTm i ([]Tm≡ i a id) a)
                      (Cw .[id]Tm) (Cw' .[id]Tm)
      [id]Tm≡ = isProp→PathP
        (λ i → isPropImplicitΠ2 λ _ _ → isPropΠ λ _ → isPropEqTm i _ _) _ _

      [][]Tm≡ : PathP (λ i → {Γ Θ Δ : Ctx} {A : Ty≡ i Γ}
                             (a : Tm≡ i Γ A) (σ' : Θ ⟶ Δ) (σ : Δ ⟶ Γ)
                           → EqTm i ([]Tm≡ i a (σ ∘ σ')) ([]Tm≡ i ([]Tm≡ i a σ) σ'))
                      (Cw .[][]Tm) (Cw' .[][]Tm)
      [][]Tm≡ = isProp→PathP
        (λ i → isPropImplicitΠ4 λ _ _ _ _ → isPropΠ3 λ _ _ _ → isPropEqTm i _ _) _ _

      ⟨⟩∘≡ : PathP (λ i → {Γ Δ : Ctx} {A : Ty≡ i Γ} (a : Tm≡ i Γ A) (σ : Δ ⟶ Γ)
                        → ⟨⟩'≡ i a ∘ σ ≡ ⁺≡ i σ ∘ ⟨⟩'≡ i ([]Tm≡ i a σ))
                   (Cw .⟨⟩∘) (Cw' .⟨⟩∘)
      ⟨⟩∘≡ = isProp→PathP
        (λ i → isPropImplicitΠ3 λ _ _ _ → isPropΠ2 λ _ _ → isSetHom _ _) _ _

      p⁺∘⟨q⟩≡id≡ : PathP (λ i → {Γ : Ctx} {A : Ty≡ i Γ}
                              → ⁺≡ i (p≡ i {A = A}) ∘ ⟨⟩'≡ i (q≡ i)
                                ≡ id {▹≡ i Γ A})
                         (Cw .p⁺∘⟨q⟩≡id) (Cw' .p⁺∘⟨q⟩≡id)
      p⁺∘⟨q⟩≡id≡ = isProp→PathP
        (λ i → isPropImplicitΠ2 λ _ _ → isSetHom _ _) _ _

      ∘⁺≡ : PathP (λ i → {Γ Θ Δ : Ctx} {A : Ty≡ i Γ} (σ' : Θ ⟶ Δ) (σ : Δ ⟶ Γ)
                       → PathP (λ j → ▹≡ i Θ ([][]Ty≡ i A σ' σ j) ⟶ ▹≡ i Γ A)
                               (⁺≡ i (σ ∘ σ')) (⁺≡ i σ ∘ ⁺≡ i σ'))
                  (Cw .∘⁺) (Cw' .∘⁺)
      ∘⁺≡ = isProp→PathP
        (λ i → isPropImplicitΠ4 λ _ _ _ _ → isPropΠ2 λ _ _ →
                 isOfHLevelPathP' 1 isSetHom _ _) _ _

      id⁺≡ : PathP (λ i → {Γ : Ctx} {A : Ty≡ i Γ}
                        → PathP (λ j → ▹≡ i Γ ([id]Ty≡ i A j) ⟶ ▹≡ i Γ A)
                                (⁺≡ i id) id)
                   (Cw .id⁺) (Cw' .id⁺)
      id⁺≡ = isProp→PathP
        (λ i → isPropImplicitΠ2 λ _ _ → isOfHLevelPathP' 1 isSetHom _ _) _ _

      p∘⁺≡ : PathP (λ i → {Γ Δ : Ctx} {A : Ty≡ i Γ} (σ : Δ ⟶ Γ)
                        → p≡ i {A = A} ∘ ⁺≡ i σ ≡ σ ∘ p≡ i)
                   (Cw .p∘⁺) (Cw' .p∘⁺)
      p∘⁺≡ = isProp→PathP
        (λ i → isPropImplicitΠ3 λ _ _ _ → isPropΠ λ _ → isSetHom _ _) _ _

      q[⁺]Tm≡ : PathP (λ i → {Γ Δ : Ctx} {A : Ty≡ i Γ} (σ : Δ ⟶ Γ)
                           → EqTm i ([]Tm≡ i (q≡ i {A = A}) (⁺≡ i σ))
                                    (q≡ i {A = []Ty≡ i A σ}))
                      (Cw .q[⁺]Tm) (Cw' .q[⁺]Tm)
      q[⁺]Tm≡ = isProp→PathP
        (λ i → isPropImplicitΠ3 λ _ _ _ → isPropΠ λ _ → isPropEqTm i _ _) _ _

      p∘⟨⟩≡id≡ : PathP (λ i → {Γ : Ctx} {A : Ty≡ i Γ} (a : Tm≡ i Γ A)
                            → p≡ i ∘ ⟨⟩'≡ i a ≡ id)
                       (Cw .p∘⟨⟩≡id) (Cw' .p∘⟨⟩≡id)
      p∘⟨⟩≡id≡ = isProp→PathP
        (λ i → isPropImplicitΠ2 λ _ _ → isPropΠ λ _ → isSetHom _ _) _ _

      q[⟨⟩]Tm≡ : PathP (λ i → {Γ : Ctx} {A : Ty≡ i Γ} (a : Tm≡ i Γ A)
                            → EqTm i ([]Tm≡ i (q≡ i) (⟨⟩'≡ i a)) a)
                       (Cw .q[⟨⟩]Tm) (Cw' .q[⟨⟩]Tm)
      q[⟨⟩]Tm≡ = isProp→PathP
        (λ i → isPropImplicitΠ2 λ _ _ → isPropΠ λ _ → isPropEqTm i _ _) _ _

      p⟪⟫≡ : PathP (λ i → {Γ Δ : Ctx} {A : Ty≡ i Γ}
                          (σ : Δ ⟶ Γ) (a : Tm≡ i Δ ([]Ty≡ i A σ))
                        → p≡ i {A = A} ∘ ⟪⟫≡ i {A = A} σ a ≡ σ)
                   (Cw .p⟪⟫) (Cw' .p⟪⟫)
      p⟪⟫≡ = isProp→PathP
        (λ i → isPropImplicitΠ3 λ _ _ _ → isPropΠ2 λ _ _ → isSetHom _ _) _ _

      q⟪⟫≡ : PathP (λ i → {Γ Δ : Ctx} {A : Ty≡ i Γ}
                          (σ : Δ ⟶ Γ) (a : Tm≡ i Δ ([]Ty≡ i A σ))
                        → EqTm i ([]Tm≡ i (q≡ i {A = A}) (⟪⟫≡ i {A = A} σ a)) a)
                   (Cw .q⟪⟫) (Cw' .q⟪⟫)
      q⟪⟫≡ = isProp→PathP
        (λ i → isPropImplicitΠ3 λ _ _ _ → isPropΠ2 λ _ _ → isPropEqTm i _ _) _ _

      ⟪⟫∘≡ : PathP (λ i → {Γ Θ Δ : Ctx} {A : Ty≡ i Γ}
                          (σ' : Θ ⟶ Δ) (σ : Δ ⟶ Γ) (a : Tm≡ i Δ ([]Ty≡ i A σ))
                          {a' : Tm≡ i Θ ([]Ty≡ i A (σ ∘ σ'))}
                        → EqTm i a' ([]Tm≡ i a σ')
                        → ⟪⟫≡ i {A = A} σ a ∘ σ' ≡ ⟪⟫≡ i {A = A} (σ ∘ σ') a')
                   (Cw .⟪⟫∘) (Cw' .⟪⟫∘)
      ⟪⟫∘≡ = isProp→PathP
        (λ i → isPropImplicitΠ4 λ _ _ _ _ → isPropΠ3 λ _ _ _ →
                 isPropImplicitΠ λ _ → isPropΠ λ _ → isSetHom _ _) _ _

      ⟪p,q⟫≡ : PathP (λ i → {Γ : Ctx} (A : Ty≡ i Γ)
                          → ⟪⟫≡ i {A = A} (p≡ i {A = A}) (q≡ i {A = A}) ≡ id)
                     (Cw .⟪p,q⟫) (Cw' .⟪p,q⟫)
      ⟪p,q⟫≡ = isProp→PathP
        (λ i → isPropImplicitΠ λ _ → isPropΠ λ _ → isSetHom _ _) _ _

    makeACwFPath : Cw ≡ Cw'
    makeACwFPath i .⟨⟩ =
      Σ≡Prop (isPropIsTerminal C) {u = Cw .⟨⟩} {v = Cw' .⟨⟩} ⟨⟩≡ i
    makeACwFPath i .Ty        = Ty≡ i
    makeACwFPath i .isSetTy   = isSetTy≡ i
    makeACwFPath i ._[_]Ty    = []Ty≡ i
    makeACwFPath i .[id]Ty    = [id]Ty≡ i
    makeACwFPath i .[][]Ty    = [][]Ty≡ i
    makeACwFPath i .Tm        = Tm≡ i
    makeACwFPath i .isSetTm   = isSetTm≡ i
    makeACwFPath i ._[_]Tm    = []Tm≡ i
    makeACwFPath i .[id]Tm    = [id]Tm≡ i
    makeACwFPath i .[][]Tm    = [][]Tm≡ i
    makeACwFPath i ._▹_       = ▹≡ i
    makeACwFPath i .p         = p≡ i
    makeACwFPath i .q         = q≡ i
    makeACwFPath i ._⁺        = ⁺≡ i
    makeACwFPath i .⟨_⟩       = ⟨⟩'≡ i
    makeACwFPath i .⟨⟩∘       = ⟨⟩∘≡ i
    makeACwFPath i .p⁺∘⟨q⟩≡id = p⁺∘⟨q⟩≡id≡ i
    makeACwFPath i .∘⁺        = ∘⁺≡ i
    makeACwFPath i .id⁺       = id⁺≡ i
    makeACwFPath i .p∘⁺       = p∘⁺≡ i
    makeACwFPath i .q[⁺]Tm    = q[⁺]Tm≡ i
    makeACwFPath i .p∘⟨⟩≡id   = p∘⟨⟩≡id≡ i
    makeACwFPath i .q[⟨⟩]Tm   = q[⟨⟩]Tm≡ i
    makeACwFPath i .⟪_,_⟫     = ⟪⟫≡ i
    makeACwFPath i .p⟪⟫       = p⟪⟫≡ i
    makeACwFPath i .q⟪⟫       = q⟪⟫≡ i
    makeACwFPath i .⟪⟫∘       = ⟪⟫∘≡ i
    makeACwFPath i .⟪p,q⟫     = ⟪p,q⟫≡ i

