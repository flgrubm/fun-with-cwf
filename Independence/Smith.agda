-- Without universes no two terms are provably distinct
--
-- For any theory `t` built from the type formers of TypeFormer (so without
-- universes), any closed type A and closed terms a and b of A:
--
--   * a ≠ b is not provable: there is no term of the empty type in the
--     context of a proof that a and b are equal. The proof interprets the
--     syntax in the model where every type is a proposition
--     (CwF.Instances.hProp).
--
-- For true and false, and for zero and one, this is the result of Smith,
-- "The Independence of Peano's Fourth Axiom from Martin-Löf's Type Theory
-- Without Universes" (JSL 1988). For these the statement is independent:
--
--   * true = false and zero = one are not provable either, by the
--     interpretation in iterative sets, where the booleans and the natural
--     numbers are the real ones.
--
-- Only the interpretation of the syntax (Syntax.Recursor) is needed, not
-- its uniqueness.
open import CwF.Models using (TypeFormer; TypeFormers)

module Independence.Smith (fs : TypeFormers) where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Bool using (true≢false)
open import Cubical.Data.Nat using (znots)
open import Cubical.Data.IterativeSets.Base using (El⁰; isSetV⁰)

open import CwF.Instances.hProp
open import CwF.Instances.IterativeSets

open import Syntax.Base fs
open import Syntax.Recursor fs

open TypeFormer

-- | No two terms are provably distinct

module _ {A : Ty ε} (a b : Tm ε A) (w⊥ : has ⊥-type) where

  -- with identity types ...
  module _ (wI : has Id-types) where

    ¬distinct : Tm (ε ▹ IdTy wI A a b) (⊥Ty w⊥) → ⊥
    ¬distinct c =
      ⟦_⟧Tm M c (tt* , ⟦_⟧Ty M A tt* .snd _ _) .lower
      where M = hProp-Model {ℓ-zero} fs

    -- also not as a function into the empty type
    ¬distinct-Π : (wΠ : has Π-types) → Tm ε (ΠTy wΠ (IdTy wI A a b) (⊥Ty w⊥)) → ⊥
    ¬distinct-Π wΠ f = ¬distinct (app f)

  -- ... and with equality types
  module _ (wE : has Eq-types) where

    ¬distinct-Eq : Tm (ε ▹ EqTy wE A a b) (⊥Ty w⊥) → ⊥
    ¬distinct-Eq c =
      ⟦_⟧Tm M c (tt* , ⟦_⟧Ty M A tt* .snd _ _) .lower
      where M = hProp-Model {ℓ-zero} fs

    ¬distinct-Eq-Π : (wΠ : has Π-types) → Tm ε (ΠTy wΠ (EqTy wE A a b) (⊥Ty w⊥)) → ⊥
    ¬distinct-Eq-Π wΠ f = ¬distinct-Eq (app f)

-- | True and false

module _ (wB : has Bool-type) where

  private
    BTy : Ty ε
    BTy = BoolTy wB

    tr fa : Tm ε BTy
    tr = Btrue
    fa = Bfalse

  -- | Identity types

  module _ (wI : has Id-types) where

    private
      true≡false : Ty ε
      true≡false = IdTy wI BTy tr fa

    -- true ≠ false is not provable ...
    ¬true≢false : (w⊥ : has ⊥-type) → Tm (ε ▹ true≡false) (⊥Ty w⊥) → ⊥
    ¬true≢false w⊥ = ¬distinct tr fa w⊥ wI

    -- ... also not as a function into the empty type
    ¬true≢false-Π : (w⊥ : has ⊥-type) (wΠ : has Π-types)
                  → Tm ε (ΠTy wΠ true≡false (⊥Ty w⊥)) → ⊥
    ¬true≢false-Π w⊥ = ¬distinct-Π tr fa w⊥ wI

    -- true = false is not provable
    ¬true≡false : Tm ε true≡false → ⊥
    ¬true≡false a = true≢false (cong lower (⟦_⟧Tm (V-Model {ℓ-zero} fs) a tt*))

  -- | Equality types

  module _ (wE : has Eq-types) where

    private
      true≡false : Ty ε
      true≡false = EqTy wE BTy tr fa

    ¬true≢false-Eq : (w⊥ : has ⊥-type) → Tm (ε ▹ true≡false) (⊥Ty w⊥) → ⊥
    ¬true≢false-Eq w⊥ = ¬distinct-Eq tr fa w⊥ wE

    ¬true≢false-Eq-Π : (w⊥ : has ⊥-type) (wΠ : has Π-types)
                     → Tm ε (ΠTy wΠ true≡false (⊥Ty w⊥)) → ⊥
    ¬true≢false-Eq-Π w⊥ = ¬distinct-Eq-Π tr fa w⊥ wE

    ¬true≡false-Eq : Tm ε true≡false → ⊥
    ¬true≡false-Eq a = true≢false (cong lower (⟦_⟧Tm (V-Model {ℓ-zero} fs) a tt*))

-- | Zero and one (Peano's fourth axiom)
--
-- The successor of zero is `Nsuc [ ⟨ Nzero ⟩ ]Tm`, whose type is not NatTy
-- but `NatTy [ p ]Ty [ ⟨ Nzero ⟩ ]Ty`. So the results are stated for any
-- term `one` of type NatTy that is equal to it over a path of types.
-- (Transporting it along a fixed path gives such a term, but the
-- interpretation of a transported term is very slow to type check.)

module _ (wN : has Nat-type) where

  private
    NTy : Ty ε
    NTy = NatTy wN

    zero' : Tm ε NTy
    zero' = Nzero

  module _ (one : Tm ε NTy) (e : NTy [ p ]Ty [ ⟨ zero' ⟩ ]Ty ≡ NTy)
           (h : PathP (λ i → Tm ε (e i)) (Nsuc [ ⟨ zero' ⟩ ]Tm) one) where

    private
      -- one is interpreted by 1 in iterative sets
      ⟦one⟧ : ⟦_⟧Tm (V-Model {ℓ-zero} fs) one tt* ≡ lift 1
      ⟦one⟧ =
        sym (subst (λ c → PathP (λ i → El⁰ (c i)) (lift 1) (⟦_⟧Tm (V-Model fs) one tt*))
                   (isSetV⁰ _ _ (λ i → ⟦_⟧Ty (V-Model fs) (e i) tt*) refl)
                   (λ i → ⟦_⟧Tm (V-Model fs) (h i) tt*))

    -- | Identity types

    module _ (wI : has Id-types) where

      private
        zero≡one : Ty ε
        zero≡one = IdTy wI NTy zero' one

      -- zero ≠ one is not provable ...
      ¬zero≢one : (w⊥ : has ⊥-type) → Tm (ε ▹ zero≡one) (⊥Ty w⊥) → ⊥
      ¬zero≢one w⊥ = ¬distinct zero' one w⊥ wI

      -- ... also not as a function into the empty type
      ¬zero≢one-Π : (w⊥ : has ⊥-type) (wΠ : has Π-types)
                  → Tm ε (ΠTy wΠ zero≡one (⊥Ty w⊥)) → ⊥
      ¬zero≢one-Π w⊥ = ¬distinct-Π zero' one w⊥ wI

      -- zero = one is not provable
      ¬zero≡one : Tm ε zero≡one → ⊥
      ¬zero≡one a = znots (cong lower (⟦_⟧Tm (V-Model {ℓ-zero} fs) a tt* ∙ ⟦one⟧))

    -- | Equality types

    module _ (wE : has Eq-types) where

      private
        zero≡one : Ty ε
        zero≡one = EqTy wE NTy zero' one

      ¬zero≢one-Eq : (w⊥ : has ⊥-type) → Tm (ε ▹ zero≡one) (⊥Ty w⊥) → ⊥
      ¬zero≢one-Eq w⊥ = ¬distinct-Eq zero' one w⊥ wE

      ¬zero≢one-Eq-Π : (w⊥ : has ⊥-type) (wΠ : has Π-types)
                     → Tm ε (ΠTy wΠ zero≡one (⊥Ty w⊥)) → ⊥
      ¬zero≢one-Eq-Π w⊥ = ¬distinct-Eq-Π zero' one w⊥ wE

      ¬zero≡one-Eq : Tm ε zero≡one → ⊥
      ¬zero≡one-Eq a = znots (cong lower (⟦_⟧Tm (V-Model {ℓ-zero} fs) a tt* ∙ ⟦one⟧))

  -- There is such a term
  one-exists : Σ[ one ∈ Tm ε NTy ] Σ[ e ∈ NTy [ p ]Ty [ ⟨ zero' ⟩ ]Ty ≡ NTy ]
               PathP (λ i → Tm ε (e i)) (Nsuc [ ⟨ zero' ⟩ ]Tm) one
  one-exists = subst (Tm ε) eN s , eN , subst-filler (Tm ε) eN s
    where
      s = Nsuc [ ⟨ zero' ⟩ ]Tm
      eN : NTy [ p ]Ty [ ⟨ zero' ⟩ ]Ty ≡ NTy
      eN = cong (_[ ⟨ zero' ⟩ ]Ty) (Nat[]Ty wN p) ∙ Nat[]Ty wN ⟨ zero' ⟩
