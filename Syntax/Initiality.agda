-- The syntactic models are the initial models
module Syntax.Initiality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Unit using (Unit; tt)

open import Cubical.Categories.Category

open import ACwF.Base
open import ACwF.Eq
open import ACwF.Id
open import ACwF.Models
open import ACwF.Morphism.Base
open import ACwF.Morphism.Pi
open import ACwF.Morphism.Sigma
open import ACwF.Morphism.Empty
open import ACwF.Morphism.Unit
open import ACwF.Morphism.Bool
open import ACwF.Morphism.Nat
open import ACwF.Morphism.Eq
open import ACwF.Morphism.Id
open import ACwF.Morphism.Models

import Syntax.Syn as Sy

-- | The core of every theory

-- The syntax of the theory `t` is a model of the core.  A model of the core
-- with identity types or equality types whenever `t` has them receives
-- exactly one morphism from it that preserves them.
module Core (t : Theory) {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom}
            (N : TT₀ C ℓTy ℓTm)
            (NE : HasEq t → Eq-Structure (N .TT₀.cwf))
            (NI : HasId t → Id-Structure (N .TT₀.cwf)) where

  open import Syntax.Syn t
  open import Syntax.Recursor t
  open import Syntax.Initial t

  private
    module N = TT₀ N

    -- the structures, as the record that the interpretation takes
    S : Structures C ℓTy ℓTm
    S .Structures.cwf   = N.cwf
    S .Structures.Units = N.Units
    S .Structures.Πs    = N.Πs
    S .Structures.⊥s    = N.⊥s
    S .Structures.Bools = N.Bools
    S .Structures.Nats  = N.Nats
    S .Structures.Σs    = N.Σs
    S .Structures.Eqs   = NE
    S .Structures.Ids   = NI

  -- the interpretation
  ⟦⟧-TT₀ : TT₀-Morphism SynTT₀ N
  ⟦⟧-TT₀ .TT₀-Morphism.cwfMor  = ⟦⟧-morphism S
  ⟦⟧-TT₀ .TT₀-Morphism.Πmor    = ⟦⟧-Π S
  ⟦⟧-TT₀ .TT₀-Morphism.Σmor    = ⟦⟧-Σ S
  ⟦⟧-TT₀ .TT₀-Morphism.⊥mor    = ⟦⟧-⊥ S
  ⟦⟧-TT₀ .TT₀-Morphism.Unitmor = ⟦⟧-Unit S
  ⟦⟧-TT₀ .TT₀-Morphism.Boolmor = ⟦⟧-Bool S
  ⟦⟧-TT₀ .TT₀-Morphism.Natmor  = ⟦⟧-Nat S

  ⟦⟧-Eqs : (w : HasEq t) → Eq-Morphism (⟦⟧-TT₀ .TT₀-Morphism.cwfMor) (SynEq w) (NE w)
  ⟦⟧-Eqs = ⟦⟧-Eq S

  ⟦⟧-Ids : (w : HasId t) → Id-Morphism (⟦⟧-TT₀ .TT₀-Morphism.cwfMor) (SynId w) (NI w)
  ⟦⟧-Ids = ⟦⟧-Id S

  -- any other morphism is equal to it
  module _ (G : TT₀-Morphism SynTT₀ N)
           (GE : (w : HasEq t) → Eq-Morphism (G .TT₀-Morphism.cwfMor) (SynEq w) (NE w))
           (GI : (w : HasId t) → Id-Morphism (G .TT₀-Morphism.cwfMor) (SynId w) (NI w)) where

    private
      module G = TT₀-Morphism G

    cwfPath : ⟦⟧-TT₀ .TT₀-Morphism.cwfMor ≡ G.cwfMor
    cwfPath = sym (Uniqueness.unique S K)
      where
        K : Morphism S
        K .Morphism.cwfMor  = G.cwfMor
        K .Morphism.Unitmor = G.Unitmor
        K .Morphism.Πmor    = G.Πmor
        K .Morphism.⊥mor    = G.⊥mor
        K .Morphism.Boolmor = G.Boolmor
        K .Morphism.Natmor  = G.Natmor
        K .Morphism.Σmor    = G.Σmor
        K .Morphism.Eqmor   = GE
        K .Morphism.Idmor   = GI

    corePath : ⟦⟧-TT₀ ≡ G
    corePath = TT₀-Morphism≡ cwfPath

-- | The syntactic models

SynCat : Theory → Category ℓ-zero ℓ-zero
SynCat t = Sy.SynCat t

SynTT₀ : TT₀ (SynCat tt₀) ℓ-zero ℓ-zero
SynTT₀ = Sy.SynTT₀ tt₀

SynITT₀ : ITT₀ (SynCat itt₀) ℓ-zero ℓ-zero
SynITT₀ .ITT₀.core = Sy.SynTT₀ itt₀
SynITT₀ .ITT₀.Ids  = Sy.SynId itt₀ tt

SynETT₀ : ETT₀ (SynCat ett₀) ℓ-zero ℓ-zero
SynETT₀ .ETT₀.core = Sy.SynTT₀ ett₀
SynETT₀ .ETT₀.Eqs  = Sy.SynEq ett₀ tt

Syn : (t : Theory) → Model (SynCat t) t ℓ-zero ℓ-zero
Syn tt₀  = SynTT₀
Syn itt₀ = SynITT₀
Syn ett₀ = SynETT₀

-- | Initiality

module _ {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} where

  -- the core
  SynTT₀-initial : (N : TT₀ C ℓTy ℓTm) → isContr (TT₀-Morphism SynTT₀ N)
  SynTT₀-initial N .fst   = Core.⟦⟧-TT₀ tt₀ N (λ ()) (λ ())
  SynTT₀-initial N .snd G = Core.corePath tt₀ N (λ ()) (λ ()) G (λ ()) (λ ())

  -- intensional type theory
  module _ (N : ITT₀ C ℓTy ℓTm) where

    private
      module N = ITT₀ N
      module K = Core itt₀ N.core (λ ()) (λ _ → N.Ids)

    SynITT₀-initial : isContr (ITT₀-Morphism SynITT₀ N)
    SynITT₀-initial .fst .ITT₀-Morphism.coreMor = K.⟦⟧-TT₀
    SynITT₀-initial .fst .ITT₀-Morphism.Idmor   = K.⟦⟧-Ids tt
    SynITT₀-initial .snd G =
      ITT₀-Morphism≡ (K.corePath (G .ITT₀-Morphism.coreMor) (λ ()) (λ _ → G .ITT₀-Morphism.Idmor))

  -- extensional type theory
  module _ (N : ETT₀ C ℓTy ℓTm) where

    private
      module N = ETT₀ N
      module K = Core ett₀ N.core (λ _ → N.Eqs) (λ ())

    SynETT₀-initial : isContr (ETT₀-Morphism SynETT₀ N)
    SynETT₀-initial .fst .ETT₀-Morphism.coreMor = K.⟦⟧-TT₀
    SynETT₀-initial .fst .ETT₀-Morphism.Eqmor   = K.⟦⟧-Eqs tt
    SynETT₀-initial .snd G =
      ETT₀-Morphism≡ (K.corePath (G .ETT₀-Morphism.coreMor) (λ _ → G .ETT₀-Morphism.Eqmor) (λ ()))

  -- The syntactic model of each theory is its initial model
  Syn-initial : (t : Theory) (N : Model C t ℓTy ℓTm) → isContr (Model-Morphism t (Syn t) N)
  Syn-initial tt₀  = SynTT₀-initial
  Syn-initial itt₀ = SynITT₀-initial
  Syn-initial ett₀ = SynETT₀-initial
