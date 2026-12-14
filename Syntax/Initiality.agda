-- The syntactic model of each theory is its initial model
module Syntax.Initiality where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category

open import ACwF.Models
open import ACwF.Morphism.Models

import Syntax.Syn as Syn
import Syntax.Initial as Initial

SynCat : Theory → Category ℓ-zero ℓ-zero
SynCat = Syn.SynCat

Syn : (t : Theory) → Model (SynCat t) t ℓ-zero ℓ-zero
Syn = Syn.Syn

-- A model of `t` receives exactly one morphism from the syntax of `t`
Syn-initial : {ℓOb ℓHom ℓTy ℓTm : Level} {C : Category ℓOb ℓHom} (t : Theory)
              (N : Model C t ℓTy ℓTm) → isContr (Model-Morphism t (Syn t) N)
Syn-initial t = Initial.Syn-initial t
