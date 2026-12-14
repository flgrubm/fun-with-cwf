-- Initiality as an initial object: the syntax of a theory is the initial
-- object of the category of its models over categories with a set of objects
module Syntax.InitialObject where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Limits.Initial

open import ACwF.Models
open import ACwF.Models.Category

open import Syntax.Initiality
import Syntax.IsSetCon as IsSetCon

open StrictModel

-- The syntax of `t`, as an object of the category of its models
SynModel : (t : Theory) → StrictModel t ℓ-zero ℓ-zero ℓ-zero ℓ-zero
SynModel t .cat     = SynCat t
SynModel t .isSetOb = IsSetCon.isSetCon t
SynModel t .model   = Syn t

-- ... which is initial
Syn-isInitial : (t : Theory) → isInitial (MODELS t ℓ-zero ℓ-zero ℓ-zero ℓ-zero) (SynModel t)
Syn-isInitial t N = Syn-initial t (N .model)

SynInitial : (t : Theory) → Initial (MODELS t ℓ-zero ℓ-zero ℓ-zero ℓ-zero)
SynInitial t = SynModel t , Syn-isInitial t
