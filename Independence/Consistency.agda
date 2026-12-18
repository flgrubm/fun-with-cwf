-- Consistency: there is no closed term of the empty type
--
-- This holds for any theory `t` built from the type formers of TypeFormer,
-- by the interpretation in iterative sets.
open import CwF.Models using (TypeFormer; TypeFormers)

module Independence.Consistency (fs : TypeFormers) where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt*)

open import CwF.Instances.IterativeSets

open import Syntax.Base fs
open import Syntax.Recursor fs

open TypeFormer

consistent : (w⊥ : has ⊥-type) → Tm ε (⊥Ty w⊥) → ⊥
consistent w⊥ a = ⟦_⟧Tm (V-Model {ℓ-zero} fs) a tt* .lower
