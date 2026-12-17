-- Consistency: there is no closed term of the empty type
--
-- This holds for any theory `t` built from the type formers of TypeFormer,
-- by the interpretation in iterative sets.
open import CwF.Models using (TypeTheory; TypeFormer)

module Independence.Consistency (t : TypeTheory) where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt*)

open import CwF.Instances.IterativeSets

open import Syntax.Base t
open import Syntax.Recursor t

open TypeFormer

consistent : (w⊥ : has ⊥-type) → Tm ε (⊥Ty w⊥) → ⊥
consistent w⊥ a = ⟦_⟧Tm (V-Model {ℓ-zero} t) a tt* .lower
