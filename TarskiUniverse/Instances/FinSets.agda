module TarskiUniverse.Instances.FinSets  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels

open import Cubical.Data.Unit
open import Cubical.Data.SumFin
open import Cubical.Data.SumFin.Properties
open import Cubical.Data.Nat
open import Cubical.Data.Empty.Properties using (uninhabEquiv)

open import Cubical.Relation.Nullary

open import TarskiUniverse.Base

open BareTarskiUniverse

module _ where
  BareTarskiUniverseℕ : BareTarskiUniverse ℓ-zero ℕ
  BareTarskiUniverseℕ .isSetU    = isSetℕ
  BareTarskiUniverseℕ .El n      = Fin n
  BareTarskiUniverseℕ .isSetEl n = isSetFin {k = n}

  hasUnitℕ : hasUnit BareTarskiUniverseℕ
  hasUnitℕ .hasUnit.Unit          = 1
  hasUnitℕ .hasUnit.isContrElUnit = isContrSumFin1

  hasSigmaℕ : hasSigma BareTarskiUniverseℕ
  hasSigmaℕ .hasSigma.Sigma _      = totalSum
  hasSigmaℕ .hasSigma.SigmaIso _ _ = equivToIso (invEquiv (SumFinΣ≃ _ _))

  TarskiUniverseℕ : TarskiUniverse ℓ-zero ℕ
  TarskiUniverseℕ .TarskiUniverse.TU = BareTarskiUniverseℕ
  TarskiUniverseℕ .TarskiUniverse.hasUnitTU = hasUnitℕ
  TarskiUniverseℕ .TarskiUniverse.hasSigmaTU = hasSigmaℕ

  hasPiℕ : hasPi BareTarskiUniverseℕ
  hasPiℕ .hasPi.Pi _      = totalProd
  hasPiℕ .hasPi.PiIso _ _ = equivToIso (invEquiv (SumFinΠ≃ _ _))

  hasEmptyℕ : hasEmpty BareTarskiUniverseℕ
  hasEmptyℕ .hasEmpty.Empty    = 0
  hasEmptyℕ .hasEmpty.EmptyIso = idIso

  hasBoolℕ : hasBool BareTarskiUniverseℕ
  hasBoolℕ .hasBool.Boo    = 2
  hasBoolℕ .hasBool.BooIso = equivToIso SumFin2≃Bool

  -- the number of proofs of a decided proposition
  decSize : {ℓ : Level} {P : Type ℓ}
          → Dec P
          → -------
            ℕ
  decSize (yes _) = 1
  decSize (no _)  = 0

  -- a decided proposition is the finite set of its proofs
  decSizeIso : {ℓ : Level} {P : Type ℓ}
             → isProp P
             → (d : Dec P)
             → ---------------------------
               Iso (Fin (decSize d)) P
  decSizeIso isPropP (yes x) = isContr→Iso isContrSumFin1 (inhProp→isContr x isPropP)
  decSizeIso _       (no ¬x) = equivToIso (uninhabEquiv (λ ()) ¬x)

  hasEqℕ : hasEq BareTarskiUniverseℕ
  hasEqℕ .hasEq.Eq n a b    = decSize (discreteFin a b)
  hasEqℕ .hasEq.EqIso n a b = decSizeIso (isSetFin {k = n} a b) (discreteFin a b)
