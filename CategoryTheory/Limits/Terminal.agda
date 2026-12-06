-- Terminal objects
module CategoryTheory.Limits.Terminal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

open import CategoryTheory.Category

open CategoryStr
open Category

private
  variable
    ℓ ℓ' : Level

module _ (C : Category ℓ ℓ') where

  isTerminal : (x : C .str .ob) → Type (ℓ-max ℓ ℓ')
  isTerminal x = (y : C .str .ob) → isContr (C [ y , x ])

  Terminal : Type (ℓ-max ℓ ℓ')
  Terminal = Σ[ x ∈ C .str .ob ] isTerminal x

  terminalOb : Terminal → C .str .ob
  terminalOb = fst

  terminalArrow : (T : Terminal) (y : C .str .ob) → C [ y , terminalOb T ]
  terminalArrow T y = T .snd y .fst

  terminalArrowUnique : {T : Terminal} {y : C .str .ob} (f : C [ y , terminalOb T ])
                      → terminalArrow T y ≡ f
  terminalArrowUnique {T} {y} f = T .snd y .snd f

  isPropIsTerminal : (x : C .str .ob) → isProp (isTerminal x)
  isPropIsTerminal _ = isPropΠ λ _ → isPropIsContr
