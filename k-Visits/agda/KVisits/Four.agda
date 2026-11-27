{-# OPTIONS --safe --without-K #-}
module KVisits.Four where

open import Data.Nat.Base using (ℕ; _≤_; _<_)
import Data.Nat.Properties as N
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import KVisits.Model
open import KVisits.Append using (extend)
open import KVisits.Compact using (Exact; compact; expand)
open import KVisits.Core using (core344)
open import KVisits.Obstruction using (endpoint-obstruction)

private
  weaken-last : ∀ {k m b} → m ≤ b → Feasible k (3 ∷ 4 ∷ 4 ∷ m ∷ []) →
                Feasible k (3 ∷ 4 ∷ 4 ∷ b ∷ [])
  weaken-last {k} {m} {b} le (w , good) = w , valid
    where
    valid : Legal k (3 ∷ 4 ∷ 4 ∷ b ∷ []) w
    valid here = good here
    valid (there here) = good (there here)
    valid (there (there here)) = good (there (there here))
    valid (there (there (there here))) s with good (there (there (there here))) s
    ... | inj₁ done = inj₁ done
    ... | inj₂ seen = inj₂ (N.≤-trans seen (extend w 3 s le))

four-task-cutoff : ∀ k → 2 ≤ k → ∀ m →
   (Exact k (3 ∷ 4 ∷ 4 ∷ m ∷ []) → boundary k < m) ×
   (boundary k < m → Exact k (3 ∷ 4 ∷ 4 ∷ m ∷ []))
four-task-cutoff k two m = necessary , sufficient
  where
  necessary : Exact k (3 ∷ 4 ∷ 4 ∷ m ∷ []) → boundary k < m
  necessary exact with boundary k N.<? m
  ... | yes lt = lt
  ... | no small = ⊥-elim (endpoint-obstruction k two (weaken-last (N.≮⇒≥ small) (expand exact)))

  sufficient : boundary k < m → Exact k (3 ∷ 4 ∷ 4 ∷ m ∷ [])
  sufficient lt with core344 {k} {m} two lt
  ... | w , valid , full = compact (w , valid)
