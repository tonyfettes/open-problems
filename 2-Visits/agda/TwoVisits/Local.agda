{-# OPTIONS --safe --without-K #-}
module TwoVisits.Local where

open import Data.List.Base using (List; length; zipWith)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_; _<_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product.Base using (Σ; _×_)
open import TwoVisits.Density using (Weights)
open import TwoVisits.Thin using (rowsFrom)
open import TwoVisits.Hall using (count≤)

occupancy : ℕ → List ℕ → List ℕ → ℕ
occupancy u rows ds = count≤ u rows + count≤ u (zipWith _+_ rows ds)

LargeBlockTheorem : Set
LargeBlockTheorem = ∀ {q w} h ds → let s = suc q; m = length ds in
  Weights s ds w → w ≤ s → AllPairs _≤_ ds → All (_≤ h + m) ds →
  Pointwise _≤_ (rowsFrom h m) ds → h < m →
  Σ (List ℕ) (λ rs → rs ↭ rowsFrom h m × Pointwise _≤_ rs ds ×
                      (∀ u → occupancy u rs ds * s < w * u + s))
