{-# OPTIONS --safe --without-K #-}
module KVisits.Density where

open import Data.Nat.Base as N using (ℕ; zero; suc; pred) renaming (_≤_ to _≤ₙ_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised.Base as Q using (ℚᵘ; mkℚᵘ; 0ℚᵘ; _+_; _≤_)
open import KVisits.Model using (Infinite)

frac : ℕ → ℕ → ℚᵘ
frac a d = mkℚᵘ (+ a) (pred d)

recip : ℕ → ℚᵘ
recip = frac 1

density : List ℕ → ℚᵘ
density [] = 0ℚᵘ
density (d ∷ ds) = recip d + density ds

data SortedFrom : ℕ → List ℕ → Set where
  nil : ∀ {a} → SortedFrom a []
  cons : ∀ {a d ds} → a ≤ₙ d → SortedFrom d ds → SortedFrom a (d ∷ ds)

record Pinwheel : Set where
  field
    five-sixths : ∀ ds → All (1 ≤ₙ_) ds → density ds ≤ frac 5 6 → Infinite ds
    seventeen-twentieths : ∀ ds → All (4 ≤ₙ_) ds →
                           density ds ≤ frac 17 20 → Infinite ds
