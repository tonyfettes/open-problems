{-# OPTIONS --safe --without-K #-}
module TwoVisits.Model where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product.Base using (_×_)

-- The two components denote the exact fraction sum(1/d). A positive
-- denominator for every task is part of Density≤1.
denominator : List ℕ → ℕ
denominator [] = 1
denominator (d ∷ ds) = d * denominator ds

numerator : List ℕ → ℕ
numerator [] = 0
numerator (d ∷ ds) = denominator ds + d * numerator ds

Density≤1 : List ℕ → Set
Density≤1 ds = All (0 <_) ds × (numerator ds ≤ denominator ds)

record Legal (d a b : ℕ) : Set where
  constructor visit
  field
    positive : 0 < a
    ordered  : a < b
    on-time  : a ≤ d
    in-time  : b ≤ a + d

-- Indexing by the input list assigns exactly one pair to each occurrence
-- of a deadline, including separate tasks with equal deadlines.
data Visits : List ℕ → List ℕ → Set where
  done : Visits [] []
  step : ∀ {d ds a b used} → Legal d a b → Visits ds used →
         Visits (d ∷ ds) (a ∷ b ∷ used)

days : ℕ → List ℕ
days zero = []
days (suc n) = suc n ∷ days n

record Schedule (ds : List ℕ) : Set where
  constructor schedule
  field
    used : List ℕ
    visits : Visits ds used
    calendar : used ↭ days (length ds + length ds)

DensityTheorem : Set
DensityTheorem = (ds : List ℕ) → Density≤1 ds → Schedule ds
