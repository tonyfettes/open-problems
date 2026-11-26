{-# OPTIONS --safe --without-K #-}
module TwoVisits.Canonical where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (_≤?_; ≤-trans; ≤-refl; ≤-pred; ≰⇒>; m≤n+m)
open import Data.List.Base using (List; []; _∷_; length; _++_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_; prep; refl; trans; swap)
open import Relation.Nullary using (yes; no)
open import TwoVisits.Density using (Weights; empty; add; capacity-count)
open import TwoVisits.Model using (days)

-- Scan dates from right to left. At a gap even the longest remaining job
-- has a deadline below the date skipped. Each occurrence names one task.
data Layout : ℕ → List ℕ → Set where
  end : Layout 0 []
  gap : ∀ {t ds} → All (_≤ t) ds → Layout t ds → Layout (suc t) ds
  row : ∀ {t d ds} → suc t ≤ d → Layout t ds → Layout (suc t) (d ∷ ds)

place : ∀ {s ds w} (t : ℕ) → Weights (suc s) ds w → w ≤ suc s →
        AllPairs (λ d e → e ≤ d) ds → length ds ≤ t → Layout t ds
place zero empty fits [] room = end
place (suc t) empty fits [] room = gap [] (place t empty fits [] z≤n)
place (suc t) (add {d = d} {w = w} eq tail) fits
      (smaller ∷ ordered) room with suc t ≤? d
... | yes legal = row legal (place t tail (≤-trans (m≤n+m _ w) fits) ordered (≤-pred room))
... | no late = gap (All.map (λ le → ≤-trans le d≤t) bounded)
                    (place t (add eq tail) fits (smaller ∷ ordered)
                      (≤-trans (capacity-count (add eq tail) fits bounded) d≤t))
  where
  bounded = ≤-refl ∷ smaller
  d≤t = ≤-pred (≰⇒> late)

anchors : ∀ {t ds} → Layout t ds → List ℕ
anchors end = []
anchors (gap _ rest) = anchors rest
anchors (row {t} _ rest) = suc t ∷ anchors rest

slots : ∀ {t ds} → Layout t ds → List ℕ
slots end = []
slots (gap {t} _ rest) = suc t ∷ slots rest
slots (row _ rest) = slots rest

-- Bring a middle element to the front of a list.
bring : ∀ x (xs ys : List ℕ) → xs ++ (x ∷ ys) ↭ x ∷ (xs ++ ys)
bring x [] ys = refl
bring x (y ∷ xs) ys = trans (prep y (bring x xs ys)) (swap y x refl)

partition : ∀ {t ds} (l : Layout t ds) → anchors l ++ slots l ↭ days t
partition end = refl
partition (row {t} legal l) = prep (suc t) (partition l)
partition (gap {t} bounded l) = trans (bring (suc t) (anchors l) (slots l))
                                     (prep (suc t) (partition l))
