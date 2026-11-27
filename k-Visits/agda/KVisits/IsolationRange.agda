{-# OPTIONS --safe --without-K #-}
module KVisits.IsolationRange where

open import KVisits.IsolationRules
open import KVisits.IsolationBudget using (append-density; limit)
open import KVisits.Density
open import KVisits.Rationals using (member-cost; recip-mono)
open import KVisits.Model using (here)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ; suc; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Properties using (_≤?_)
open import Data.Rational.Unnormalised.Base as Q using ()
import Data.Rational.Unnormalised.Properties as QP
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (subst)

-- A single density comparison excludes a whole interval of next deadlines.
skip : ∀ ds lo end → 1 ≤ lo → limit Q.< density ds Q.+ recip end →
       Branch ds (suc end) → Branch ds lo
skip ds lo end lp over next [] nil = next [] nil
skip ds lo end lp over next (e ∷ es) (cons le ord) with suc end ≤? e
... | yes ge = next (e ∷ es) (cons ge ord)
... | no low = λ fit _ → ⊥-elim (QP.<⇒≱ over (QP.≤-trans costs
    (subst (Q._≤ limit) (append-density ds (e ∷ es)) fit)))
  where
  amount : recip end Q.≤ density (e ∷ es)
  amount = QP.≤-trans (recip-mono (N.≤-trans lp le) (N.≤-pred (N.≰⇒> low))) (member-cost {ds = e ∷ es} {i = 0} {d = e} here)
  costs = QP.+-monoʳ-≤ (density ds) amount
