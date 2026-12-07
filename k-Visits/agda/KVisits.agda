{-# OPTIONS --safe --without-K #-}
module KVisits where

open import Data.Nat.Base using (ℕ; _≤_; _<_)
open import Data.List.Base using (List)
import Data.List.Relation.Unary.All as A
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open Perm using (_↭_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Data.Unit.Base using (tt)
import Data.Nat.Properties as N
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import KVisits.Model public using (boundary)
open import KVisits.Model using (Feasible)
open import KVisits.Density public using (Pinwheel; density; frac)
open import KVisits.Compact public using (Exact; compact; expand)
open import KVisits.Tail public using (bad; bad-cost; threshold)
open import KVisits.Threshold using (below; classification)
open import KVisits.Obstruction using (endpoint-obstruction)
open import KVisits.Order using (transport)
open import KVisits.IsolationRadius public using
  (OutsideTwo; isolation-bound; isolation-at-radius; isolation-above-radius)
open import KVisits.Four public using (four-task-cutoff)
open import KVisits.AllK public using (lower; below-lower; through-small-lower; at-or-above-upper)
open import KVisits.Limit public using (scaled; squeeze; half-limit)

-- q is a uniform guarantee for all positive integer deadline lists.
Guarantee : ℕ → Q.ℚᵘ → Set
Guarantee k q = ∀ ds → A.All (1 ≤_) ds → density ds Q.≤ q → Exact k ds

private
  refutes : ∀ {k q} → Guarantee k q →
            Σ (List ℕ) (λ ds → A.All (1 ≤_) ds × (density ds Q.≤ q) × ¬ Exact k ds) → ⊥
  refutes guarantee (ds , pos , fit , impossible) = impossible (guarantee ds pos fit)

below-threshold : Pinwheel → ∀ k → 94 ≤ k → ∀ ds → A.All (1 ≤_) ds →
                  density ds Q.< threshold k → Exact k ds
below-threshold pw k big ds pos lt = compact (below pw k big ds pos lt)

-- Both directions characterize the supremum, including its excluded endpoint.
sharp-threshold : Pinwheel → ∀ k → 94 ≤ k → ∀ q →
                  (Guarantee k q → q Q.< threshold k) × (q Q.< threshold k → Guarantee k q)
sharp-threshold pw k big q = necessary , sufficient
  where
  necessary : Guarantee k q → q Q.< threshold k
  necessary guarantee = P.≰⇒> (λ le → refutes {k} {q} guarantee
    (at-or-above-upper k (N.≤-trans (N.≤ᵇ⇒≤ 2 94 tt) big) q le))

  sufficient : q Q.< threshold k → Guarantee k q
  sufficient lt ds pos le = below-threshold pw k big ds pos (P.≤-<-trans le lt)

-- Up to task permutation there is exactly one obstruction at the endpoint.
unique-obstruction : Pinwheel → ∀ k → 94 ≤ k → ∀ ds → A.All (1 ≤_) ds →
                     density ds Q.≤ threshold k →
                     ((¬ Exact k ds) → ds ↭ bad k) × (ds ↭ bad k → ¬ Exact k ds)
unique-obstruction pw k big ds pos fit = only , excluded
  where
  only : ¬ Exact k ds → ds ↭ bad k
  only impossible = select (classification pw k big ds pos fit)
    where
    select : Feasible k ds ⊎ (ds ↭ bad k) → ds ↭ bad k
    select (inj₁ ok) = ⊥-elim (impossible (compact ok))
    select (inj₂ perm) = perm
  excluded : ds ↭ bad k → ¬ Exact k ds
  excluded p ex = endpoint-obstruction k (N.≤-trans (N.≤ᵇ⇒≤ 2 94 tt) big)
                      (transport p (expand ex))
