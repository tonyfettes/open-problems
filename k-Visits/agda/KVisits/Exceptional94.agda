{-# OPTIONS --safe --without-K #-}
module KVisits.Exceptional94 where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; _++_)
import Data.List.Relation.Unary.All.Properties as AP
open import Data.Product.Base using (_,_; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import Relation.Binary.PropositionalEquality using (subst)
open import KVisits.Model
open import KVisits.Density
open import KVisits.Rationals using (member-cost; recip-mono; cancel)
open import KVisits.Template using (Pattern; cycle; word; allPhases)
open import KVisits.Compact using (Exact; compact; expand)
open import KVisits.CoreWords using (stream; finished)
open import KVisits.Append using (append; shrink)
open import KVisits.TailDensity using (all-at; inflated; shrink-factor)
open import KVisits.Tail using (threshold; density-++; inverse-order; tail-start; nonempty-positive)

prefix3479 : List ℕ
prefix3479 = 3 ∷ 4 ∷ 7 ∷ 9 ∷ []

private
  -- ABDABC, with task identifiers starting at zero.
  frame : Pattern
  frame = cycle 0 (1 ∷ 3 ∷ 0 ∷ 1 ∷ 2 ∷ [])

  windows : ∀ {i d} → At prefix3479 i d → ∀ s → 1 ≤ count (word frame) i s d
  windows here = allPhases frame 0 3 1 tt
  windows (there here) = allPhases frame 1 4 1 tt
  windows (there (there here)) = allPhases frame 2 7 1 tt
  windows (there (there (there here))) = allPhases frame 3 9 1 tt
  windows (there (there (there (there ()))))

prefix-infinite : Infinite prefix3479
prefix-infinite = word frame , windows

private
  packed : ∀ k → Bounded k prefix3479 (k * 4)
  packed k = stream (Exact.word ex) , legal , full
    where
    ex = compact {k} {prefix3479} (truncate prefix-infinite)
    legal = proj₂ (expand ex)
    full : ∀ {i d} → At prefix3479 i d → k ≤ count (stream (Exact.word ex)) i 0 (k * 4)
    full {i} at = subst (λ n → k ≤ count (stream (Exact.word ex)) i 0 n)
                        (Exact.size ex) (finished (Exact.gaps ex at))

  boundary-mono : ∀ {j k} → j ≤ k → boundary j ≤ boundary k
  boundary-mono z≤n = z≤n
  boundary-mono {1} {1} _ = N.≤-refl
  boundary-mono {1} {suc (suc k)} _ = s≤s z≤n
  boundary-mono (s≤s (s≤s le)) = N.+-monoʳ-≤ 4 (boundary-mono le)

  threshold-mono : ∀ {j k} → 1 ≤ boundary j → j ≤ k → threshold k Q.≤ threshold j
  threshold-mono pos le = P.+-monoʳ-≤ (frac 5 6) (recip-mono pos (boundary-mono le))

  -- 1/600 is a convenient upper bound on the exact remaining budget 4/2961.
  tail-budget : ∀ {k} → 94 ≤ k → ∀ ts →
    density (prefix3479 ++ ts) Q.≤ threshold k → density ts Q.≤ recip 600
  tail-budget big ts fit = cancel {density prefix3479}
    (P.≤-trans (P.≤-respˡ-≃ (density-++ prefix3479 ts) fit)
      (P.≤-trans (threshold-mono {94} (s≤s z≤n) big)
        (P.≤ᵇ⇒≤ {p = threshold 94} {q = density prefix3479 Q.+ recip 600} tt)))

-- For a nonempty tail the density of the core alone forces k below 126.
-- Its compact calendar then consumes at most 504 days, leaving at least
-- 96 days in every tail deadline. The factor-16 shrinking lemma suffices.
exceptional-tail : Pinwheel → ∀ k → 94 ≤ k → ∀ ts → SortedFrom 9 ts →
  density (prefix3479 ++ ts) Q.≤ threshold k → Feasible k (prefix3479 ++ ts)
exceptional-tail pw k big [] order fit = truncate prefix-infinite
exceptional-tail pw k big ts@(e ∷ es) order fit with N.≤-total 126 k
... | inj₁ large = ⊥-elim (P.<⇒≱ above
      (P.≤-trans (P.≤-respˡ-≃ (density-++ prefix3479 ts) fit)
        (P.≤-trans (threshold-mono {126} (s≤s z≤n) large)
          (P.≤ᵇ⇒≤ {p = threshold 126} {q = density prefix3479} tt))))
  where
  above : density prefix3479 Q.< density prefix3479 Q.+ density ts
  above = P.<-respˡ-≃ (P.+-identityʳ _) (P.+-monoʳ-< (density prefix3479) (nonempty-positive e es))
... | inj₂ small = append {xs = prefix3479} {ys = ts} (packed k) long
    (Pinwheel.five-sixths pw (shrink L ts) (AP.map⁺ (all-at positive)) reduced-fit)
  where
  L = k * 4
  length-bound : L ≤ 504
  length-bound = N.*-monoˡ-≤ 4 small

  cap = tail-budget big ts fit
  space : ∀ {i d} → At ts i d → L + 96 ≤ d
  space at = N.≤-trans (N.+-monoˡ-≤ 96 length-bound)
    (inverse-order (N.≤-trans (s≤s z≤n) (tail-start order at)) (s≤s z≤n)
                   (P.≤-trans (member-cost at) cap))
  long : ∀ {i d} → At ts i d → L ≤ d
  long at = N.≤-trans (N.m≤m+n L 96) (space at)
  positive : ∀ {i d} → At ts i d → 0 < d ∸ L
  positive {d = d} at = N.≤-trans (s≤s z≤n)
    (N.m+n≤o⇒m≤o∸n 96 L d (subst (_≤ d) (N.+-comm L 96) (space at)))
  reduced-fit : density (shrink L ts) Q.≤ frac 5 6
  reduced-fit = P.≤-trans (inflated {L} ts positive
      (λ at → shrink-factor {gap = 96} (space at) (N.≤-trans length-bound (N.≤ᵇ⇒≤ 504 (15 * 96) tt))))
    (P.≤-trans (P.*-monoʳ-≤-nonNeg (frac 16 1) cap)
      (P.≤ᵇ⇒≤ {p = frac 16 1 Q.* recip 600} {q = frac 5 6} tt))
