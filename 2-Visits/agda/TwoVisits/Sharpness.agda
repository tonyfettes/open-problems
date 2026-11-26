{-# OPTIONS --safe --without-K #-}

module TwoVisits.Sharpness where

open import TwoVisits.Model
open import TwoVisits.Density using (positive-product)
open import TwoVisits.Hall using (count≤; count-cons-yes; count-permutation)
open import TwoVisits.Calendar using (calendar-count)
open import Data.List.Base using (List; []; _∷_; length; replicate)
open import Data.List.Properties using (length-replicate)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; trans; subst)
open import Relation.Nullary using (¬_; yes; no)

private
  count-tail : ∀ u x xs → count≤ u xs ≤ count≤ u (x ∷ xs)
  count-tail u x xs with x ≤? u
  ... | yes _ = n≤1+n _
  ... | no  _ = ≤-refl

  -- Every task due by u contributes at least its first reserved visit.
  first-visits : ∀ {u ds used} → All (_≤ u) ds → Visits ds used → length ds ≤ count≤ u used
  first-visits All.[] done = z≤n
  first-visits {u} (du All.∷ bounded) (step {a = a} {b} {rest} v vs) =
    subst (_ ≤_) (sym (count-cons-yes (b ∷ rest) (≤-trans (Legal.on-time v) du)))
      (s≤s (≤-trans (first-visits bounded vs) (count-tail u b rest)))

  all-replicate : ∀ {P : ℕ → Set} {d} n → P d → All P (replicate n d)
  all-replicate zero p = All.[]
  all-replicate (suc n) p = p All.∷ all-replicate n p

-- d+1 tasks need first visits in only the first d days.
unavoidable-overload : ∀ d → ¬ Schedule (replicate (suc d) d)
unavoidable-overload d (schedule used v perm) = n≮n d (subst (_≤ d) len
  (subst (length ds ≤_)
    (trans (count-permutation d perm) (calendar-count (length ds + length ds) horizon))
    (first-visits (all-replicate (suc d) ≤-refl) v)))
  where
  ds = replicate (suc d) d
  len : length ds ≡ suc d
  len = length-replicate (suc d)
  horizon : d ≤ length ds + length ds
  horizon = subst (λ n → d ≤ n + n) (sym len) (≤-trans (n≤1+n d) (m≤m+n (suc d) (suc d)))

-- The reciprocal sum for m copies of d is exactly m/d, expressed
-- without division so that comparison is independent of normalization.
uniform-ratio : ∀ m d → let ds = replicate m d in d * numerator ds ≡ m * denominator ds
uniform-ratio zero d = *-zeroʳ d
uniform-ratio (suc m) d = trans (*-distribˡ-+ d b (d * a))
  (cong (d * b +_) (trans (cong (d *_) (uniform-ratio m d))
    (trans (sym (*-assoc d m b)) (trans (cong (_* b) (*-comm d m)) (*-assoc m d b)))))
  where a = numerator (replicate m d)
        b = denominator (replicate m d)

-- For every rational a/(b+1) above 1, find a positive-deadline instance
-- of density strictly above 1 and at most that rational, with no schedule.
sharp-threshold : ∀ a b → suc b < a → Σ (List ℕ) λ ds →
  All (0 <_) ds × (denominator ds < numerator ds) ×
  ((suc b) * numerator ds ≤ a * denominator ds) × ¬ Schedule ds
sharp-threshold a b larger = ds , positive ,
  *-cancelˡ-< d den (numerator ds) (subst (d * den <_) (sym ratio)
    (m<n+m (d * den) (positive-product positive))) ,
  subst (_≤ a * den) (sym ratio) (*-monoˡ-≤ den larger) , unavoidable-overload d
  where
  d = suc b
  ds = replicate (suc d) d
  den = denominator ds
  positive = all-replicate (suc d) (s≤s z≤n)
  ratio = uniform-ratio (suc d) d
