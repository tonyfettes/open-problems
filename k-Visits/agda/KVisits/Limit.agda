{-# OPTIONS --safe --without-K #-}
module KVisits.Limit where

open import Data.Nat.Base using (ℕ; suc; zero; _+_; _*_; _≤_; _<_; _⊔_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong₂; trans; subst₂)
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import KVisits.Model using (boundary)
open import KVisits.Density using (frac; recip)
open import KVisits.Rationals using (q≤; q<; q+; q*; pos*; recip-mono)
open import KVisits.Tail using (threshold)
open import KVisits.Core public using (boundary-even; boundary-odd)

-- Thus at an even k=2m the denominator is 4m; at an odd k=2m+1
-- it is 4m+1. These elementary bounds avoid division and monus.
bounds : ∀ k → boundary k ≤ k * 2 × k * 2 ≤ suc (boundary k) × k ≤ boundary k
bounds zero = z≤n , z≤n , z≤n
bounds (suc zero) = s≤s z≤n , N.≤-refl , N.≤-refl
bounds (suc (suc k)) with bounds k
... | b≤2k , 2k≤b+1 , k≤b = s≤s (s≤s (s≤s (s≤s b≤2k))) ,
   s≤s (s≤s (s≤s (s≤s 2k≤b+1))) ,
   s≤s (s≤s (N.≤-trans k≤b (N.m≤n+m (boundary k) 2)))

scaled : ℕ → Q.ℚᵘ
scaled k = frac k 1 Q.* (threshold k Q.- frac 5 6)

private
  subtract-base : ∀ x y → (x Q.+ y) Q.- x Q.≃ y
  subtract-base x y = P.≃-trans (P.+-congˡ (Q.- x) (P.+-comm x y))
    (P.≃-trans (P.+-assoc y x (Q.- x))
      (P.≃-trans (P.+-congʳ y (P.+-inverseʳ x)) (P.+-identityʳ y)))

  scaled-ratio : ∀ k → 0 < boundary k → scaled k Q.≃ frac k (boundary k)
  scaled-ratio k pos = P.≃-trans (P.*-congˡ {frac k 1} (subtract-base (frac 5 6) (recip b)))
    (P.≃-reflexive (trans (q* k 1 {1} {b} (s≤s z≤n) pos)
                    (cong₂ frac (N.*-identityʳ k) (N.*-identityˡ b))))
    where b = boundary k

  rearrange : ∀ k b → k * (2 * b) ≡ (k * 2) * b
  rearrange = solve-∀
  product : ∀ b → (1 * b + 1 * 2) * b ≡ suc b * b + b
  product = solve-∀

-- The upper endpoint is strict for both parities.
squeeze : ∀ k → 0 < k →
  frac 1 2 Q.≤ scaled k × scaled k Q.< (frac 1 2 Q.+ recip (boundary k))
squeeze k positive with bounds k
... | lower , upper , size = P.≤-respʳ-≃ (P.≃-sym rep) lo , P.<-respˡ-≃ (P.≃-sym rep) hi
  where
  b = boundary k
  bp = N.≤-trans positive size
  rep = scaled-ratio k bp
  lo : frac 1 2 Q.≤ frac k b
  lo = q≤ {1} {2} {k} {b} (s≤s z≤n) bp
          (subst₂ _≤_ (sym (N.*-identityˡ b)) refl lower)
  hi : frac k b Q.< (frac 1 2 Q.+ recip b)
  hi rewrite q+ 1 1 {2} {b} (s≤s z≤n) bp =
    q< {k} {b} {1 * b + 1 * 2} {2 * b} bp (pos* {2} {b} (s≤s z≤n) bp)
       (subst₂ _<_ (sym (rearrange k b)) (sym (product b))
          (N.≤-<-trans (N.*-monoˡ-≤ b upper) (N.m<m+n (suc b * b) bp)))

-- For each tolerance 1/n, max(308,n) is an explicit modulus. The two
-- inequalities express absolute error < 1/n because the error is nonnegative.
half-limit : ∀ n → 0 < n → ∀ k → (308 ⊔ n) ≤ k →
             frac 1 2 Q.≤ scaled k × scaled k Q.< (frac 1 2 Q.+ recip n)
half-limit n npos k large = proj₁ pinched , P.<-≤-trans (proj₂ pinched) wider
  where
  n≤k : n ≤ k
  n≤k = N.≤-trans (N.m≤n⊔m 308 n) large
  kpos : 0 < k
  kpos = N.≤-trans npos n≤k
  k≤b : k ≤ boundary k
  k≤b = proj₂ (proj₂ (bounds k))
  pinched : frac 1 2 Q.≤ scaled k × scaled k Q.< (frac 1 2 Q.+ recip (boundary k))
  pinched = squeeze k kpos
  wider : (frac 1 2 Q.+ recip (boundary k)) Q.≤ (frac 1 2 Q.+ recip n)
  wider = P.+-monoʳ-≤ (frac 1 2) (recip-mono {n} {boundary k} npos (N.≤-trans n≤k k≤b))
