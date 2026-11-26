{-# OPTIONS --safe --without-K #-}
module TwoVisits.HeavyBridge where

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; map; length; zipWith)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Binary.Permutation.Propositional as P using (_↭_; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺; All-resp-↭; ↭-length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import TwoVisits.Heavy using (countFrom)
open import TwoVisits.HeavyInput using (at)
open import TwoVisits.Sample using (sample; by; sample-count; map-sample)
open import TwoVisits.Thin using (rowsFrom; rows-length)
open import TwoVisits.Local using (occupancy)
open import TwoVisits.Hall using (count≤)

sample-suc : ∀ f i n → sample f (suc i) n ≡ sample (λ j → f (suc j)) i n
sample-suc f i zero = refl
sample-suc f i (suc n) = cong (_ ∷_) (sample-suc f (suc i) n)

sample-at : ∀ pad xs → sample (at pad xs) 0 (length xs) ≡ xs
sample-at pad [] = refl
sample-at pad (x ∷ xs) = cong (x ∷_) (trans (sample-suc (at pad (x ∷ xs)) 0 (length xs))
                                           (sample-at pad xs))

sample-list : ∀ pad xs {m} → length xs ≡ m → sample (at pad xs) 0 m ≡ xs
sample-list pad xs refl = sample-at pad xs

at-all : ∀ {P : ℕ → Set} pad {xs} → All P xs → ∀ j → j < length xs → P (at pad xs j)
at-all pad (x All.∷ xs) zero lt = x
at-all pad (x All.∷ xs) (suc j) (s≤s lt) = at-all pad xs j lt

rows-lower : ∀ h m → All (h ≤_) (rowsFrom h m)
rows-lower h zero = All.[]
rows-lower h (suc m) = n≤1+n h All.∷ All.map (≤-trans (n≤1+n h)) (rows-lower (suc h) m)

rows-upper : ∀ h m → All (_≤ h + m) (rowsFrom h m)
rows-upper h zero = All.[]
rows-upper h (suc m) rewrite +-suc h m = s≤s (m≤m+n h m) All.∷ rows-upper (suc h) m

rank : ℕ → List ℕ → ℕ → ℕ
rank h rs j = at 0 rs j ∸ h

perm-length : ∀ h {m rs} → rs ↭ rowsFrom h m → length rs ≡ m
perm-length h {m} p = trans (↭-length p) (rows-length h m)

rank-row : ∀ h {m rs} → rs ↭ rowsFrom h m → ∀ j → j < m → h + rank h rs j ≡ at 0 rs j
rank-row h {m} {rs} perm j lt = m+[n∸m]≡n (at-all 0
  (All-resp-↭ (↭-sym perm) (rows-lower h m)) j (subst (j <_) (sym (perm-length h perm)) lt))

rank-limit : ∀ h {m rs} → rs ↭ rowsFrom h m → ∀ j → j < m → rank h rs j ≤ m
rank-limit h {m} {rs} perm j lt = subst (_ ≤_) (m+n∸m≡n h m)
  (∸-monoˡ-≤ h (at-all 0 (All-resp-↭ (↭-sym perm) (rows-upper h m)) j
    (subst (j <_) (sym (perm-length h perm)) lt)))

block-ranks : ∀ h i m → map (_∸ h) (rowsFrom (h + i) m) ≡ sample suc i m
block-ranks h i zero = refl
block-ranks h i (suc m) = cong₂ _∷_
  (trans (cong (_∸ h) (sym (+-suc h i))) (m+n∸m≡n h (suc i)))
  (trans (cong (λ t → map (_∸ h) (rowsFrom t m)) (sym (+-suc h i)))
         (block-ranks h (suc i) m))

rank-permutation : ∀ h {m rs} → rs ↭ rowsFrom h m → sample (rank h rs) 0 m ↭ sample suc 0 m
rank-permutation h {m} {rs} perm = subst (λ l → l ↭ sample suc 0 m)
  (trans (cong (map (_∸ h)) (sym (sample-list 0 rs (perm-length h perm))))
         (map-sample (at 0 rs) (_∸ h) 0 m))
  (subst (map (_∸ h) rs ↭_)
    (trans (cong (λ t → map (_∸ h) (rowsFrom t m)) (sym (+-identityʳ h)))
           (block-ranks h 0 m))
    (map⁺ (_∸ h) perm))

sample-cong : ∀ f g i n → (∀ j → j < i + n → f j ≡ g j) → sample f i n ≡ sample g i n
sample-cong f g i zero eq = refl
sample-cong f g i (suc n) eq rewrite +-suc i n =
  cong₂ _∷_ (eq i (s≤s (m≤m+n i n))) (sample-cong f g (suc i) n eq)

zip-sample : ∀ f g i n → zipWith _+_ (sample f i n) (sample g i n) ≡ sample (λ j → f j + g j) i n
zip-sample f g i zero = refl
zip-sample f g i (suc n) = cong (_ ∷_) (zip-sample f g (suc i) n)

occupancy-sample : ∀ h {m} rs ds D → rs ↭ rowsFrom h m → length ds ≡ m → ∀ u →
  occupancy u rs ds ≡ countFrom (by (λ j → h + rank h rs j) u) 0 m +
                      countFrom (by (λ j → at 0 rs j + at D ds j) u) 0 m
occupancy-sample h {m} rs ds D perm len u =
  cong₂ _+_ (trans (cong (count≤ u) (trans (sym pr) (sample-cong p row 0 m
    (λ j lt → sym (rank-row h perm j lt))))) (sample-count row u 0 m))
  (trans (cong (count≤ u) (trans (cong₂ (zipWith _+_) (sym pr) (sym pd))
    (zip-sample p d 0 m))) (sample-count (λ j → p j + d j) u 0 m))
  where
  p = at 0 rs
  d = at D ds
  row = λ j → h + rank h rs j
  pr = sample-list 0 rs (perm-length h perm)
  pd = sample-list D ds len
