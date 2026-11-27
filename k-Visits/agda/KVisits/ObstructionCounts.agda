{-# OPTIONS --safe --without-K #-}
module KVisits.ObstructionCounts where

open import KVisits.Model
open import Data.Nat.Base
open import Data.Nat.Properties
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (interchange)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality

four-sums : ∀ a b c d x y z t →
  (a + x) + (b + y) + (c + z) + (d + t) ≡
  (a + b + c + d) + (x + y + z + t)
four-sums a b c d x y z t rewrite interchange a x b y | interchange (a + b) (x + y) c z =
  interchange (a + b + c) (x + y + z) d t

unit : ∀ i → hit 0 i + hit 1 i + hit 2 i + hit 3 i ≤ 1
unit zero = ≤-refl
unit (suc zero) = ≤-refl
unit (suc (suc zero)) = ≤-refl
unit (suc (suc (suc zero))) = ≤-refl
unit (suc (suc (suc (suc n)))) = z≤n

capacity : ∀ w s n →
  count w 0 s n + count w 1 s n + count w 2 s n + count w 3 s n ≤ n
capacity w s zero = z≤n
capacity w s (suc n) rewrite four-sums
  (hit 0 (w s)) (hit 1 (w s)) (hit 2 (w s)) (hit 3 (w s))
  (count w 0 (suc s) n) (count w 1 (suc s) n)
  (count w 2 (suc s) n) (count w 3 (suc s) n) =
  +-mono-≤ (unit (w s)) (capacity w (suc s) n)

within : ∀ {a b c d} w s n → a ≤ count w 0 s n → b ≤ count w 1 s n →
  c ≤ count w 2 s n → d ≤ count w 3 s n → a + b + c + d ≤ n
within w s n pa pb pc pd =
  ≤-trans (+-mono-≤ (+-mono-≤ (+-mono-≤ pa pb) pc) pd) (capacity w s n)

split : ∀ w i s m n → count w i s (m + n) ≡
  count w i s m + count w i (m + s) n
split w i s zero n = refl
split w i s (suc m) n
  rewrite split w i (suc s) m n | +-suc m s =
    sym (+-assoc (hit i (w s)) (count w i (suc s) m) _)

mono : ∀ w i s {m n} → m ≤ n → count w i s m ≤ count w i s n
mono w i s z≤n = z≤n
mono w i s (s≤s p) = +-mono-≤ ≤-refl (mono w i (suc s) p)

prefix : ∀ w i s n → count w i 0 (s + n) ≡ count w i 0 s + count w i s n
prefix w i s n rewrite split w i 0 s n | +-identityʳ s = refl

one-step : ∀ {k w i d s c} → Live k w i d → suc c ≤ k → c ≤ count w i 0 s →
  suc c ≤ count w i 0 (s + d)
one-step {k} {w} {i} {d} {s} {c} live next before with live s
... | inj₁ done = ≤-trans next (≤-trans done (mono w i 0 (m≤m+n s d)))
... | inj₂ seen rewrite prefix w i s d =
  subst (_≤ (count w i 0 s + count w i s d)) (trans (+-suc c 0) (cong suc (+-identityʳ c))) (+-mono-≤ before seen)

-- Add one visit per block of width q. Once a job is complete the required
-- lower bound follows from the quota instead of from a further visit.
grow : ∀ {k w i d} → Live k w i d → ∀ q → d ≤ q → ∀ c s n →
  n + c ≤ k → c ≤ count w i 0 s → n + c ≤ count w i 0 (n * q + s)
grow live q fits c s zero enough before = before
grow {k} {w} {i} {d} live q fits c s (suc n) enough before = finish
  where
  base = n * q + s
  prior : n + c ≤ count w i 0 base
  prior = grow {k} {w} {i} {d} live q fits c s n (≤-trans (n≤1+n _) enough) before
  next = one-step {k} {w} {i} {d} {base} {n + c} live enough prior
  shifted : base + q ≡ q + n * q + s
  shifted = trans (+-comm base q) (sym (+-assoc q (n * q) s))
  finish = ≤-trans next (mono w i 0
    (≤-trans (+-monoʳ-≤ base fits) (≤-reflexive shifted)))

-- When the job is unfinished through H, disjoint full deadline windows
-- anywhere in the prefix each contribute a distinct visit.
blocks : ∀ {w i H} q →
  (∀ at → at ≤ H → 1 ≤ count w i at q) →
  ∀ s n → n * q + s ≤ H → n ≤ count w i s (n * q)
blocks q fresh s zero bounds = z≤n
blocks {w} {i} {H} q fresh s (suc n) bounds
  rewrite split w i s q (n * q) =
  +-mono-≤ (fresh s (≤-trans (m≤n+m s _) bounds))
    (blocks {w} {i} {H} q fresh (q + s) n tail)
  where
  swap : n * q + (q + s) ≡ (q + n * q) + s
  swap = trans (sym (+-assoc (n * q) q s)) (cong (_+ s) (+-comm (n * q) q))
  tail = ≤-trans (≤-reflexive swap) bounds

not-done-window : ∀ {k w i d H} → Live k w i d → ¬ (k ≤ count w i 0 H) →
  ∀ t → t ≤ H → 1 ≤ count w i t d
not-done-window {w = w} {i = i} live unfinished t t≤H with live t
... | inj₁ done = ⊥-elim (unfinished (≤-trans done (mono w i 0 t≤H)))
... | inj₂ visit = visit

locate : ∀ w s n → 1 ≤ count w 3 s n →
  Σ ℕ λ t → (s ≤ t) × (t < n + s) × (w t ≡ 3)
locate w s (suc n) visit with w s ≟ 3
... | yes blue = s , ≤-refl , s≤s (m≤n+m s n) , blue
... | no other = later (locate w (suc s) n (rest (w s) other visit))
  where
  rest : ∀ a → ¬ (a ≡ 3) → 1 ≤ hit 3 a + count w 3 (suc s) n → 1 ≤ count w 3 (suc s) n
  rest 0 _ z = z
  rest 1 _ z = z
  rest 2 _ z = z
  rest 3 bad _ = ⊥-elim (bad refl)
  rest (suc (suc (suc (suc j)))) _ z = z
  later : (Σ ℕ λ t → (suc s ≤ t) × (t < n + suc s) × (w t ≡ 3)) →
    Σ ℕ λ t → (s ≤ t) × (t < suc (n + s)) × (w t ≡ 3)
  later (t , lo , hi , blue) = t , ≤-trans (n≤1+n s) lo ,
    subst (t <_) (+-suc n s) hi , blue

zero-prefix : ∀ w i s n → count w i 0 s ≡ 0 → count w i 0 (s + n) ≡ count w i s n
zero-prefix w i s n z rewrite prefix w i s n | z = refl
