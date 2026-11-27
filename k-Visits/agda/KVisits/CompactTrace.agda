{-# OPTIONS --safe --without-K #-}
module KVisits.CompactTrace where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s; pred)
open import Data.Nat.Properties as N using (≤-refl; ≤-trans; ≤-reflexive; +-suc; +-mono-≤; m≤m+n; m≤n+m)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; sum)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
open import KVisits.Model
open import KVisits.CoreWords using (Visits; retired; served; later)
open import KVisits.Append using (count-drop; split-count; extend)

-- Every disjoint block of d days contributes one more visit until retirement.
blocks : ∀ {k w i d} → Live k w i d → ∀ j → j ≤ k → j ≤ count w i 0 (j * d)
blocks legal zero j≤k = z≤n
blocks {k} {w} {i} {d} legal (suc j) sj≤k with legal (j * d)
... | inj₁ full = ≤-trans sj≤k (≤-trans full (extend w i 0 (m≤n+m (j * d) d)))
... | inj₂ found = subst (suc j ≤_) (sym split)
  (subst (_≤ count w i 0 (j * d) + count w i (j * d) d) (trans (+-suc j 0) (cong suc (N.+-identityʳ j))) (+-mono-≤ (blocks {d = d} legal j (≤-trans (N.n≤1+n j) sj≤k)) found))
  where
  split : count w i 0 (d + j * d) ≡ count w i 0 (j * d) + count w i (j * d) d
  split rewrite N.+-comm d (j * d) = split-count w i 0 (j * d) d

at≤sum : ∀ {ds i d} → At ds i d → d ≤ sum ds
at≤sum here = m≤m+n _ _
at≤sum (there p) = ≤-trans (at≤sum p) (m≤n+m _ _)

horizon : ∀ {ds k} w → Legal k ds w → ∀ {i d} → At ds i d → k ≤ count w i 0 (k * sum ds)
horizon {ds} {k} w legal {i} p =
  ≤-trans (blocks (legal p) k ≤-refl) (extend w i 0 (N.*-monoʳ-≤ k (at≤sum p)))

drop : Word → Word
drop w s = w (suc s)

prefix : ℕ → Word → List ℕ
prefix zero w = []
prefix (suc T) w = w 0 ∷ prefix T (drop w)

tail-live : ∀ {w i d k h} → hit i (w 0) ≡ h →
            Live (h + k) w i d → Live k (drop w) i d
tail-live {w} {i} {d} {k} {h} eq legal s with legal (suc s)
... | inj₁ full rewrite eq = inj₁ (subst (k ≤_) (sym (count-drop w i 0 s))
                                 (N.+-cancelˡ-≤ h k (count w i 1 s) full))
... | inj₂ seen = inj₂ (subst (1 ≤_) (sym (count-drop w i s d)) seen)

first-window : ∀ {n w i d} → Live (suc n) w i d → 1 ≤ count w i 0 d
first-window live with live 0
... | inj₁ ()
... | inj₂ seen = seen

-- r is the time still available until the first visit. Its sum with the
-- incoming age is at most d; after a hit the full deadline becomes available.
trace : ∀ T {w i d n a r} → Live n w i d → n ≤ count w i 0 T →
        a + r ≤ d → (∀ {m} → n ≡ suc m → 1 ≤ count w i 0 r) →
        Visits i d n a (prefix T w)
trace T {n = zero} legal enough slack first = retired
trace zero {n = suc n} legal () slack first
trace (suc T) {n = suc n} {r = zero} legal enough slack first with first refl
... | ()
trace (suc T) {w} {i} {d} {suc n} {a} {suc r} legal enough slack first
  with i Data.Nat.Base.≡ᵇ w 0 in same
... | true = served (cong (λ b → Data.Bool.Base.if b then 1 else 0) same) due
   (trace T {w = drop w} {r = d} after tail-full ≤-refl
      (λ { refl → first-window {d = d} after }))
  where
  hit-one : hit i (w 0) ≡ 1
  hit-one = cong (λ b → Data.Bool.Base.if b then 1 else 0) same
  due : suc a ≤ d
  due = ≤-trans (s≤s (m≤m+n a r)) (subst (_≤ d) (+-suc a r) slack)
  after : Live n (drop w) i d
  after = tail-live {w = w} {d = d} {h = 1} hit-one legal
  tail-full : n ≤ count (drop w) i 0 T
  tail-full = subst (n ≤_) (sym (count-drop w i 0 T)) (N.≤-pred enough)
... | false = later hit-zero (trace T {w = drop w} {r = r} after tail-full slack′ (λ _ → seen))
  where
  hit-zero : hit i (w 0) ≡ 0
  hit-zero = cong (λ b → Data.Bool.Base.if b then 1 else 0) same
  after : Live (suc n) (drop w) i d
  after = tail-live {w = w} {d = d} {h = 0} hit-zero legal
  tail-full : suc n ≤ count (drop w) i 0 T
  tail-full = subst (suc n ≤_) (sym (count-drop w i 0 T)) enough
  slack′ : suc a + r ≤ d
  slack′ = subst (_≤ d) (+-suc a r) slack
  seen : 1 ≤ count (drop w) i 0 r
  seen = subst (1 ≤_) (sym (count-drop w i 0 r)) (first refl)

full-trace : ∀ {ds k} w → Legal k ds w → ∀ {i d} → At ds i d →
             Visits i d k 0 (prefix (k * sum ds) w)
full-trace {ds} {k} w legal {i} {d} p = trace (k * sum ds) {w = w} {r = d}
   (legal p) (horizon w legal p) ≤-refl (λ { refl → first-window {d = d} (legal p) })
