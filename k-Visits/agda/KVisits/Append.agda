{-# OPTIONS --safe --without-K #-}
module KVisits.Append where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _∸_; z≤n; s≤s)
open import Data.Nat.Properties as N using (≤-refl; ≤-trans; ≤-reflexive; _≤?_; m≤m+n; m≤n+m; +-mono-≤; +-suc; +-identityʳ)
open import Data.List.Base using ([]; _∷_; List; _++_; length; map)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import KVisits.Model

-- Days before L come from u. The next day is day zero of v.
splice : ℕ → Word → Word → Word
splice zero u v t = v t
splice (suc L) u v zero = u 0
splice (suc L) u v (suc t) = splice L (λ n → u (suc n)) v t

count-drop : ∀ w i s d → count (λ t → w (suc t)) i s d ≡ count w i (suc s) d
count-drop w i s zero = refl
count-drop w i s (suc d) = cong (hit i (w (suc s)) +_) (count-drop w i (suc s) d)

split-count : ∀ w i s a b → count w i s (a + b) ≡ count w i s a + count w i (s + a) b
split-count w i s zero b rewrite +-identityʳ s = refl
split-count w i s (suc a) b rewrite +-suc s a | split-count w i (suc s) a b =
  sym (N.+-assoc (hit i (w s)) _ _)

extend : ∀ w i s {a b} → a ≤ b → count w i s a ≤ count w i s b
extend w i s {zero} z≤n = z≤n
extend w i s {suc a} {suc b} (s≤s le) = +-mono-≤ ≤-refl (extend w i (suc s) le)

same-range : ∀ {u v : Word} L → (∀ t → t < L → u t ≡ v t) →
             ∀ i s d → s + d ≤ L → count u i s d ≡ count v i s d
same-range L eq i s zero le = refl
same-range {u} {v} L eq i s (suc d) le rewrite +-suc s d =
  cong₂ _+_ (cong (hit i) (eq s (≤-trans (s≤s (m≤m+n s d)) le)))
            (same-range L eq i (suc s) d le)

spliced : ∀ L u v t → t < L → splice L u v t ≡ u t
spliced (suc L) u v zero le = refl
spliced (suc L) u v (suc t) (s≤s le) = spliced L (λ n → u (suc n)) v t le

preserve : ∀ {k i d} L u v → Live k u i d → k ≤ count u i 0 L → Live k (splice L u v) i d
preserve {k} {i} {d} L u v legal full s with L ≤? s
... | yes le = inj₁ (≤-trans (subst (k ≤_) (sym (same-range L (spliced L u v) i 0 L ≤-refl)) full)
                              (extend (splice L u v) i 0 le))
... | no late with legal s
...   | inj₁ enough = inj₁ (subst (k ≤_) (sym (same-range L (spliced L u v) i 0 s (N.≰⇒≥ late))) enough)
...   | inj₂ seen with s + d ≤? L
...     | yes in-range = inj₂ (subst (1 ≤_) (sym (same-range L (spliced L u v) i s d in-range)) seen)
...     | no over with k ≤? count (splice L u v) i 0 s
...       | yes done = inj₁ done
...       | no unfinished = inj₂ (≤-trans positive (extend w i s len≤d))
  where
  w = splice L u v
  len = L ∸ s
  end : s + len ≡ L
  end = N.m+[n∸m]≡n (N.≰⇒≥ late)
  len≤d : len ≤ d
  len≤d = N.+-cancelˡ-≤ s len d (subst (_≤ s + d) (sym end) (N.≰⇒≥ over))
  complete : k ≤ count w i 0 L
  complete = subst (k ≤_) (sym (same-range L (spliced L u v) i 0 L ≤-refl)) full
  decomposition : count w i 0 L ≡ count w i 0 s + count w i s len
  decomposition = trans (cong (count w i 0) (sym end)) (split-count w i 0 s len)
  strict : count w i 0 s < count w i 0 s + count w i s len
  strict = ≤-trans (N.≰⇒> unfinished) (subst (k ≤_) decomposition complete)
  positive : 1 ≤ count w i s len
  positive = N.+-cancelˡ-< (count w i 0 s) 0 (count w i s len) (subst (_< count w i 0 s + count w i s len) (sym (+-identityʳ _)) strict)

shift-label : ∀ n i x → hit (n + i) (n + x) ≡ hit i x
shift-label zero i x = refl
shift-label (suc n) i x = shift-label n i x

shift-count : ∀ n w i s d → count (λ t → n + w t) (n + i) s d ≡ count w i s d
shift-count n w i s zero = refl
shift-count n w i s (suc d) = cong₂ _+_ (shift-label n i (w s)) (shift-count n w i (suc s) d)

delay : ∀ {k i d} L u v → Live k v i d → Live k (splice L u v) i (L + d)
delay zero u v legal = legal
delay {k} {i} {d} (suc L) u v legal zero with delay {k} {i} {d} L (λ t → u (suc t)) v legal 0
... | inj₁ enough = inj₁ enough
... | inj₂ seen = inj₂ (≤-trans (subst (1 ≤_) (count-drop w i 0 (L + d)) seen) (m≤n+m _ _))
  where w = splice (suc L) u v
delay {k} {i} {d} (suc L) u v legal (suc s) with delay {k} {i} {d} L (λ t → u (suc t)) v legal s
... | inj₁ enough = inj₁ (≤-trans (subst (k ≤_) (count-drop w i 0 s) enough) (m≤n+m _ _))
  where w = splice (suc L) u v
... | inj₂ seen = inj₂ (≤-trans (subst (1 ≤_) (count-drop w i s (L + d)) seen) (extend w i (suc s) (N.n≤1+n (L + d))))
  where w = splice (suc L) u v

locate : ∀ xs {ys i d} → At (xs ++ ys) i d → At xs i d ⊎ Σ ℕ (λ j → (i ≡ length xs + j) × At ys j d)
locate [] p = inj₂ (_ , refl , p)
locate (_ ∷ xs) here = inj₁ here
locate (_ ∷ xs) (there p) with locate xs p
... | inj₁ q = inj₁ (there q)
... | inj₂ (j , refl , q) = inj₂ (j , refl , q)

shrink : ℕ → List ℕ → List ℕ
shrink L = map (_∸ L)

shrink-at : ∀ L {ds i d} → At ds i d → At (shrink L ds) i (d ∸ L)
shrink-at L here = here
shrink-at L (there p) = there (shrink-at L p)

append : ∀ {k xs ys L} → Bounded k xs L →
         (∀ {i d} → At ys i d → L ≤ d) → Infinite (shrink L ys) → Feasible k (xs ++ ys)
append {k} {xs} {ys} {L} (u , before , full) long (v , windows) = w , proof
  where
  tail : Word
  tail t = length xs + v t
  w = splice L u tail
  proof : Legal k (xs ++ ys) w
  proof {i} {d} p with locate xs p
  ... | inj₁ q = preserve {k} {i} {d} L u tail (before q) (full q)
  ... | inj₂ (j , refl , q) = subst (Live k w (length xs + j)) (N.m+[n∸m]≡n (long q))
    (delay L u tail (λ s → inj₂ (subst (1 ≤_) (sym (shift-count (length xs) v j s (d ∸ L)))
                                  (windows (shrink-at L q) s))))
