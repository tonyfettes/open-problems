{-# OPTIONS --safe --without-K #-}
module KVisits.TailDensity where

open import Data.Nat.Base using (ℕ; suc; zero; _+_; _*_; _≤_; _<_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AP
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no; toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import KVisits.Model
open import KVisits.Append using (shrink)
open import KVisits.Density
open import KVisits.Rationals
open import KVisits.Scale

private
  cross-left : ∀ m → 1 * ((7 * m) * (9 * m)) ≡ 63 * (m * m)
  cross-left = solve-∀
  cross-right : ∀ m → (1 * (9 * m) + 1 * (7 * m)) * (4 * m) ≡ (63 * (m * m)) + (m * m)
  cross-right = solve-∀

collision : ∀ m → (pos : 0 < m) → recip (4 * m) Q.< (recip (7 * m) Q.+ recip (9 * m))
collision m pos rewrite q+ 1 1 (pos* {7} (s≤s z≤n) pos) (pos* {9} (s≤s z≤n) pos) =
  q< {1} {4 * m} {1 * (9 * m) + 1 * (7 * m)} {(7 * m) * (9 * m)}
     (pos* {4} (s≤s z≤n) pos) (pos* (pos* {7} (s≤s z≤n) pos) (pos* {9} (s≤s z≤n) pos))
     (subst₂ _<_ (sym (cross-left m)) (sym (cross-right m)) (N.m<m+n _ (pos* pos pos)))

-- Once the first tail job has used at least 1/(7m), a second job of
-- period at most 9m would already violate the tail budget 1/b.
separate : ∀ {k e ds} (p : Scale k) → 0 < e → e ≤ 7 * Scale.m p →
           density (e ∷ ds) Q.≤ recip (boundary k) →
           ∀ {i d} → At ds i d → 0 < d → 9 * Scale.m p ≤ d
separate {k} {e} {ds} p ep short total {i} {d} at dp with 9 * Scale.m p N.≤? d
... | yes le = le
... | no low = ⊥-elim (P.<⇒≱ (collision m m-pos) back)
  where
  open Scale p
  back = P.≤-trans (P.+-mono-≤ (recip-mono ep short) (recip-mono dp (N.≰⇒≥ low)))
             (P.≤-trans (P.+-monoʳ-≤ (recip e) (member-cost at))
                (P.≤-trans total (recip-mono (pos* {4} (s≤s z≤n) m-pos) budget)))

-- If L+gap ≤ d and L ≤ 15*gap then d ≤ 16*(d-L).
shrink-factor : ∀ {L gap d} → L + gap ≤ d → L ≤ 15 * gap → d ≤ 16 * (d ∸ L)
shrink-factor {L} {gap} {d} space spare = subst (_≤ 16 * rem) finish
  (N.+-mono-≤ N.≤-refl (N.≤-trans spare (N.*-monoʳ-≤ 15 lower)))
  where
  rem = d ∸ L
  le = N.≤-trans (N.m≤m+n L gap) space
  finish = N.m∸n+n≡m le
  lower = N.m+n≤o⇒m≤o∸n gap L d (subst (_≤ d) (N.+-comm L gap) space)

inflated : ∀ {L} ds → (∀ {i d} → At ds i d → 0 < d ∸ L) →
           (∀ {i d} → At ds i d → d ≤ 16 * (d ∸ L)) →
           density (shrink L ds) Q.≤ (frac 16 1 Q.* density ds)
inflated [] pos bound = P.≤-reflexive (P.≃-sym (P.*-zeroʳ (frac 16 1)))
inflated {L} (d ∷ ds) pos bound = P.≤-trans
  (P.+-mono-≤ term (inflated {L} ds (λ at → pos (there at)) (λ at → bound (there at))))
  (P.≤-reflexive (P.≃-sym (P.*-distribˡ-+ (frac 16 1) (recip d) (density ds))))
  where
  dp : 0 < d
  dp = N.≤-trans (pos here) (N.m∸n≤m d L)
  scalar : frac 16 1 Q.* recip d ≡ frac 16 d
  scalar = trans (q* 16 1 {1} {d} (s≤s z≤n) dp) (cong (frac 16) (N.*-identityˡ d))
  term : recip (d ∸ L) Q.≤ (frac 16 1 Q.* recip d)
  term = subst (recip (d ∸ L) Q.≤_) (sym scalar)
     (q≤ {1} {d ∸ L} {16} {d} (pos here) dp (subst (_≤ 16 * (d ∸ L)) (sym (N.*-identityˡ d)) (bound here)))

all-at : ∀ {P : ℕ → Set} {ds} → (∀ {i d} → At ds i d → P d) → All.All P ds
all-at {ds = []} f = All.[]
all-at {ds = d ∷ ds} f = f here All.∷ all-at (λ at → f (there at))

shift-tail : ∀ {k L ds} (p : Scale k) → Pinwheel → density ds Q.≤ recip (boundary k) →
             L ≤ 15 * Scale.gap p → (∀ {i d} → At ds i d → L + Scale.gap p ≤ d) →
             Infinite (shrink L ds)
shift-tail {k} {L} {ds} p ext total spare spaces = Pinwheel.five-sixths ext (shrink L ds)
  (AP.map⁺ (all-at positive)) (P.≤-trans (inflated {L} ds positive (λ at → shrink-factor (spaces at) spare))
    (P.≤-trans (P.*-monoʳ-≤-nonNeg (frac 16 1) (P.≤-trans total (recip-mono (s≤s z≤n) (Scale.isolated p))))
               (toWitness {a? = (frac 16 1 Q.* recip 616) P.≤? frac 5 6} tt)))
  where
  positive : ∀ {i d} → At ds i d → 0 < d ∸ L
  positive {d = d} at = N.≤-trans (Scale.gap-pos p)
    (N.m+n≤o⇒m≤o∸n (Scale.gap p) L d (subst (_≤ d) (N.+-comm L (Scale.gap p)) (spaces at)))
