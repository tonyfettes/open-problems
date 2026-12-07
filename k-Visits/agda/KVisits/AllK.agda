{-# OPTIONS --safe --without-K #-}
module KVisits.AllK where

open import Data.Nat.Base using (ℕ; _≤_; _<_; _⊔_; s≤s; suc; z≤n)
import Data.Nat.Properties as N
open import Data.Unit.Base using (tt)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.List.Base using (List)
import Data.List.Relation.Unary.All as A
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂; map₁)
open import Relation.Nullary.Negation using (¬_)
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import KVisits.Model using (Feasible; boundary)
open import KVisits.Density using (Pinwheel; density; frac; recip)
open import KVisits.Rationals using (recip-mono)
open import KVisits.Tail using (bad; bad-cost; threshold; plus-one; forget; triple)
open import KVisits.Order using (transport)
open import KVisits.Compact using (Exact; compact; expand)
open import KVisits.Threshold using (below; classification)
open import KVisits.Obstruction using (endpoint-obstruction)

lower : ℕ → Q.ℚᵘ
lower k = frac 5 6 Q.+ recip (188 ⊔ boundary k)

private
  boundary-positive : ∀ k → 2 ≤ k → 1 ≤ boundary k
  boundary-positive 1 (s≤s ())
  boundary-positive (suc (suc k)) p = s≤s z≤n

  -- The same word serves a smaller quota: every retired task has already
  -- received the smaller number of visits, and the other windows still hold.
  fewer-visits : ∀ {k j ds} → k ≤ j → Feasible j ds → Feasible k ds
  fewer-visits le (w , live) = w , λ at s → map₁ (N.≤-trans le) (live at s)

below-lower : Pinwheel → ∀ k → 2 ≤ k → ∀ ds → A.All (1 ≤_) ds →
              density ds Q.< lower k → Exact k ds
below-lower pw k two ds pos lt with N.≤-total k 94
... | inj₁ small = compact (fewer-visits small (below pw 94 N.≤-refl ds pos
    (P.<-≤-trans lt (P.+-monoʳ-≤ (frac 5 6)
      (recip-mono {188} (s≤s z≤n) (N.m≤m⊔n 188 (boundary k)))))))
... | inj₂ large = compact (below pw k large ds pos
    (P.<-≤-trans lt (P.+-monoʳ-≤ (frac 5 6)
      (recip-mono (boundary-positive k two) (N.m≤n⊔m 188 (boundary k))))))

-- At the fixed lower endpoint the sole obstruction for 94 visits already
-- admits 93 visits, since its fourth deadline exceeds boundary 93.
through-small-lower : Pinwheel → ∀ k → k < 94 → ∀ ds → A.All (1 ≤_) ds →
                      density ds Q.≤ threshold 94 → Exact k ds
through-small-lower pw k small ds pos le with classification pw 94 N.≤-refl ds pos le
... | inj₁ ok = compact (fewer-visits (N.<⇒≤ small) ok)
... | inj₂ perm = compact (fewer-visits (N.≤-pred small) (transport (Perm.↭-sym perm) repaired))
  where
  repaired : Feasible 93 (bad 94)
  repaired = forget {L = 372} (plus-one triple {93} {188} (s≤s (s≤s z≤n))
    (N.≤ᵇ⇒≤ 186 188 tt))

at-or-above-upper : ∀ k → 2 ≤ k → ∀ q → threshold k Q.≤ q →
    Σ (List ℕ) (λ ds → A.All (1 ≤_) ds × (density ds Q.≤ q) × ¬ Exact k ds)
at-or-above-upper k two q le = bad k ,
    (s≤s z≤n A.∷ s≤s z≤n A.∷ s≤s z≤n A.∷ boundary-positive k two A.∷ A.[]) ,
    P.≤-trans (P.≤-reflexive (bad-cost k)) le ,
    (λ exact → endpoint-obstruction k two (expand exact))
