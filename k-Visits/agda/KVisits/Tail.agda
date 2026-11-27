{-# OPTIONS --safe --without-K #-}
module KVisits.Tail where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _+_; _≤_; _<_; z≤n; s≤s; ≤′-refl; ≤′-step)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; _++_; [_]; length)
import Data.List.Properties as LP
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (yes; no; toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst; subst₂)
open import KVisits.Model
open import KVisits.Density
open import KVisits.Rationals
open import KVisits.Append
open import KVisits.Scale
open import KVisits.TailDensity
open import KVisits.Core using (alone23; alone344; core23; core344)

data Kind : Set where pair triple : Kind
head : Kind → List ℕ
head pair = 2 ∷ 3 ∷ []
head triple = 3 ∷ 4 ∷ 4 ∷ []

bad : ℕ → List ℕ
bad k = head triple ++ [ boundary k ]

threshold : ℕ → Q.ℚᵘ
threshold k = frac 5 6 Q.+ recip (boundary k)

Outcome : ℕ → List ℕ → Set
Outcome k ds = Feasible k ds ⊎ (ds ≡ bad k)

density-++ : ∀ xs ys → density (xs ++ ys) Q.≃ (density xs Q.+ density ys)
density-++ [] ys = P.≃-sym (P.+-identityˡ (density ys))
density-++ (d ∷ xs) ys = P.≃-trans (P.+-cong (P.≃-refl {recip d}) (density-++ xs ys))
                                     (P.≃-sym (P.+-assoc (recip d) (density xs) (density ys)))

cost : ∀ h → density (head h) Q.≃ frac 5 6
cost pair = Q.*≡* refl
cost triple = Q.*≡* refl

drop-core : ∀ k h ds → density (head h ++ ds) Q.≤ threshold k → density ds Q.≤ recip (boundary k)
drop-core k h ds le = cancel {frac 5 6} (P.≤-respˡ-≃
  (P.≃-trans (density-++ (head h) ds) (P.+-cong (cost h) P.≃-refl)) le)

bad-cost : ∀ k → density (bad k) Q.≃ threshold k
bad-cost k = P.≃-trans (density-++ (head triple) [ boundary k ])
  (P.+-cong (cost triple) (P.+-identityʳ (recip (boundary k))))

size≤3 : ∀ h → length (head h) ≤ 3
size≤3 pair = s≤s (s≤s z≤n)
size≤3 triple = N.≤-refl

alone : ∀ h k → Bounded k (head h) (k * length (head h))
alone pair = alone23
alone triple = alone344

plus-one : ∀ h {k e} → 2 ≤ k → boundary k < e →
           Bounded k (head h ++ [ e ]) (k * suc (length (head h)))
plus-one pair two lt = core23 two (N.<⇒≤ lt)
plus-one triple two lt = core344 two lt

forget : ∀ {k ds L} → Bounded k ds L → Feasible k ds
forget (w , valid , _) = w , valid

tail-start : ∀ {a ds i d} → SortedFrom a ds → At ds i d → a ≤ d
tail-start (cons le rest) here = le
tail-start (cons le rest) (there p) = N.≤-trans le (tail-start rest p)


inverse-order : ∀ {d b} → 0 < d → 0 < b → recip d Q.≤ recip b → b ≤ d
inverse-order {d} {b} dp bp le with b N.≤? d
... | yes ordered = ordered
... | no smaller = ⊥-elim (P.<⇒≱ (q< {1} {b} {1} {d} bp dp
  (subst₂ _<_ (sym (N.*-identityˡ d)) (sym (N.*-identityˡ b)) (N.≰⇒> smaller))) le)

nonempty-positive : ∀ d ds → Q.0ℚᵘ Q.< density (d ∷ ds)
nonempty-positive d ds = P.<-≤-trans (recip-positive d) (member-cost {ds = d ∷ ds} here)

equal-case : ∀ h k es → 2 ≤ k → density (boundary k ∷ es) Q.≤ recip (boundary k) →
             Outcome k (head h ++ (boundary k ∷ es))
equal-case pair k [] two le = inj₁ (forget {L = k * 3} (core23 two N.≤-refl))
equal-case triple k [] two le = inj₂ refl
equal-case h k (d ∷ ds) two le = ⊥-elim (P.<⇒≱
  (P.<-respˡ-≃ (P.+-identityʳ (recip (boundary k))) (P.+-monoʳ-< (recip (boundary k)) (nonempty-positive d ds))) le)

core-tail : ∀ {a} k (p : Scale k) h ds → 2 ≤ k → Pinwheel → 0 < a → SortedFrom a ds →
            density ds Q.≤ recip (boundary k) → Outcome k (head h ++ ds)
core-tail k p h [] two ext ap sorted cap =
  inj₁ (subst (Feasible k) (sym (LP.++-identityʳ (head h))) (forget {L = k * length (head h)} (alone h k)))
core-tail k p h (e ∷ ds) two ext ap (cons ae sorted) cap with 7 * Scale.m p N.≤? e
... | yes big = inj₁ (append {xs = head h} {ys = e ∷ ds} (alone h k)
    (λ at → N.≤-trans (N.m≤m+n L gap) (spaces at))
    (shift-tail {L = L} p ext cap (N.≤-trans (N.*-monoʳ-≤ k (N.≤-trans (size≤3 h) (N.n≤1+n 3))) spare) spaces))
  where
  open Scale p
  L = k * length (head h)
  emin : ∀ {i d} → At (e ∷ ds) i d → e ≤ d
  emin = tail-start (cons N.≤-refl sorted)
  spaces : ∀ {i d} → At (e ∷ ds) i d → L + gap ≤ d
  spaces at = N.≤-trans (N.+-monoˡ-≤ gap (N.*-monoʳ-≤ k (size≤3 h)))
                        (N.≤-trans three (N.≤-trans big (emin at)))
... | no small with N.≤⇒≤′ (inverse-order (N.≤-trans ap ae) (N.≤-trans (s≤s z≤n) (Scale.isolated p))
                                             (P.≤-trans (member-cost {ds = e ∷ ds} here) cap))
...   | ≤′-refl = equal-case h k ds two cap
...   | ≤′-step less = inj₁ (subst (Feasible k) (LP.++-assoc (head h) [ e ] ds)
    (append {xs = head h ++ [ e ]} {ys = ds} (plus-one h two (s≤s (N.≤′⇒≤ less)))
      (λ at → N.≤-trans (N.m≤m+n L gap) (spaces at))
      (shift-tail {L = L} p ext smaller-cap (N.≤-trans size spare) spaces)))
  where
  open Scale p
  L = k * suc (length (head h))
  size = N.*-monoʳ-≤ k (s≤s (size≤3 h))
  smaller-cap = P.≤-trans (P.≤-respˡ-≃ (P.+-identityˡ (density ds))
                    (P.+-monoˡ-≤ (density ds) (P.<⇒≤ (recip-positive e)))) cap
  spaces : ∀ {i d} → At ds i d → L + gap ≤ d
  spaces at = N.≤-trans (N.+-monoˡ-≤ gap size) (N.≤-trans four
    (separate p (N.≤-trans ap ae) (N.≰⇒≥ small) cap at
                (N.≤-trans (N.≤-trans ap ae) (tail-start sorted at))))
