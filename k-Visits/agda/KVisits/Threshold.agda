{-# OPTIONS --safe --without-K #-}
module KVisits.Threshold where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_; _++_)
import Data.List.Relation.Unary.All as A
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open Perm using (_↭_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import KVisits.Model
open import KVisits.Density
open import KVisits.Rationals
open import KVisits.Scale
open import KVisits.Tail
open import KVisits.Order
open import KVisits.Isolation using (isolation)
open import KVisits.Exceptional94 using (prefix3479; exceptional-tail)
open import KVisits.Obstruction using (endpoint-obstruction)

tail : List ℕ → List ℕ
tail [] = []
tail (_ ∷ ds) = ds

prefix? : ∀ xs ys → Dec (Σ (List ℕ) (λ ts → ys ≡ xs ++ ts))
prefix? [] ys = yes (ys , refl)
prefix? (x ∷ xs) [] = no (λ { (_ , ()) })
prefix? (x ∷ xs) (y ∷ ys) with x N.≟ y
... | no neq = no (λ { (_ , refl) → neq refl })
... | yes refl with prefix? xs ys
...   | yes (ds , eq) = yes (ds , cong (x ∷_) eq)
...   | no neq = no (λ { (ts , eq) → neq (ts , cong tail eq) })

sorted-endpoint : Pinwheel → ∀ k → 94 ≤ k → ∀ ds → SortedFrom 1 ds →
                  density ds Q.≤ threshold k → Outcome k ds
sorted-endpoint pw k big ds order fit with prefix? (head pair) ds
... | yes (ts , refl) with order
...   | cons _ (cons _ ts-sorted) = core-tail k (geometry k big) pair ts (N.≤-trans (s≤s (s≤s z≤n)) big)
      pw (s≤s z≤n) ts-sorted (drop-core k pair ts fit)
sorted-endpoint pw k big ds order fit | no no-pair with prefix? (head triple) ds
... | yes (ts , refl) with order
...   | cons _ (cons _ (cons _ ts-sorted)) = core-tail k (geometry k big) triple ts (N.≤-trans (s≤s (s≤s z≤n)) big)
      pw (s≤s z≤n) ts-sorted (drop-core k triple ts fit)
sorted-endpoint pw k big ds order fit | no no-pair | no no-triple with prefix? prefix3479 ds
... | yes (ts , refl) with order
...   | cons _ (cons _ (cons _ (cons _ ts-sorted))) = inj₁ (exceptional-tail pw k big ts ts-sorted fit)
sorted-endpoint pw k big ds order fit | no no-pair | no no-triple | no no-four =
  inj₁ (truncate (isolation pw ds order (P.≤-trans fit
      (P.+-monoʳ-≤ (frac 5 6) (recip-mono (s≤s z≤n) (Scale.isolated (geometry k big)))))
      ((λ ts eq → no-pair (ts , eq)) , (λ ts eq → no-triple (ts , eq)) ,
       (λ ts eq → no-four (ts , eq)))))

-- The only exception to feasibility at or below the boundary is bad k,
-- including arbitrary reordering of its four task identifiers.
classification : Pinwheel → ∀ k → 94 ≤ k → ∀ ds → A.All (1 ≤_) ds →
                 density ds Q.≤ threshold k → Feasible k ds ⊎ (ds ↭ bad k)
classification pw k big ds positive fit with arrange ds positive
... | ts , order , p with sorted-endpoint pw k big ts order (P.≤-respˡ-≃ (density-perm p) fit)
...   | inj₁ ok = inj₁ (transport (Perm.↭-sym p) ok)
...   | inj₂ refl = inj₂ p

below : Pinwheel → ∀ k → 94 ≤ k → ∀ ds → A.All (1 ≤_) ds → density ds Q.< threshold k → Feasible k ds
below pw k big ds positive lt with classification pw k big ds positive (P.<⇒≤ lt)
... | inj₁ ok = ok
... | inj₂ perm = ⊥-elim (P.<-irrefl (P.≃-trans (density-perm perm) (bad-cost k)) lt)

at-or-above : ∀ k → 94 ≤ k → ∀ q → threshold k Q.≤ q →
              Σ (List ℕ) (λ ds → A.All (1 ≤_) ds × (density ds Q.≤ q) × ¬ Feasible k ds)
at-or-above k big q le = bad k , (s≤s z≤n A.∷ s≤s z≤n A.∷ s≤s z≤n A.∷ bpos A.∷ A.[]) ,
  P.≤-trans (P.≤-reflexive (bad-cost k)) le , endpoint-obstruction k (N.≤-trans small big)
  where
  bpos = N.≤-trans (s≤s z≤n) (Scale.isolated (geometry k big))
  small : 2 ≤ 94
  small = N.≤ᵇ⇒≤ 2 94 tt
