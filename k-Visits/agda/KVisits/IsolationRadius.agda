{-# OPTIONS --safe --without-K #-}
module KVisits.IsolationRadius where

open import Data.Empty using (⊥-elim)
import Data.Integer.Base as Z
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ; suc; _≤_; _⊔_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Product.Base using (Σ; _×_; _,_)
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≢_; refl)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation using (¬_)
open import KVisits.Density
open import KVisits.Exceptional94 using (prefix3479; prefix-infinite)
open import KVisits.IdleWindow using (no-infinite-extension)
open import KVisits.Isolation using (isolation)
open import KVisits.IsolationBudget using (limit)
open import KVisits.Model using (Infinite)
open import KVisits.Rationals using (q≤; recip-mono)
open import KVisits.Tail using (density-++; nonempty-positive)
open import KVisits.Threshold using (prefix?)

OutsideTwo : List ℕ → Set
OutsideTwo ds = (∀ ts → ds ≢ 2 ∷ 3 ∷ ts) × (∀ ts → ds ≢ 3 ∷ 4 ∷ 4 ∷ ts)

isolation-bound : Q.ℚᵘ
isolation-bound = frac 5 6 Q.+ recip 252

private
  core-cost : density prefix3479 Q.≃ isolation-bound
  core-cost = Q.*≡* refl

-- At the boundary the third prefix spends the entire density budget.
isolation-at-radius : Pinwheel → ∀ ds → SortedFrom 1 ds → OutsideTwo ds →
                      density ds Q.≤ isolation-bound → Infinite ds
isolation-at-radius pw ds sorted (no23 , no344) fit with prefix? prefix3479 ds
... | no no3479 = isolation pw ds sorted
    (P.≤-trans fit (P.≤ᵇ⇒≤ {p = isolation-bound} {q = limit} tt))
    (no23 , no344 , λ ts eq → no3479 (ts , eq))
... | yes ([] , refl) = prefix-infinite
... | yes (ts@(d ∷ rest) , refl) = ⊥-elim (P.<⇒≱ above fit)
  where
  above : isolation-bound Q.< density (prefix3479 ++ ts)
  above = P.<-respʳ-≃ (P.≃-sym (density-++ prefix3479 ts))
    (P.<-respˡ-≃ (P.≃-trans (P.+-identityʳ (density prefix3479)) core-cost)
      (P.+-monoʳ-< (density prefix3479) (nonempty-positive d rest)))

-- For ε = (n + 1)/(b + 1), deadline max(9,b + 1) costs at most ε.
isolation-above-radius : ∀ ε → Q.0ℚᵘ Q.< ε →
  Σ (List ℕ) (λ ds → SortedFrom 1 ds × OutsideTwo ds ×
               (density ds Q.≤ (isolation-bound Q.+ ε)) × ¬ Infinite ds)
isolation-above-radius (Q.mkℚᵘ (Z.-[1+ n ]) b) (Q.*<* ())
isolation-above-radius (Q.mkℚᵘ (Z.+ 0) b) (Q.*<* (Z.+<+ ()))
isolation-above-radius ε@(Q.mkℚᵘ (Z.+ suc n) b) _ =
  (prefix3479 ++ d ∷ []) , order , ((λ _ → λ ()) , (λ _ → λ ())) , fits , no-infinite-extension d []
  where
  d = 9 ⊔ suc b
  order : SortedFrom 1 (prefix3479 ++ d ∷ [])
  order = cons (s≤s z≤n) (cons (N.≤ᵇ⇒≤ 3 4 tt) (cons (N.≤ᵇ⇒≤ 4 7 tt)
            (cons (N.≤ᵇ⇒≤ 7 9 tt) (cons (N.m≤m⊔n 9 (suc b)) nil))))
  fifth : recip d Q.≤ ε
  fifth = P.≤-trans (recip-mono {suc b} (s≤s z≤n) (N.m≤n⊔m 9 (suc b)))
    (q≤ {1} {suc b} {suc n} {suc b} (s≤s z≤n) (s≤s z≤n)
      (N.*-monoˡ-≤ (suc b) {1} {suc n} (s≤s z≤n)))
  fits : density (prefix3479 ++ d ∷ []) Q.≤ (isolation-bound Q.+ ε)
  fits = P.≤-trans (P.≤-reflexive (P.≃-trans (density-++ prefix3479 (d ∷ []))
                       (P.+-cong core-cost (P.+-identityʳ (recip d)))))
           (P.+-monoʳ-≤ isolation-bound fifth)
