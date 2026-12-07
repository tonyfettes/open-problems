{-# OPTIONS --safe --without-K #-}
module KVisits.Scale where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; _∸_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂)
open import KVisits.Model using (boundary)

record Scale (k : ℕ) : Set where
  field
    m gap : ℕ
    m-pos : 0 < m
    gap-pos : 0 < gap
    isolated : 188 ≤ boundary k
    budget : 4 * m ≤ boundary k
    three : k * 3 + gap ≤ 7 * m
    four : k * 4 + gap ≤ 9 * m
    spare : k * 4 ≤ 15 * gap

private
  four-suc : ∀ n → 4 * suc n ≡ 4 + 4 * n
  four-suc = solve-∀
  seven-suc : ∀ n → 7 * suc n ≡ 7 + 7 * n
  seven-suc = solve-∀
  nine-suc : ∀ n → 9 * suc n ≡ 9 + 9 * n
  nine-suc = solve-∀
  fifteen-suc : ∀ n → 15 * suc n ≡ 15 + 15 * n
  fifteen-suc = solve-∀

  step : ∀ {k} → Scale k → Scale (suc (suc k))
  step {k} p = record
    { m = suc m ; gap = suc gap ; m-pos = s≤s z≤n ; gap-pos = s≤s z≤n
    ; isolated = N.≤-trans isolated (N.m≤n+m _ 4)
    ; budget = subst (_≤ 4 + boundary k) (sym (four-suc m)) (N.+-monoʳ-≤ 4 budget)
    ; three = subst₂ _≤_ (sym (N.+-suc (suc (suc k) * 3) gap)) (sym (seven-suc m))
                (N.+-monoʳ-≤ 7 three)
    ; four = subst₂ _≤_ (sym (N.+-suc (suc (suc k) * 4) gap)) (sym (nine-suc m))
                (N.+-monoʳ-≤ 9 four)
    ; spare = subst ((suc (suc k) * 4) ≤_) (sym (fifteen-suc gap)) (N.+-mono-≤
                (toWitness {a? = 8 N.≤? 15} tt) spare) }
    where open Scale p

  -- The tighter of the two initial four-task bounds is 95 * 4 + 43 = 9 * 47.
  from94 : ∀ j → Scale (94 + j)
  from94 zero = record { m = 47 ; gap = 43 ; m-pos = s≤s z≤n ; gap-pos = s≤s z≤n
                       ; isolated = N.≤-refl ; budget = N.≤-refl
                       ; three = N.≤ᵇ⇒≤ 325 329 tt ; four = N.≤ᵇ⇒≤ 419 423 tt
                       ; spare = N.≤ᵇ⇒≤ 376 645 tt }
  from94 (suc zero) = record { m = 47 ; gap = 43 ; m-pos = s≤s z≤n ; gap-pos = s≤s z≤n
                             ; isolated = N.n≤1+n 188 ; budget = N.n≤1+n 188
                             ; three = N.n≤1+n 328 ; four = N.≤-refl
                             ; spare = N.≤ᵇ⇒≤ 380 645 tt }
  from94 (suc (suc j)) = step (from94 j)

geometry : ∀ k → 94 ≤ k → Scale k
geometry k le = subst Scale (N.m+[n∸m]≡n le) (from94 (k ∸ 94))
