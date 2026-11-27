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
    isolated : 616 ≤ boundary k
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

  from308 : ∀ j → Scale (308 + j)
  from308 zero = record { m = 154 ; gap = 150 ; m-pos = s≤s z≤n ; gap-pos = s≤s z≤n
                        ; isolated = N.≤-refl ; budget = N.≤-refl
                        ; three = toWitness {a? = 1074 N.≤? 1078} tt
                        ; four = toWitness {a? = 1382 N.≤? 1386} tt
                        ; spare = toWitness {a? = 1232 N.≤? 2250} tt }
  from308 (suc zero) = record { m = 154 ; gap = 150 ; m-pos = s≤s z≤n ; gap-pos = s≤s z≤n
                        ; isolated = N.n≤1+n 616 ; budget = N.n≤1+n 616
                        ; three = N.n≤1+n 1077 ; four = N.≤-refl
                        ; spare = toWitness {a? = 1236 N.≤? 2250} tt }
  from308 (suc (suc j)) = step (from308 j)

geometry : ∀ k → 308 ≤ k → Scale k
geometry k le = subst Scale (N.m+[n∸m]≡n le) (from308 (k ∸ 308))
