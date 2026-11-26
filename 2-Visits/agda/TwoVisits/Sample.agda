{-# OPTIONS --safe --without-K #-}
module TwoVisits.Sample where

open import Data.Nat using (ℕ; zero; suc; _≤_; _≤?_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import TwoVisits.Heavy using (countFrom)
open import TwoVisits.Hall using (count≤)

sample : (ℕ → ℕ) → ℕ → ℕ → List ℕ
sample f i zero = []
sample f i (suc n) = f i ∷ sample f (suc i) n

map-sample : ∀ f h i n → map h (sample f i n) ≡ sample (λ j → h (f j)) i n
map-sample f h i zero = refl
map-sample f h i (suc n) = cong (h (f i) ∷_) (map-sample f h (suc i) n)

by : (ℕ → ℕ) → ℕ → ℕ → Bool
by f u i with f i ≤? u
... | yes _ = true
... | no _ = false

by-sound : ∀ f u i → by f u i ≡ true → f i ≤ u
by-sound f u i with f i ≤? u
... | yes le = λ _ → le
... | no _ = λ ()

by-complete : ∀ f u i → f i ≤ u → by f u i ≡ true
by-complete f u i le with f i ≤? u
... | yes _ = refl
... | no nle = ⊥-elim (nle le)

sample-count : ∀ f u i n → count≤ u (sample f i n) ≡ countFrom (by f u) i n
sample-count f u i zero = refl
sample-count f u i (suc n) with f i ≤? u
... | yes _ = cong suc (sample-count f u (suc i) n)
... | no _ = sample-count f u (suc i) n
