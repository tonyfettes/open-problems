{-# OPTIONS --safe --without-K #-}
module KVisits.Model where

open import Data.Bool.Base using (if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₂)

Word = ℕ → ℕ

hit : ℕ → ℕ → ℕ
hit i v = if i ≡ᵇ v then 1 else 0

-- Days and task identifiers start at zero. The counted interval is [s,s+d).
count : Word → ℕ → ℕ → ℕ → ℕ
count w i s zero = 0
count w i s (suc d) = hit i (w s) + count w i (suc s) d

data At : List ℕ → ℕ → ℕ → Set where
  here : ∀ {d ds} → At (d ∷ ds) 0 d
  there : ∀ {d ds i e} → At ds i e → At (d ∷ ds) (suc i) e

Live : ℕ → Word → ℕ → ℕ → Set
Live k w i d = ∀ s → (k ≤ count w i 0 s) ⊎ (1 ≤ count w i s d)

Legal : ℕ → List ℕ → Word → Set
Legal k ds w = ∀ {i d} → At ds i d → Live k w i d

Feasible : ℕ → List ℕ → Set
Feasible k ds = Σ Word (Legal k ds)

Bounded : ℕ → List ℕ → ℕ → Set
Bounded k ds L = Σ Word λ w → Legal k ds w ×
                            (∀ {i d} → At ds i d → k ≤ count w i 0 L)

Infinite : List ℕ → Set
Infinite ds = Σ Word λ w → ∀ {i d} → At ds i d → ∀ s → 1 ≤ count w i s d

truncate : ∀ {ds k} → Infinite ds → Feasible k ds
truncate (w , windows) = w , λ task s → inj₂ (windows task s)

-- k=2m or 2m+1, b=4m or 4m+1, using successor recurrences.
boundary : ℕ → ℕ
boundary zero = 0
boundary (suc zero) = 1
boundary (suc (suc k)) = 4 + boundary k
