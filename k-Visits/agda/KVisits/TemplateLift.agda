{-# OPTIONS --safe --without-K #-}
module KVisits.TemplateLift where

open import KVisits.Model
open import KVisits.Template
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

rank : Pattern → ℕ → ℕ
rank p zero = 0
rank p (suc s) with word p s
... | zero = suc (rank p s)
... | suc _ = rank p s

fill : ℕ → Pattern → Word → Word
fill offset p w s with word p s
... | zero = offset + w (rank p s)
... | suc i = i

core-hit : ∀ n p w i s → hit (suc i) (word p s) ≤ hit i (fill n p w s)
core-hit n p w i s with word p s
... | zero = z≤n
... | suc j = N.≤-refl

core-count : ∀ n p w i s d → count (word p) (suc i) s d ≤ count (fill n p w) i s d
core-count n p w i s zero = z≤n
core-count n p w i s (suc d) = N.+-mono-≤ (core-hit n p w i s) (core-count n p w i (suc s) d)

hit-shift : ∀ n i j → hit i j ≡ hit (n + i) (n + j)
hit-shift zero i j = refl
hit-shift (suc n) i j = hit-shift n i j

tail-count : ∀ n p w i s d → count w i (rank p s) (count (word p) 0 s d)
                            ≤ count (fill n p w) (n + i) s d
tail-count n p w i s zero = z≤n
tail-count n p w i s (suc d) with word p s | tail-count n p w i (suc s) d
... | zero | ih = N.+-mono-≤ (N.≤-reflexive (hit-shift n i (w (rank p s)))) ih
... | suc j | ih = N.≤-trans ih (N.m≤n+m _ (hit (n + i) j))

widen : ∀ w i s {a b} → a ≤ b → count w i s a ≤ count w i s b
widen w i s z≤n = z≤n
widen w i s (s≤s p) = N.+-monoʳ-≤ (hit i (w s)) (widen w i (suc s) p)

Core : Pattern → List ℕ → Set
Core p ds = ∀ {i d} → At ds i d → ∀ s → 1 ≤ count (word p) (suc i) s d

data Side (ds ts : List ℕ) : ℕ → ℕ → Set where
  left : ∀ {i d} → At ds i d → Side ds ts i d
  right : ∀ {j d} → At ts j d → Side ds ts (length ds + j) d

side : ∀ ds ts {i d} → At (ds ++ ts) i d → Side ds ts i d
side [] ts t = right t
side (x ∷ ds) ts here = left here
side (x ∷ ds) ts (there t) with side ds ts t
... | left t′ = left (there t′)
... | right t′ = right t′

atMap : ∀ {ds i d} f → At ds i d → At (map f ds) i (f d)
atMap f here = here
atMap f (there i) = there (atMap f i)

lift : ∀ p ds ts → Core p ds → Infinite (map (free p) ts) → Infinite (ds ++ ts)
lift p ds ts cores (w , wins) = fill n p w , safe
  where
  n = length ds
  safe : ∀ {i d} → At (ds ++ ts) i d → ∀ s → 1 ≤ count (fill n p w) i s d
  safe t s with side ds ts t
  ... | left {i} {d} tt = N.≤-trans (cores tt s) (core-count n p w i s d)
  ... | right {j} {d} tt = N.≤-trans (wins (atMap (free p) tt) (rank p s))
                            (N.≤-trans (widen w j (rank p s) (free≤ p d s)) (tail-count n p w j s d))

open import Data.Bool.Base using (Bool; true; _∧_; T)
open import Data.Nat.Base using (_≤ᵇ_)

validCore : Pattern → ℕ → List ℕ → Bool
validCore p i [] = true
validCore p i (d ∷ ds) = allBelow (period p) (λ s → 1 ≤ᵇ count (word p) (suc i) s d)
                         ∧ validCore p (suc i) ds

coreProof : ∀ p ds → T (validCore p 0 ds) → Core p ds
coreProof p ds cert {i} {d} t s = subst (λ j → 1 ≤ count (word p) (suc j) s d) (N.+-identityʳ i) (go 0 ds cert t s)
  where
  go : ∀ a ds → T (validCore p a ds) → ∀ {i d} → At ds i d → ∀ s →
       1 ≤ count (word p) (suc (i + a)) s d
  go a (d ∷ ds) c here =
    allPhases p (suc a) d 1 (Data.Product.Base.proj₁ (parts _ _ c))
  go a (d ∷ ds) c (there {i = i} t) s rewrite sym (N.+-suc i a) =
    go (suc a) ds (Data.Product.Base.proj₂ (parts _ _ c)) t s
