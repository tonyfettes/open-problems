{-# OPTIONS --safe --without-K #-}

module TwoVisits.Blocks where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)

-- A rational share w/s is represented with a common positive denominator s.
-- The up bound is the strict inequality c*s < w*u+s, i.e. c ≤ ceil(w*u/s).
data Bounds (s u : ℕ) : (weight occupancy : ℕ) → Set where
  empty : Bounds s u 0 0
  down : ∀ {w c W C} → c * s ≤ w * u → Bounds s u W C →
         Bounds s u (w + W) (c + C)
  up : ∀ {w c W C} → s < w + w → c * s < w * u + s → Bounds s u W C →
       Bounds s u (w + W) (c + C)

-- If the whole family weighs at most 1/2, every occupied share rounds down.
half-down : ∀ {s u w c} → Bounds s u w c → w + w ≤ s → c * s ≤ w * u
half-down empty small = z≤n
half-down {s} {u} (down {w} {c} {W} {C} head rest) small =
  subst₂ _≤_ (sym (*-distribʳ-+ s c C)) (sym (*-distribʳ-+ u w W))
    (+-mono-≤ head (half-down rest (≤-trans (+-mono-≤ tail≤all tail≤all) small)))
  where tail≤all = m≤n+m W w
half-down (up {w} {_} {W} large head rest) small =
  ⊥-elim (<⇒≱ large (≤-trans (+-mono-≤ (m≤m+n w W) (m≤m+n w W)) small))

-- Accumulate strictly less than one unit of rounding error.
round-total : ∀ {q u w c} → Bounds (suc q) u w c → w ≤ suc q →
              c * suc q < w * u + suc q
round-total {q} empty ≤s = s≤s z≤n
round-total {q} {u} (down {w} {c} {W} {C} head rest) ≤s =
  subst₂ _<_ (sym (*-distribʳ-+ s c C)) (sym rhs)
    (+-mono-≤-< head (round-total rest (≤-trans (m≤n+m W w) ≤s)))
  where
  s = suc q
  rhs : (w + W) * u + s ≡ w * u + (W * u + s)
  rhs = solve 4 (λ w W u s → ((w :+ W) :* u) :+ s := (w :* u) :+ ((W :* u) :+ s))
                refl w W u s
round-total {q} {u} (up {w} {c} {W} {C} large head rest) ≤s =
  subst₂ _<_ (sym (*-distribʳ-+ s c C)) (sym rhs)
    (+-mono-<-≤ head (half-down rest tail-small))
  where
  s = suc q
  W≤w = +-cancelˡ-≤ w W w (≤-trans ≤s (<⇒≤ large))
  tail-small = ≤-trans (+-monoˡ-≤ W W≤w) ≤s
  rhs : (w + W) * u + s ≡ (w * u + s) + W * u
  rhs = solve 4 (λ w W u s → ((w :+ W) :* u) :+ s := ((w :* u) :+ s) :+ (W :* u))
                refl w W u s

calendar-capacity : ∀ {q u w c} → Bounds (suc q) u w c → w ≤ suc q → c ≤ u
calendar-capacity {q} {u} {w} {c} bs ≤s =
  ≤-pred (*-cancelʳ-< s c (suc u)
    (<-≤-trans (round-total bs ≤s) (subst (w * u + s ≤_) rhs
      (+-monoˡ-≤ s (*-monoˡ-≤ u ≤s)))))
  where
  s = suc q
  rhs : s * u + s ≡ suc u * s
  rhs = solve 2 (λ s u → (s :* u) :+ s := s :+ (u :* s)) refl s u

-- Transfer a local rate m/D to the actual density share w/s.
lift-share : ∀ {c m s w u D} → c * suc D ≤ m * u → m * s ≤ suc D * w →
  c * s ≤ w * u
lift-share {c} {m} {s} {w} {u} {D} local weight =
  *-cancelʳ-≤ (c * s) (w * u) (suc D) (subst₂ _≤_ left right
    (≤-trans (*-monoˡ-≤ s local) (subst (_≤ (suc D * w) * u)
      middle (*-monoˡ-≤ u weight))))
  where
  left : c * suc D * s ≡ c * s * suc D
  left = solve 3 (λ c d s → (c :* d) :* s := (c :* s) :* d) refl c (suc D) s
  middle : m * s * u ≡ m * u * s
  middle = solve 3 (λ m s u → (m :* s) :* u := (m :* u) :* s) refl m s u
  right : (suc D * w) * u ≡ (w * u) * suc D
  right = solve 3 (λ d w u → (d :* w) :* u := (w :* u) :* d) refl (suc D) w u

-- Any segment with D < 2m consumes more than half the common denominator.
large-weight : ∀ {D m q w} → D < m + m → m * suc q ≤ D * w → suc q < w + w
large-weight {D} {m} {q} {w} large weight = *-cancelˡ-< D (suc q) (w + w)
  (<-≤-trans (*-monoˡ-< (suc q) large)
    (subst₂ _≤_ (sym (*-distribʳ-+ (suc q) m m)) (sym (*-distribˡ-+ D w w))
      (+-mono-≤ weight weight)))
