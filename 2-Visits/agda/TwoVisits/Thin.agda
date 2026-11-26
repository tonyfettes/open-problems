{-# OPTIONS --safe --without-K #-}

module TwoVisits.Thin where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂; cong)
open import Relation.Nullary using (yes; no)
open import TwoVisits.Hall using (count≤; count-bounded)

-- Position j in this list (one-based) has value at least f (h + j).
data Staircase (f : ℕ → ℕ) (h : ℕ) : List ℕ → Set where
  [] : Staircase f h []
  _∷_ : ∀ {x xs} → f (suc h) ≤ x → Staircase f (suc h) xs → Staircase f h (x ∷ xs)

-- If at least j events have happened, the jth lower bound fits the current day.
rank-at : ∀ {f h xs} → (∀ {a b} → a ≤ b → f a ≤ f b) → Staircase f h xs →
  ∀ u i → suc i ≤ count≤ u xs → f (h + suc i) ≤ u
rank-at mono [] u i ()
rank-at {f} {h} mono (_∷_ {x} lower tail) u i enough with x ≤? u
... | no x>u = ≤-trans (mono (n≤1+n _)) (rank-at mono tail u i enough)
... | yes x≤u with i
...   | zero rewrite +-comm h 1 = ≤-trans lower x≤u
...   | suc i rewrite +-suc h (suc i) = rank-at mono tail u i (≤-pred enough)

-- Until an additional visit becomes due, only the reservation count matters.
-- For a≤m occupied rows, (h+m)*a ≤ m*(h+a).
early-share : ∀ {a m} h → a ≤ m → a * (h + m) ≤ m * (h + a)
early-share {a} {m} h a≤m =
  subst₂ _≤_ (sym (*-distribˡ-+ a h m)) (sym (*-distribˡ-+ m h a))
    (+-mono-≤ (*-monoˡ-≤ h a≤m) (≤-reflexive (*-comm a m)))

-- With k cutoffs due, the day is at least 2*(h+k). The slack in the
-- cross-multiplied inequality is exactly (m-k)*(h-m).
late-share : ∀ {k m h} → k ≤ m → m ≤ h →
  (m + k) * (h + m) ≤ m * ((h + k) + (h + k))
late-share {k} {m} {h} k≤m m≤h = subst
  (λ h' → (m + k) * (h' + m) ≤ m * ((h' + k) + (h' + k)))
  (m+[n∸m]≡n m≤h) (specialise (h ∸ m))
  where
  polynomial : ∀ k l r → let m = k + l; h = m + r in
    (m + k) * (h + m) + l * r ≡ m * ((h + k) + (h + k))
  polynomial = solve 3 (λ k l r → let m = k :+ l; h = m :+ r in
    ((m :+ k) :* (h :+ m)) :+ (l :* r) := m :* ((h :+ k) :+ (h :+ k))) refl

  specialise : ∀ r → (m + k) * ((m + r) + m) ≤ m * (((m + r) + k) + ((m + r) + k))
  specialise r = subst (λ m' → let h' = m' + r in
      (m' + k) * (h' + m') ≤ m' * ((h' + k) + (h' + k)))
    (m+[n∸m]≡n k≤m)
    (subst (((k + (m ∸ k)) + k) * ((((k + (m ∸ k)) + r) + (k + (m ∸ k)))) ≤_)
      (polynomial k (m ∸ k) r) (m≤m+n _ _))

twice : ℕ → ℕ
twice x = x + x

-- Date-by-date form; independent of the order of actual cutoff dates.
thin-calendar : ∀ {h m rows cutoffs} →
  Staircase (λ x → x) h rows → Staircase twice h cutoffs →
  length rows ≤ m → length cutoffs ≤ m → m ≤ h → ∀ u →
  (count≤ u rows + count≤ u cutoffs) * (h + m) ≤ m * u
thin-calendar {h} {m} {rows} {cutoffs} row-law due-law nr nc thin u
  with count≤ u cutoffs in due-eq
... | suc k =
  ≤-trans (*-monoˡ-≤ (h + m) (+-monoˡ-≤ (suc k) a≤m))
    (≤-trans (late-share {suc k} {m} {h} k≤m thin) (*-monoʳ-≤ m reach))
  where
  k≤m = subst (_≤ m) due-eq (≤-trans (count-bounded u cutoffs) nc)
  a≤m = ≤-trans (count-bounded u rows) nr
  reach = rank-at (λ le → +-mono-≤ le le) due-law u k
    (subst (suc k ≤_) (sym due-eq) ≤-refl)
... | zero with count≤ u rows in row-eq
...   | zero = z≤n
...   | suc i rewrite +-identityʳ i =
  ≤-trans (early-share {suc i} {m} h a≤m) (*-monoʳ-≤ m reach)
  where
  a≤m = subst (_≤ m) row-eq (≤-trans (count-bounded u rows) nr)
  reach = rank-at (λ le → le) row-law u i (subst (suc i ≤_) (sym row-eq) ≤-refl)

open import Data.List.Base using (zipWith)
open import Data.List.Relation.Binary.Pointwise.Base as PW using (Pointwise)
open import Data.List.Relation.Unary.All using (All)
open import TwoVisits.Density using (Weights; bounded-count)
open import TwoVisits.Blocks using (lift-share)

-- The canonical segment H+1,...,H+m. Keeping the row order fixed is
-- sufficient for any eligible deadline assignment on a thin segment.
rowsFrom : ℕ → ℕ → List ℕ
rowsFrom h zero = []
rowsFrom h (suc m) = suc h ∷ rowsFrom (suc h) m

rows-law : ∀ h m → Staircase (λ x → x) h (rowsFrom h m)
rows-law h zero = []
rows-law h (suc m) = ≤-refl ∷ rows-law (suc h) m

cutoffs-law : ∀ {h rows ds} → Staircase (λ x → x) h rows → Pointwise _≤_ rows ds →
  Staircase twice h (zipWith _+_ rows ds)
cutoffs-law [] PW.[] = []
cutoffs-law (r ∷ rs) (e PW.∷ es) = +-mono-≤ r (≤-trans r e) ∷ cutoffs-law rs es

rows-length : ∀ h m → length (rowsFrom h m) ≡ m
rows-length h zero = refl
rows-length h (suc m) = cong suc (rows-length (suc h) m)

cutoffs-length : ∀ {rows ds} → Pointwise _≤_ rows ds → length (zipWith _+_ rows ds) ≡ length ds
cutoffs-length PW.[] = refl
cutoffs-length (_ PW.∷ es) = cong suc (cutoffs-length es)

thin-bound : ∀ {s w} h ds → let m = length ds; rows = rowsFrom h m in
  Weights s ds w → All (_≤ h + m) ds → Pointwise _≤_ rows ds →
  m ≤ h → ∀ u → (count≤ u rows + count≤ u (zipWith _+_ rows ds)) * s ≤ w * u
thin-bound h [] weights bounded eligible thin u = z≤n
thin-bound {s} {w} h (d ∷ ds) weights bounded eligible thin u =
  lift-share {c = count≤ u rows + count≤ u (zipWith _+_ rows (d ∷ ds))}
    {m} {s} {w} {u} {h + length ds}
    (subst (λ D → (count≤ u rows + count≤ u (zipWith _+_ rows (d ∷ ds))) * D ≤ m * u)
      (+-suc h (length ds)) local)
    (subst (λ D → m * s ≤ D * w) (+-suc h (length ds)) (bounded-count weights bounded))
  where
  m = suc (length ds)
  rows = rowsFrom h m
  local = thin-calendar (rows-law h m) (cutoffs-law (rows-law h m) eligible)
            (≤-reflexive (rows-length h m)) (≤-reflexive (cutoffs-length eligible)) thin u
