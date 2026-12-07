{-# OPTIONS --safe --without-K #-}
module KVisits.IsolationRules where

open import KVisits.Model
open import KVisits.Density
open import KVisits.Template
open import KVisits.TemplateLift
open import KVisits.IsolationBudget
open import Data.Nat.Base using (ℕ; zero; suc; _≤ᵇ_; _≤_; _*_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; _++_; map)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Bool.Base using (Bool; true; false; _∧_; T)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Data.Integer.Base as Z
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Unnormalised.Base as Q using ()
import Data.Rational.Unnormalised.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; cong; subst)

Noncore : List ℕ → Set
Noncore ds = ((ts : List ℕ) → ds ≢ 2 ∷ 3 ∷ ts) ×
             ((ts : List ℕ) → ds ≢ 3 ∷ 4 ∷ 4 ∷ ts) ×
             ((ts : List ℕ) → ds ≢ 3 ∷ 4 ∷ 7 ∷ 9 ∷ ts)

Answer : List ℕ → Set
Answer ds = density ds Q.≤ limit → Noncore ds → Infinite ds

Branch : List ℕ → ℕ → Set
Branch ds lo = ∀ ts → SortedFrom lo ts → Answer (ds ++ ts)

splitNext : ∀ ds lo → Branch (ds ++ lo ∷ []) lo → Branch ds (suc lo) → Branch ds lo
splitNext ds lo eq gt [] nil = gt [] nil
splitNext ds lo eq gt (e ∷ ts) (cons le sorted) with N.m≤n⇒m<n∨m≡n le
... | inj₁ lt = gt (e ∷ ts) (cons lt sorted)
... | inj₂ refl = subst Answer (LP.++-assoc ds (lo ∷ []) ts) (eq ts sorted)

tooDense : ∀ ds lo → (limit Q.< density ds) → Branch ds lo
tooDense ds lo bad ts order fit _ = ⊥-elim (QP.<⇒≱ bad (QP.≤-trans prefix≤ fit))
  where
  pre = density ds
  prefix≤ = subst (pre Q.≤_) (sym (append-density ds ts))
             (QP.≤-respˡ-≃ (QP.+-identityʳ pre) (QP.+-monoʳ-≤ pre (density≥0 ts)))

data Theorem : Set where classic minimumFour : Theorem

cap : Theorem → Q.ℚᵘ
cap classic = frac 5 6
cap minimumFour = frac 17 20

minD : Theorem → ℕ
minD classic = 1
minD minimumFour = 4

applyPW : Pinwheel → ∀ th ds → All (minD th ≤_) ds → density ds Q.≤ cap th → Infinite ds
applyPW pw classic = Pinwheel.five-sixths pw
applyPW pw minimumFour = Pinwheel.seventeen-twentieths pw

floors : Theorem → List ℕ → Bool
floors th [] = true
floors th (d ∷ ds) = (minD th ≤ᵇ d) ∧ floors th ds

floors-sound : ∀ th ds → T (floors th ds) → All (minD th ≤_) ds
floors-sound th [] cert = []
floors-sound th (d ∷ ds) cert = N.≤ᵇ⇒≤ (minD th) d (proj₁ (parts _ _ cert)) ∷
                                floors-sound th ds (proj₂ (parts _ _ cert))

combineAll : ∀ {P : ℕ → Set} ds {ts} → All P ds → All P ts → All P (ds ++ ts)
combineAll [] [] t = t
combineAll (x ∷ ds) (h ∷ p) t = h ∷ combineAll ds p t

minMapped : ∀ th p lo → minD th ≤ free p lo → ∀ ts → All (lo ≤_) ts →
            All (minD th ≤_) (map (free p) ts)
minMapped th p lo f [] [] = []
minMapped th p lo f (e ∷ ts) (le ∷ es) =
  N.≤-trans f (free-mono p le) ∷ minMapped th p lo f ts es

-- A leaf certifies a concrete reserved prefix, a concrete paid prefix in
-- free slots, and an arbitrary sorted remainder with periods at least lo.
record Certificate (th : Theorem) (p : Pattern) (ds es : List ℕ) (lo a b : ℕ) : Set where
  constructor checked
  R = frac a (suc b)
  field
    cores : T (validCore p 0 ds)
    loPos : 1 ≤ lo
    periodBound : period p * suc b ≤ free p (period p) * a
    firstBounds : T (allBelow (period p) (λ j → (Data.Nat.Base._+_ lo j) * suc b ≤ᵇ
                                                 free p (Data.Nat.Base._+_ lo j) * a))
    tailMinimum : minD th ≤ free p lo
    paidMinimum : T (floors th (map (free p) es))
    budget : density (map (free p) es) Q.+ R Q.* (limit Q.- density (ds ++ es)) Q.≤ cap th

leaf : ∀ pw th p ds es lo a b → Certificate th p ds es lo a b → Branch (ds ++ es) lo
leaf pw th p ds es lo a b cert ts order fit nc =
  subst Infinite (sym (LP.++-assoc ds es ts)) (lift p ds (es ++ ts) (coreProof p ds cores) source)
  where
  open Certificate cert
  f = free p
  paid = map f es
  rem = map f ts
  whole = ds ++ es
  tailFits : density ts Q.≤ limit Q.- density whole
  tailFits = remainder (density whole) (density ts) limit
    (subst (Q._≤ limit) (append-density whole ts) fit)
  minimumPositive : ∀ t → 1 ≤ minD t
  minimumPositive classic = N.≤-refl
  minimumPositive minimumFour = s≤s z≤n
  remFits = compressed≤ p lo a b ts (periodBound , firstBounds) loPos
                         (N.≤-trans (minimumPositive th) tailMinimum) order
  nonneg : ∀ x y → Q.NonNegative (frac x y)
  nonneg x y = Z.nonNeg
  funds : density rem Q.≤ R Q.* (limit Q.- density whole)
  funds = QP.≤-trans remFits (QP.*-monoʳ-≤-nonNeg R {{nonneg a (suc b)}} tailFits)
  covered : density (paid ++ rem) Q.≤ cap th
  covered = subst (Q._≤ cap th) (sym (append-density paid rem))
                (QP.≤-trans (QP.+-monoʳ-≤ (density paid) funds) budget)
  mins = combineAll paid (floors-sound th paid paidMinimum) (minMapped th p lo tailMinimum ts (includes order))
  source = subst Infinite (sym (LP.map-++ f es ts)) (applyPW pw th (paid ++ rem) mins covered)
