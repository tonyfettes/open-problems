{-# OPTIONS --safe --without-K #-}

module TwoVisits.HeavyBlock where

open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_; ↭-sym)
open import Data.Nat
open import Data.Nat.Properties
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import TwoVisits.Density using (Weights)
open import TwoVisits.Thin using (rowsFrom)
open import TwoVisits.Local using (LargeBlockTheorem; occupancy)
open import TwoVisits.HeavyInput using (at; gap; budget; budget-identity; gaps-decrease; upper-at)
open import TwoVisits.HeavyRows using (placement-charge)
open import TwoVisits.HeavyCalendar using (heavy-calendar)
open import TwoVisits.HeavySelect using (Selected; select-heavy)
open import TwoVisits.HeavyBridge using (rank-permutation; rank-row; rank-limit; occupancy-sample)
open import TwoVisits.Uniform using (uniform-bound)

-- For a positive gap budget the endpoints prescribe just the large gaps.
-- Complete the remaining permutation, then apply the calendar estimate.
positive-bound : ∀ {q w} h ds (wt : Weights (suc q) ds w) →
  w ≤ suc q → AllPairs _≤_ ds → All (_≤ h + length ds) ds →
  ∀ b → budget (h + length ds) wt ≡ suc b →
  (selection : Selected h ds w (suc q) b) → ∀ u →
  occupancy u (Selected.ps selection) ds * suc q < w * u + suc q
positive-bound {q} {w} h ds wt fits sorted bounded b beta selection u =
  subst (λ x → x * S < w * u + S) (sym eq-count)
        (subst (λ x → counted * S < x + S) (*-comm u w) local)
  where
  m = length ds
  S = suc q
  D = h + m
  d = at D ds
  g = gap D ds
  ps = Selected.ps selection
  p = at 0 ps
  r = λ i → p i ∸ h
  raw-row = λ i → h + r i
  end = λ i → p i + d i
  perm = ↭-sym (Selected.row-perm selection)
  total = trans (cong (m * S +_) (sym beta)) (budget-identity D wt bounded)
  dec = gaps-decrease bounded sorted
  slack = λ i lim → m+[n∸m]≡n (upper-at bounded i)
  row = λ i (lt : i < m) → sym (rank-row h perm i lt)
  ranks = rank-limit h perm
  klass = Selected.class-law selection
  pay = placement-charge g dec d p r h m w q b fits total row ranks slack klass
  reach = λ i lim → subst (_≤ end i) (row i lim) (m≤m+n (p i) (d i))
  local = heavy-calendar g r end h m w q b dec (rank-permutation h perm)
             fits total reach pay u
  open import TwoVisits.Heavy using (countFrom)
  open import TwoVisits.HeavyCalendar using (by)
  counted = countFrom (by raw-row u) 0 m + countFrom (by end u) 0 m
  eq-count = occupancy-sample h ps ds D perm refl u

large-block : LargeBlockTheorem
large-block {q} {w} h ds wt fits sorted bounded eligible large
  with budget (h + length ds) wt in beta
... | zero = rowsFrom h m , Perm.refl , eligible , bound
  where
  m = length ds
  S = suc q
  D = h + m
  total = trans (sym (+-identityʳ (m * S)))
               (trans (cong (m * S +_) (sym beta)) (budget-identity D wt bounded))
  bound = λ u → ≤-<-trans (uniform-bound h ds wt fits bounded total u)
                          (m<m+n (w * u) (s≤s z≤n))
... | suc b = Selected.ps solution , ↭-sym (Selected.row-perm solution) ,
  Selected.legal solution , positive-bound h ds wt fits sorted bounded b beta solution
  where
  solution = select-heavy h ds b wt fits sorted bounded eligible beta
