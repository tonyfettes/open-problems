{-# OPTIONS --safe --without-K #-}

module TwoVisits.Uniform where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length; zipWith)
open import Data.List.Relation.Unary.All as All using (All)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; trans; sym; cong; subst)
open import TwoVisits.Density using (Weights; empty; add; bounded-count)
open import TwoVisits.HeavyRows using (rank-slack)
open import TwoVisits.Hall using (count≤; count-bounded)
open import TwoVisits.Thin as Thin using (rowsFrom; rows-law; rows-length; Staircase; rank-at)
open ≤-Reasoning

-- If any deadline is below D, its weight makes the global comparison
-- length(ds)·S ≤ D·W strict, even after accounting for the remaining jobs.
zero-budget-uniform : ∀ {q ds w} D → Weights (suc q) ds w → All (_≤ D) ds →
  length ds * suc q ≡ D * w → All (_≡ D) ds
zero-budget-uniform D empty All.[] eq = All.[]
zero-budget-uniform {q} D (add {d = d} {w = zero} paid tail) bounds eq
  with trans (sym (*-zeroʳ d)) paid
... | ()
zero-budget-uniform {q} D (add {d = d} {ds} {suc v} {w} paid tail) (d≤D All.∷ rest) eq =
  equal All.∷ zero-budget-uniform D tail rest small-budget
  where
  S = suc q
  head-cost = suc v
  tail-cost = length ds * S
  equation : S + tail-cost ≡ D * head-cost + D * w
  equation = trans eq (*-distribˡ-+ D head-cost w)
  impossible : d < D → Data.Empty.⊥
  impossible smaller = <-irrefl equation
    (+-mono-<-≤ (subst (_< D * head-cost) paid (*-monoˡ-< head-cost smaller))
                (bounded-count tail rest))
  equal : d ≡ D
  equal = ≤-antisym d≤D (≮⇒≥ impossible)
  small-budget : tail-cost ≡ D * w
  small-budget = +-cancelˡ-≡ S _ _ (trans equation
    (cong (_+ D * w) (trans (cong (_* head-cost) (sym equal)) paid)))

private
  constant-cutoffs : ∀ {D ds} h → All (_≡ D) ds →
    Staircase (_+ D) h (zipWith _+_ (rowsFrom h (length ds)) ds)
  constant-cutoffs h All.[] = Thin.[]
  constant-cutoffs h (refl All.∷ rest) = ≤-refl Thin.∷ constant-cutoffs (suc h) rest

  constant-length : ∀ h ds → length (zipWith _+_ (rowsFrom h (length ds)) ds) ≡ length ds
  constant-length h [] = refl
  constant-length h (d ∷ ds) = cong suc (constant-length (suc h) ds)

-- With zero scaled slack the original order works for every date,
-- including the part of the calendar after the last reservation.
uniform-bound : ∀ {q w} h ds → let m = length ds; D = h + m; S = suc q in
  Weights S ds w → w ≤ S → All (_≤ D) ds → m * S ≡ D * w →
  ∀ u → (count≤ u (rowsFrom h m) + count≤ u (zipWith _+_ (rowsFrom h m) ds)) * S ≤ w * u
uniform-bound {q} {w} h ds weights density bounds eq u = subst ((A + L) * S ≤_) (*-comm u w)
  (finish A L refl refl)
  where
  m = length ds
  S = suc q
  D = h + m
  rs = rowsFrom h m
  cs = zipWith _+_ rs ds
  A = count≤ u rs
  L = count≤ u cs
  A≤m = subst (A ≤_) (rows-length h m) (count-bounded u rs)
  L≤m = subst (L ≤_) (constant-length h ds) (count-bounded u cs)
  uniform = zero-budget-uniform D weights bounds eq
  share : ∀ r → r ≤ m → r * S ≤ (h + r) * w
  share r le = subst (_≤ (h + r) * w) (+-identityʳ (r * S))
    (rank-slack h m r S w 0 le density (trans (+-identityʳ (m * S)) eq))
  finish : ∀ a l → A ≡ a → L ≡ l → (A + L) * S ≤ u * w
  finish zero zero a l rewrite a | l = z≤n
  finish (suc k) zero a l = subst (λ i → (i + L) * S ≤ u * w) (sym a)
    (subst (λ i → (suc k + i) * S ≤ u * w) (sym l)
      (subst (λ i → i * S ≤ u * w) (sym (+-identityʳ (suc k)))
        (≤-trans (share (suc k) (subst (_≤ m) a A≤m)) (*-monoˡ-≤ w lower))))
    where
    lower = rank-at (λ le → le) (rows-law h m) u k
      (subst (suc k ≤_) (sym a) ≤-refl)
  finish a (suc k) a-eq l = begin
    (A + L) * S ≡⟨ *-distribʳ-+ S A L ⟩
    A * S + L * S ≤⟨ +-mono-≤ (*-monoˡ-≤ S A≤m) (share L L≤m) ⟩
    m * S + (h + L) * w ≡⟨ cong (_+ (h + L) * w) eq ⟩
    D * w + (h + L) * w ≡⟨ sym (*-distribʳ-+ w D (h + L)) ⟩
    (D + (h + L)) * w ≡⟨ cong (_* w) (+-comm D (h + L)) ⟩
    ((h + L) + D) * w ≤⟨ *-monoˡ-≤ w lower ⟩
    u * w ∎
    where
    lower = subst (λ i → (h + i) + D ≤ u) (sym l)
      (rank-at (+-monoˡ-≤ D) (constant-cutoffs h uniform) u k (subst (suc k ≤_) (sym l) ≤-refl))
