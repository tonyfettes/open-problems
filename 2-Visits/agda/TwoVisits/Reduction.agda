{-# OPTIONS --safe --without-K #-}

module TwoVisits.Reduction where

open import TwoVisits.Model
open import TwoVisits.Density using (density-tail)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭; ↭-length)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.AllPairs as Pairs using (AllPairs)
open import Data.List.Relation.Unary.Linked.Properties using (Linked⇒AllPairs)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using
  (_≤?_; ≤-refl; ≤-trans; ≤-decTotalOrder; m≤m+n; ≰⇒≥; n≤1+n; +-suc; +-monoʳ-≤; m≤n+m)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.Construct.Flip.EqAndOrd using (decTotalOrder)
open import Data.List.Sort (decTotalOrder ≤-decTotalOrder) as Desc using (sort; sort-↗; sort-↭)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

private
  denominator-swap : ∀ d e a → d * (e * a) ≡ e * (d * a)
  denominator-swap = solve 3 (λ d e a → d :* (e :* a) := e :* (d :* a)) refl

  numerator-swap : ∀ d e a b → e * b + d * (b + e * a) ≡ d * b + e * (b + d * a)
  numerator-swap = solve 4 (λ d e a b →
    (e :* b) :+ (d :* (b :+ (e :* a))) := (d :* b) :+ (e :* (b :+ (d :* a)))) refl

  denominators : ∀ {xs ys} → xs ↭ ys → denominator xs ≡ denominator ys
  denominators Perm.refl = refl
  denominators (Perm.prep d q) = cong (d *_) (denominators q)
  denominators (Perm.swap d e q) = trans (denominator-swap d e _) (cong (λ b → e * (d * b)) (denominators q))
  denominators (Perm.trans q r) = trans (denominators q) (denominators r)

  numerators : ∀ {xs ys} → xs ↭ ys → numerator xs ≡ numerator ys
  numerators Perm.refl = refl
  numerators (Perm.prep d q) = cong₂ (λ b a → b + d * a) (denominators q) (numerators q)
  numerators (Perm.swap d e q) = trans (numerator-swap d e _ _)
    (cong₂ (λ b a → d * b + e * (b + d * a)) (denominators q) (numerators q))
  numerators (Perm.trans q r) = trans (numerators q) (numerators r)

  density-perm : ∀ {xs ys} → xs ↭ ys → Density≤1 xs → Density≤1 ys
  density-perm perm (pos , fits) = All-resp-↭ perm pos , subst₂ _≤_ (numerators perm) (denominators perm) fits

  -- Transport jobs and the two dates attached to each occurrence together.
  visits-perm : ∀ {xs ys used} → xs ↭ ys → Visits xs used →
                Σ (List ℕ) λ new → Visits ys new × (new ↭ used)
  visits-perm Perm.refl v = _ , v , Perm.refl
  visits-perm (Perm.prep d q) (step pair v) with visits-perm q v
  ... | new , visits , dates = _ , step pair visits , Perm.prep _ (Perm.prep _ dates)
  visits-perm (Perm.swap d e q) (step {a = a} {b} first (step {a = c} {f} second v))
    with visits-perm q v
  ... | new , visits , dates = _ , step second (step first visits) ,
    Perm.trans (Perm.prep c (Perm.swap f a Perm.refl))
      (Perm.trans (Perm.swap c a Perm.refl)
      (Perm.trans (Perm.prep a (Perm.prep c (Perm.swap f b Perm.refl)))
                  (Perm.prep a (Perm.swap c b (Perm.prep f dates)))))
  visits-perm (Perm.trans q r) v with visits-perm q v
  ... | a , vs , p with visits-perm r vs
  ...   | b , ws , s = b , ws , Perm.trans s p

  schedule-reorder : ∀ {xs ys} → xs ↭ ys → Schedule xs → Schedule ys
  schedule-reorder {xs} {ys} perm (schedule used v dates) with visits-perm perm v
  ... | new , w , p = schedule new w (subst (λ k → new ↭ days (k + k)) (↭-length perm) (Perm.trans p dates))

  peel : ∀ {d ds} → suc (length ds + length ds) ≤ d → Schedule ds → Schedule (d ∷ ds)
  peel {d} {ds} late (schedule used v dates) = schedule (suc h ∷ suc (suc h) ∷ used)
    (step (visit (s≤s z≤n) ≤-refl late
      (s≤s (≤-trans late (m≤n+m d h)))) v)
    (subst (λ k → suc h ∷ suc (suc h) ∷ used ↭ days (suc k))
      (sym (+-suc n n)) (Perm.swap (suc h) (suc (suc h)) dates))
    where n = length ds
          h = n + n

schedule-perm : ∀ {xs ys} → xs ↭ ys → Schedule xs → Schedule ys
schedule-perm = schedule-reorder

Descending : List ℕ → Set
Descending = AllPairs (λ d e → e ≤ d)

CoreTheorem : Set
CoreTheorem = ∀ ds → Descending ds → All (_≤ (length ds + length ds)) ds → Density≤1 ds → Schedule ds

reduce-to-core : CoreTheorem → DensityTheorem
reduce-to-core core ds density = schedule-perm (sort-↭ ds) (handle (sort ds)
  (Linked⇒AllPairs (λ le ge → ≤-trans ge le) (sort-↗ ds))
  (density-perm (↭-sym (sort-↭ ds)) density))
  where
  handle : ∀ ds → Descending ds → Density≤1 ds → Schedule ds
  handle [] _ _ = schedule [] done Perm.refl
  handle (d ∷ ds) (smaller Pairs.∷ ordered) den with d ≤? h
    where h = suc (length ds) + suc (length ds)
  ... | yes legal = core (d ∷ ds) (smaller Pairs.∷ ordered)
    (legal All.∷ All.map (λ le → ≤-trans le legal) smaller) den
  ... | no long = peel (≤-trans (s≤s (+-monoʳ-≤ (length ds) (n≤1+n (length ds)))) (≰⇒≥ long))
    (handle ds ordered (density-tail den))
