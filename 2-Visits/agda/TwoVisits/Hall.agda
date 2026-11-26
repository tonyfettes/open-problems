{-# OPTIONS --safe --without-K #-}

module TwoVisits.Hall where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm
  using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (↭-length)
open import Data.List.Relation.Binary.Pointwise.Base as PW using (Pointwise)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.Linked as Linked using (Linked)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using
  (_≤?_; ≤-refl; ≤-trans; ≤-pred; ≤-decTotalOrder; suc-injective; ≰⇒≥;
   ≤∧≢⇒<; ≰⇒>; ∸-monoˡ-≤; m+n∸m≡n; m∸n≤m)
open import Data.List.Sort ≤-decTotalOrder using (sort; sort-↗; sort-↭)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as Eq using
  (_≡_; _≢_; refl; cong; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_; yes; no)

-- Count all entries on or before u; the list can be in any order.
count≤ : ℕ → List ℕ → ℕ
count≤ u [] = 0
count≤ u (x ∷ xs) with x ≤? u
... | yes _ = suc (count≤ u xs)
... | no  _ = count≤ u xs

count-cons-yes : ∀ {x u} xs → x ≤ u → count≤ u (x ∷ xs) ≡ suc (count≤ u xs)
count-cons-yes {x} {u} xs x≤u with x ≤? u
... | yes _ = refl
... | no ¬x≤u = ⊥-elim (¬x≤u x≤u)

count-cons-no : ∀ {x u} xs → ¬ (x ≤ u) → count≤ u (x ∷ xs) ≡ count≤ u xs
count-cons-no {x} {u} xs ¬x≤u with x ≤? u
... | yes x≤u = ⊥-elim (¬x≤u x≤u)
... | no _ = refl

count-permutation : ∀ u {xs ys} → xs ↭ ys → count≤ u xs ≡ count≤ u ys
count-permutation u Perm.refl = refl
count-permutation u (Perm.prep x p) with x ≤? u
... | yes _ = cong suc (count-permutation u p)
... | no _ = count-permutation u p
count-permutation u (Perm.swap {xs} {ys} x y p) with x ≤? u | y ≤? u
... | yes x≤u | yes y≤u
  rewrite count-cons-yes xs y≤u | count-cons-yes ys x≤u = cong suc (cong suc (count-permutation u p))
... | yes x≤u | no y≰u
  rewrite count-cons-no xs y≰u | count-cons-yes ys x≤u = cong suc (count-permutation u p)
... | no x≰u | yes y≤u
  rewrite count-cons-yes xs y≤u | count-cons-no ys x≰u = cong suc (count-permutation u p)
... | no x≰u | no y≰u
  rewrite count-cons-no xs y≰u | count-cons-no ys x≰u = count-permutation u p
count-permutation u (Perm.trans p q) = trans (count-permutation u p) (count-permutation u q)

-- Sorted tails contain no entry before their head.
before-head : ∀ {u x xs} → ¬ (x ≤ u) → Linked _≤_ (x ∷ xs) → count≤ u (x ∷ xs) ≡ 0
before-head {u} {x} {[]} x≰u Linked.[-] = count-cons-no [] x≰u
before-head {u} {x} {y ∷ ys} x≰u (x≤y Linked.∷ rest) =
  trans (count-cons-no (y ∷ ys) x≰u) (before-head (λ y≤u → x≰u (≤-trans x≤y y≤u)) rest)

head-fits : ∀ {s c ss cs} → Linked _≤_ (s ∷ ss) →
  count≤ c (c ∷ cs) ≤ count≤ c (s ∷ ss) → s ≤ c
head-fits {s} {c} {ss} {cs} ordered cap = decide (s ≤? c)
  where
  decide : Relation.Nullary.Dec (s ≤ c) → s ≤ c
  decide (yes s≤c) = s≤c
  decide (no s≰c) = impossible (subst₂ _≤_ (count-cons-yes cs (≤-refl {x = c}))
                                 (before-head s≰c ordered) cap)
    where impossible : ∀ {n} → suc n ≤ 0 → s ≤ c
          impossible ()

-- Removing the smallest slot and cutoff preserves every prefix inequality.
tail-capacity : ∀ {s c ss cs} → s ≤ c → Linked _≤_ (c ∷ cs) →
  (∀ u → count≤ u (c ∷ cs) ≤ count≤ u (s ∷ ss)) →
  ∀ u → count≤ u cs ≤ count≤ u ss
tail-capacity {s} {c} {ss} {cs} s≤c ordered cap u = decide (c ≤? u)
  where
  decide : Relation.Nullary.Dec (c ≤ u) → count≤ u cs ≤ count≤ u ss
  decide (yes c≤u) = ≤-pred (subst₂ _≤_ (count-cons-yes cs c≤u)
                            (count-cons-yes ss (≤-trans s≤c c≤u)) (cap u))
  decide (no c≰u) = subst (_≤ count≤ u ss)
    (trans (sym (before-head c≰u ordered)) (count-cons-no cs c≰u)) z≤n

hall-sorted : ∀ {slots cutoffs} → Linked _≤_ slots → Linked _≤_ cutoffs →
  length slots ≡ length cutoffs →
  (∀ u → count≤ u cutoffs ≤ count≤ u slots) → Pointwise _≤_ slots cutoffs
hall-sorted {[]} {[]} _ _ _ _ = PW.[]
hall-sorted {[]} {_ ∷ _} _ _ () _
hall-sorted {_ ∷ _} {[]} _ _ () _
hall-sorted {s ∷ ss} {c ∷ cs} so co len cap =
  fit PW.∷ hall-sorted (Linked.tail so) (Linked.tail co) (suc-injective len)
                       (tail-capacity fit co cap)
  where fit = head-fits so (cap c)

Matching : List ℕ → List ℕ → Set
Matching slots cutoffs = Σ (List ℕ) λ matched → (matched ↭ slots) × Pointwise _≤_ matched cutoffs

-- Undoing the sort of the cutoffs only permutes their matched slots.
reorder : ∀ {slots xs ys} → xs ↭ ys → Pointwise _≤_ slots xs → Matching slots ys
reorder Perm.refl pairs = _ , Perm.refl , pairs
reorder (Perm.prep x p) (pair PW.∷ pairs) with reorder p pairs
... | ms , q , ps = _ , Perm.prep _ q , pair PW.∷ ps
reorder (Perm.swap x y p) (first PW.∷ second PW.∷ pairs) with reorder p pairs
... | ms , q , ps = _ , Perm.swap _ _ q , second PW.∷ first PW.∷ ps
reorder (Perm.trans p q) pairs with reorder p pairs
... | ms , a , ps with reorder q ps
...   | ns , b , qs = ns , Perm.trans b a , qs

prefixHall : (slots cutoffs : List ℕ) → length slots ≡ length cutoffs →
  (∀ u → count≤ u cutoffs ≤ count≤ u slots) → Matching slots cutoffs
prefixHall slots cutoffs len capacity with reorder cuts-perm sorted-pairs
  where
  cuts-perm = sort-↭ cutoffs
  slots-perm = sort-↭ slots
  sorted-cap : ∀ u → count≤ u (sort cutoffs) ≤ count≤ u (sort slots)
  sorted-cap u rewrite count-permutation u cuts-perm | count-permutation u slots-perm = capacity u
  sorted-pairs = hall-sorted (sort-↗ slots) (sort-↗ cutoffs)
    (trans (↭-length slots-perm) (trans len (sym (↭-length cuts-perm)))) sorted-cap
... | matched , p , pairs = matched , Perm.trans p (sort-↭ slots) , pairs

count-bounded : ∀ u xs → count≤ u xs ≤ length xs
count-bounded u [] = z≤n
count-bounded u (x ∷ xs) with x ≤? u
... | yes _ = s≤s (count-bounded u xs)
... | no  _ = Nat.m≤n⇒m≤1+n (count-bounded u xs)
  where import Data.Nat.Properties as Nat

count-all : ∀ {u xs} → All (_≤ u) xs → count≤ u xs ≡ length xs
count-all All.[] = refl
count-all {xs = x ∷ xs} (x≤u All.∷ rest) =
  trans (count-cons-yes xs x≤u) (cong suc (count-all rest))

prefixHall-through : (last : ℕ) (slots cutoffs : List ℕ) → length slots ≡ length cutoffs →
  All (_≤ last) slots →
  (∀ u → u ≤ last → count≤ u cutoffs ≤ count≤ u slots) → Matching slots cutoffs
prefixHall-through last slots cutoffs len all≤last until = prefixHall slots cutoffs len capacity
  where
  capacity : ∀ u → count≤ u cutoffs ≤ count≤ u slots
  capacity u with u ≤? last
  ... | yes within = until u within
  ... | no beyond = subst (count≤ u cutoffs ≤_)
    (trans (sym len) (sym (count-all (All.map (λ le → ≤-trans le (≰⇒≥ beyond)) all≤last))))
    (count-bounded u cutoffs)

-- A matched slot can precede its reservation. Order the two distinct
-- dates chronologically, then both the first-visit and gap bounds hold.
valid-pair : (p t d : ℕ) → p ≢ t → p ≤ d → t ≤ p + d →
  (p < t × p ≤ d × t ∸ p ≤ d) ⊎ (t < p × t ≤ d × p ∸ t ≤ d)
valid-pair p t d different eligible timely with p ≤? t
... | yes p≤t = inj₁ (≤∧≢⇒< p≤t different , eligible ,
    subst (t ∸ p ≤_) (m+n∸m≡n p d) (∸-monoˡ-≤ p timely))
... | no  p≰t = inj₂ (≰⇒> p≰t , ≤-trans (≰⇒≥ p≰t) eligible , ≤-trans (m∸n≤m p t) eligible)
