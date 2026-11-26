{-# OPTIONS --safe --without-K #-}

module TwoVisits.Calendar where

open import TwoVisits.Hall using
  (count≤; count-cons-no; count-cons-yes; count-all; count-permutation; prefixHall-through)
open import TwoVisits.Model using (days; Visits; done; step; visit; Schedule; schedule)
open import Data.List.Base using (List; []; _∷_; _++_; length; zipWith)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (↭-length; All-resp-↭; shift; ++⁺ˡ)
open import Data.List.Relation.Binary.Pointwise.Base as PW using (Pointwise)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁻ʳ)
open import Data.List.Relation.Unary.AllPairs as Pairs using (AllPairs)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using
  (_≤?_; ≤-refl; ≤-trans; ≤-antisym; ≤-pred; m≤n⇒m≤1+n; ≰⇒>; ≰⇒≥;
   ≤∧≢⇒<; >⇒≢; m≤n+m; +-cancelˡ-≤; +-cancelˡ-≡)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (yes; no)

private
  days-length : ∀ n → length (days n) ≡ n
  days-length zero = refl
  days-length (suc n) = cong suc (days-length n)

  days-bounded : ∀ n → All (_≤ n) (days n)
  days-bounded zero = All.[]
  days-bounded (suc n) = ≤-refl All.∷ All.map m≤n⇒m≤1+n (days-bounded n)

  days-positive : ∀ n → All (0 <_) (days n)
  days-positive zero = All.[]
  days-positive (suc n) = s≤s z≤n All.∷ days-positive n

  days-distinct : ∀ n → AllPairs _≢_ (days n)
  days-distinct zero = Pairs.[]
  days-distinct (suc n) = All.map (λ le → >⇒≢ (s≤s le)) (days-bounded n) Pairs.∷ days-distinct n

  unique-perm : ∀ {xs ys : List ℕ} → xs ↭ ys → AllPairs _≢_ xs → AllPairs _≢_ ys
  unique-perm Perm.refl p = p
  unique-perm (Perm.prep x q) (h Pairs.∷ t) = All-resp-↭ q h Pairs.∷ unique-perm q t
  unique-perm (Perm.swap x y q) ((xy All.∷ xz) Pairs.∷ yz Pairs.∷ zs) =
    ((λ e → xy (sym e)) All.∷ All-resp-↭ q yz) Pairs.∷ All-resp-↭ q xz Pairs.∷ unique-perm q zs
  unique-perm (Perm.trans q r) p = unique-perm r (unique-perm q p)

  count-days : ∀ {u} n → u ≤ n → count≤ u (days n) ≡ u
  count-days {zero} zero le = refl
  count-days {u} (suc n) le = decide (suc n ≤? u)
    where
    decide : Relation.Nullary.Dec (suc n ≤ u) → count≤ u (days (suc n)) ≡ u
    decide (yes ge) rewrite ≤-antisym le ge =
      trans (count-all (days-bounded (suc n))) (days-length (suc n))
    decide (no ng) = trans (count-cons-no (days n) ng) (count-days n (≤-pred (≰⇒> ng)))

  count-append : ∀ u xs ys → count≤ u (xs ++ ys) ≡ count≤ u xs + count≤ u ys
  count-append u [] ys = refl
  count-append u (x ∷ xs) ys with x ≤? u
  ... | yes _ = cong suc (count-append u xs ys)
  ... | no  _ = count-append u xs ys

  lengths : ∀ {xs ys} → Pointwise _≤_ xs ys → length xs ≡ length ys
  lengths PW.[] = refl
  lengths (_ PW.∷ rest) = cong suc (lengths rest)

  cutoff-length : ∀ {ps ds} → Pointwise _≤_ ps ds → length (zipWith _+_ ps ds) ≡ length ds
  cutoff-length PW.[] = refl
  cutoff-length (_ PW.∷ rest) = cong suc (cutoff-length rest)

  -- Turn the matched slots and reservations into chronological pairs.
  collect : ∀ {ps ds ts} → Pointwise _≤_ ps ds → Pointwise _≤_ ts (zipWith _+_ ps ds) →
    All (0 <_) (ps ++ ts) → AllPairs _≢_ (ps ++ ts) →
    Σ (List ℕ) λ used → Visits ds used × (used ↭ ps ++ ts)
  collect PW.[] PW.[] All.[] Pairs.[] = [] , done , Perm.refl
  collect {p ∷ ps} {d ∷ ds} {t ∷ ts} (eligible PW.∷ es) (timely PW.∷ ts≤)
    pos unique with All-resp-↭ moved pos | unique-perm moved unique
    where moved = Perm.prep p (shift t ps ts)
  ... | hp All.∷ ht All.∷ rest-pos
      | (pt All.∷ _) Pairs.∷ _ Pairs.∷ rest-uniq
      with collect es ts≤ rest-pos rest-uniq | p ≤? t
  ...   | used , visits , calendar | yes p≤t = _ ,
      step (visit hp (≤∧≢⇒< p≤t pt) eligible timely) visits ,
      Perm.trans (Perm.prep p (Perm.prep t calendar)) (Perm.prep p (↭-sym (shift t ps ts)))
  ...   | used , visits , calendar | no p≰t = _ ,
      step (visit ht (≰⇒> p≰t) (≤-trans (≰⇒≥ p≰t) eligible)
                  (≤-trans eligible (m≤n+m d t))) visits ,
      Perm.trans (Perm.swap t p calendar) (Perm.prep p (↭-sym (shift t ps ts)))

-- The dates are a partition of the complete calendar. No distinctness,
-- positivity, or length-of-slots hypothesis is required separately.
calendar-schedule : (ds rows slots : List ℕ) → Pointwise _≤_ rows ds →
  rows ++ slots ↭ days (length ds + length ds) →
  (∀ u → u ≤ length ds + length ds →
         count≤ u rows + count≤ u (zipWith _+_ rows ds) ≤ u) → Schedule ds
calendar-schedule ds rows slots eligible partition bounds
  with prefixHall-through horizon slots cutoffs same-length slot-bounds prefix
  where
  n = length ds
  horizon = n + n
  cutoffs = zipWith _+_ rows ds
  slot-bounds = ++⁻ʳ rows (All-resp-↭ (↭-sym partition) (days-bounded horizon))
  equal-sizes : length slots ≡ n
  equal-sizes = +-cancelˡ-≡ n _ _ (trans (cong (_+ length slots) (sym (lengths eligible)))
    (trans (sym (length-++ rows)) (trans (↭-length partition) (days-length horizon))))
  same-length = trans equal-sizes (sym (cutoff-length eligible))
  prefix : ∀ u → u ≤ horizon → count≤ u cutoffs ≤ count≤ u slots
  prefix u in-range = +-cancelˡ-≤ (count≤ u rows) _ _
    (subst (count≤ u rows + count≤ u cutoffs ≤_)
      (sym (trans (sym (count-append u rows slots))
            (trans (count-permutation u partition) (count-days horizon in-range))))
      (bounds u in-range))
... | matched , perm , fits with collect eligible fits
    (All-resp-↭ (↭-sym calendar) (days-positive _))
    (unique-perm (↭-sym calendar) (days-distinct _))
  where calendar = Perm.trans (++⁺ˡ rows perm) partition
...   | used , visits , pair-perm =
  schedule used visits (Perm.trans pair-perm (Perm.trans (++⁺ˡ rows perm) partition))

-- Every initial segment ending in the calendar contains exactly u days.
calendar-count : ∀ {u} n → u ≤ n → count≤ u (days n) ≡ u
calendar-count = count-days
