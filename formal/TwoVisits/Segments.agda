{-# OPTIONS --safe --without-K #-}
module TwoVisits.Segments where

open import TwoVisits.Canonical using (Layout; end; gap; row; anchors; bring)
open import TwoVisits.Thin using (rowsFrom)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.AllPairs as AP using (AllPairs)
open import Data.List.Relation.Binary.Pointwise.Base as PW using (Pointwise)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_; ↭-sym)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; trans; sym)

-- Each block carries exactly the inputs to the local allocation lemmas.
data Groups : List ℕ → List ℕ → Set where
  empty : Groups [] []
  block : ∀ h local {ds ps} → let rows = rowsFrom h (length local) in
          AllPairs _≤_ local → All (_≤ h + length local) local →
          Pointwise _≤_ rows local → Groups ds ps →
          Groups (local ++ ds) (rows ++ ps)

record Grouping (ds ps : List ℕ) : Set where
  constructor grouped
  field
    {jobs rows} : List ℕ
    chunks : Groups jobs rows
    jobs-perm : jobs ↭ ds
    rows-perm : rows ↭ ps

prefix-perm : ∀ pre {xs ys : List ℕ} → xs ↭ ys → pre ++ xs ↭ pre ++ ys
prefix-perm [] eq = eq
prefix-perm (d ∷ more) eq = Perm.prep d (prefix-perm more eq)

flush : ∀ h pre {ds ps} → AllPairs _≤_ pre → All (_≤ h + length pre) pre →
        Pointwise _≤_ (rowsFrom h (length pre)) pre → Grouping ds ps →
        Grouping (pre ++ ds) (rowsFrom h (length pre) ++ ps)
flush h pre sorted bound legal (grouped g jp rp) =
  grouped (block h pre sorted bound legal g) (prefix-perm pre jp)
          (prefix-perm (rowsFrom h (length pre)) rp)

cross-cons : ∀ {x pre ds} → All (_≤ x) ds → All (λ y → All (y ≤_) pre) ds →
             All (λ y → All (y ≤_) (x ∷ pre)) ds
cross-cons All.[] All.[] = All.[]
cross-cons (le All.∷ ls) (bound All.∷ bs) = (le All.∷ bound) All.∷ cross-cons ls bs

cross-empty : ∀ ds → All (λ y → All (y ≤_) []) ds
cross-empty [] = All.[]
cross-empty (x ∷ xs) = All.[] All.∷ cross-empty xs

-- Scan an arbitrary layout from the latest day to the earliest. 'pre'
-- is the open run in chronological order, already known to be eligible.
collect : ∀ {h ds} (layout : Layout h ds) pre D → D ≡ h + length pre →
          All (_≤ D) ds → All (_≤ D) pre → AllPairs (λ x y → y ≤ x) ds →
          All (λ y → All (y ≤_) pre) ds → AllPairs _≤_ pre →
          Pointwise _≤_ (rowsFrom h (length pre)) pre →
          Grouping (pre ++ ds) (rowsFrom h (length pre) ++ anchors layout)
collect end pre D eq _ bound _ _ sorted legal =
  flush 0 pre sorted (subst (λ v → All (_≤ v) pre) eq bound) legal
    (grouped empty Perm.refl Perm.refl)
collect (gap {t} {ds} smaller layout) pre D eq _ bound desc _ sorted legal =
  flush (suc t) pre sorted (subst (λ v → All (_≤ v) pre) eq bound) legal
    (collect layout [] t (sym (+-identityʳ t)) smaller All.[] desc (cross-empty ds) AP.[] PW.[])
collect (row {t} {d} {ds} allowed layout) pre D eq
        (bounded All.∷ bounds) top (smaller AP.∷ desc)
        (d≤pre All.∷ rest≤pre) sorted legal
  with collect layout (d ∷ pre) D (trans eq (sym (+-suc t (length pre)))) bounds
         (bounded All.∷ top) desc (cross-cons smaller rest≤pre)
         (d≤pre AP.∷ sorted) (allowed PW.∷ legal)
... | grouped g jp rp = grouped g (Perm.trans jp (↭-sym (bring d pre ds)))
    (Perm.trans rp (↭-sym (bring (suc t) (rowsFrom (suc t) (length pre)) (anchors layout))))

segment : ∀ {h ds} (layout : Layout h ds) → All (_≤ h) ds →
          AllPairs (λ x y → y ≤ x) ds → Grouping ds (anchors layout)
segment {h} {ds} layout bounded desc = collect layout [] h (sym (+-identityʳ h))
  bounded All.[] desc (cross-empty ds) AP.[] PW.[]
