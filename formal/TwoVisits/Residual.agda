{-# OPTIONS --safe --without-K #-}
module TwoVisits.Residual where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.AllPairs as Pairs using (AllPairs)
open import Data.List.Relation.Binary.Pointwise.Base as PW using (Pointwise)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; subst)
open import Relation.Nullary using (yes; no)
open import TwoVisits.Thin using (rowsFrom)

-- A single extraction. The leftover list stays in its original order.
data Pick (p : ℕ) : List ℕ → List ℕ → Set where
  first : ∀ {xs} → Pick p (p ∷ xs) xs
  later : ∀ {x xs ys} → Pick p xs ys → Pick p (x ∷ xs) (x ∷ ys)

data Select : List ℕ → List ℕ → List ℕ → Set where
  done : ∀ {xs} → Select [] xs xs
  step : ∀ {p ps xs ys zs} → Pick p xs ys → Select ps ys zs → Select (p ∷ ps) xs zs

pick-at : ∀ {p xs} → p ∈ xs → ∃ λ ys → Pick p xs ys
pick-at (here refl) = _ , first
pick-at (there at) with pick-at at
... | _ , rm = _ , later rm

survives : ∀ {p q xs ys} → Pick p xs ys → p ≢ q → q ∈ xs → q ∈ ys
survives first neq (here eq) = ⊥-elim (neq (sym eq))
survives first neq (there at) = at
survives (later rm) neq (here eq) = here eq
survives (later rm) neq (there at) = there (survives rm neq at)

extract : ∀ {ps xs} → AllPairs _≢_ ps → All (_∈ xs) ps → ∃ λ us → Select ps xs us
extract Pairs.[] All.[] = _ , done
extract (neq Pairs.∷ distinct) (at All.∷ member) with pick-at at
... | ys , rm with extract distinct (All.zipWith (λ (n , m) → survives rm n m) (neq , member))
...   | us , tail = us , step rm tail

retains-all : ∀ {P : ℕ → Set} {p xs ys} → Pick p xs ys → All P xs → All P ys
retains-all first (_ All.∷ tail) = tail
retains-all (later rm) (x All.∷ xs) = x All.∷ retains-all rm xs

retains-order : ∀ {p xs ys} → Pick p xs ys → AllPairs _≤_ xs → AllPairs _≤_ ys
retains-order first (_ Pairs.∷ ord) = ord
retains-order (later rm) (small Pairs.∷ ord) =
  retains-all rm small Pairs.∷ retains-order rm ord

pw-refl : ∀ xs → Pointwise _≤_ xs xs
pw-refl [] = PW.[]
pw-refl (x ∷ xs) = ≤-refl PW.∷ pw-refl xs

pw-trans : ∀ {xs ys zs} → Pointwise _≤_ xs ys → Pointwise _≤_ ys zs → Pointwise _≤_ xs zs
pw-trans PW.[] PW.[] = PW.[]
pw-trans (p PW.∷ ps) (q PW.∷ qs) = ≤-trans p q PW.∷ pw-trans ps qs

-- Removing any one row leaves dates componentwise no later than deleting
-- the first row. This is exactly what keeps all the lighter deadlines eligible.
after-pick : ∀ {p x xs ys} → Pick p (x ∷ xs) ys → AllPairs _≤_ (x ∷ xs) →
  Pointwise _≤_ ys xs
after-pick first ord = pw-refl _
after-pick (later {xs = []} ()) ord
after-pick (later {xs = y ∷ xs} rm) ((le All.∷ _) Pairs.∷ ord) =
  le PW.∷ after-pick rm ord

fill : ∀ {ps rows us hs} ls → Select ps rows us → Pointwise _≤_ ps hs →
  Pointwise _≤_ rows (hs ++ ls) → AllPairs _≤_ rows → Pointwise _≤_ us ls
fill ls done PW.[] eligible ord = eligible
fill ls (step rm rest) (ok PW.∷ oks) (_ PW.∷ es) ord =
  fill ls rest oks (pw-trans (after-pick rm ord) es) (retains-order rm ord)

pick-perm : ∀ {p xs ys} → Pick p xs ys → xs ↭ p ∷ ys
pick-perm first = Perm.refl
pick-perm (later {x} rm) = Perm.trans (Perm.prep x (pick-perm rm)) (Perm.swap _ _ Perm.refl)

select-perm : ∀ {ps rows us} → Select ps rows us → rows ↭ ps ++ us
select-perm done = Perm.refl
select-perm (step {p} rm rest) = Perm.trans (pick-perm rm) (Perm.prep p (select-perm rest))

in-block : ∀ h m p → h < p → p ≤ h + m → p ∈ rowsFrom h m
in-block h zero p hp pend = ⊥-elim (<⇒≱ hp (subst (p ≤_) (+-identityʳ h) pend))
in-block h (suc m) p hp pend with p ≟ suc h
... | yes eq = here eq
... | no neq = there (in-block (suc h) m p (≤∧≢⇒< hp (λ eq → neq (sym eq)))
    (subst (p ≤_) (+-suc h m) pend))

rows-lower : ∀ {p} h m → p ≤ suc h → All (p ≤_) (rowsFrom h m)
rows-lower h zero le = All.[]
rows-lower h (suc m) le = le All.∷ rows-lower (suc h) m (m≤n⇒m≤1+n le)

rows-ordered : ∀ h m → AllPairs _≤_ (rowsFrom h m)
rows-ordered h zero = Pairs.[]
rows-ordered h (suc m) = rows-lower (suc h) m (n≤1+n _) Pairs.∷ rows-ordered (suc h) m

-- Given the heavy positions and their individual eligibility, find the
-- remaining positions and assign *all* smaller deficits in deadline order.
complete-assignment : ∀ h m ps hs ls → let rows = rowsFrom h m in
  AllPairs _≢_ ps → All (λ p → h < p × p ≤ h + m) ps →
  Pointwise _≤_ ps hs → Pointwise _≤_ rows (hs ++ ls) →
  ∃ λ us → (rows ↭ ps ++ us) × Pointwise _≤_ us ls
complete-assignment h m ps hs ls unique bounds heavy original
  with extract unique (All.map (λ {p} (low , high) → in-block h m p low high) bounds)
... | us , sel = us , select-perm sel , fill ls sel heavy original (rows-ordered h m)

unselected-order : ∀ {ps rows us} → Select ps rows us → AllPairs _≤_ rows → AllPairs _≤_ us
unselected-order done ord = ord
unselected-order (step rm rest) ord = unselected-order rest (retains-order rm ord)

select-rows : ∀ h m ps → AllPairs _≢_ ps → All (λ p → h < p × p ≤ h + m) ps →
  ∃ λ us → Select ps (rowsFrom h m) us
select-rows h m ps unique bounds =
  extract unique (All.map (λ {p} (low , high) → in-block h m p low high) bounds)
