{-# OPTIONS --safe --without-K #-}
module KVisits.Order where

open import Data.Nat.Base using (ℕ; suc; zero; _≤_; _+_)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_)
import Data.List.Relation.Unary.All as A
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open Perm using (_↭_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂; cong; trans; sym; subst)
open import Relation.Nullary.Decidable using (yes; no)
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import KVisits.Model
open import KVisits.Density

insert : ∀ {a x ds} → a ≤ x → SortedFrom a ds →
         Σ (List ℕ) (λ ts → SortedFrom a ts × (x ∷ ds) ↭ ts)
insert ax nil = _ , cons ax nil , Perm.refl
insert {x = x} ax (cons {d = d} ad tail) with x N.≤? d
... | yes xd = _ , cons ax (cons xd tail) , Perm.refl
... | no nx with insert (N.≰⇒≥ nx) tail
...   | ts , order , perm = _ , cons ad order , Perm.trans (Perm.swap x d Perm.refl) (Perm.prep d perm)

arrange : ∀ ds → A.All (1 ≤_) ds → Σ (List ℕ) (λ ts → SortedFrom 1 ts × ds ↭ ts)
arrange [] A.[] = [] , nil , Perm.refl
arrange (d ∷ ds) (pos A.∷ ps) with arrange ds ps
... | tmp , order , perm with insert pos order
...   | ts , ord , perm₂ = ts , ord , Perm.trans (Perm.prep d perm) perm₂

density-perm : ∀ {ds ts} → ds ↭ ts → density ds Q.≃ density ts
density-perm Perm.refl = P.≃-refl
density-perm (Perm.prep x p) = P.+-cong (P.≃-refl {recip x}) (density-perm p)
density-perm (Perm.swap {xs} {ys} x y p) = P.≃-trans (P.≃-sym (P.+-assoc (recip x) (recip y) (density xs)))
  (P.≃-trans (P.+-cong (P.+-comm (recip x) (recip y)) (density-perm p))
             (P.+-assoc (recip y) (recip x) (density ys)))
density-perm (Perm.trans p q) = P.≃-trans (density-perm p) (density-perm q)

record Reindex (xs ys : List ℕ) : Set where
  field
    rename : ℕ → ℕ
    same : ∀ i j → hit (rename i) (rename j) ≡ hit i j
    pull : ∀ {i d} → At ys i d → Σ ℕ (λ j → (rename j ≡ i) × At xs j d)

lift₁ : (ℕ → ℕ) → ℕ → ℕ
lift₁ f zero = zero
lift₁ f (suc i) = suc (f i)

lift-same : ∀ {f} → (∀ i j → hit (f i) (f j) ≡ hit i j) →
            ∀ i j → hit (lift₁ f i) (lift₁ f j) ≡ hit i j
lift-same h zero zero = refl
lift-same h zero (suc j) = refl
lift-same h (suc i) zero = refl
lift-same h (suc i) (suc j) = h i j

prepend : ∀ x {xs ys} → Reindex xs ys → Reindex (x ∷ xs) (x ∷ ys)
prepend x r = record { rename = lift₁ rename ; same = lift-same same ; pull = back }
  where
  open Reindex r
  back : ∀ {i d} → At (x ∷ _) i d → Σ ℕ (λ j → (lift₁ rename j ≡ i) × At (x ∷ _) j d)
  back here = 0 , refl , here
  back (there p) with pull p
  ... | j , refl , at = suc j , refl , there at

switch : ℕ → ℕ
switch zero = 1
switch 1 = 0
switch (suc (suc i)) = suc (suc i)

switch-same : ∀ i j → hit (switch i) (switch j) ≡ hit i j
switch-same zero zero = refl
switch-same zero 1 = refl
switch-same zero (suc (suc j)) = refl
switch-same 1 zero = refl
switch-same 1 1 = refl
switch-same 1 (suc (suc j)) = refl
switch-same (suc (suc i)) zero = refl
switch-same (suc (suc i)) 1 = refl
switch-same (suc (suc i)) (suc (suc j)) = refl

swap : ∀ {x y xs} → Reindex (x ∷ y ∷ xs) (y ∷ x ∷ xs)
swap {x} {y} {xs} = record { rename = switch ; same = switch-same ; pull = back }
  where
  back : ∀ {i d} → At (y ∷ x ∷ xs) i d → Σ ℕ (λ j → (switch j ≡ i) × At (x ∷ y ∷ xs) j d)
  back here = 1 , refl , there here
  back (there here) = 0 , refl , here
  back (there (there p)) = _ , refl , there (there p)

compose : ∀ {xs ys zs} → Reindex xs ys → Reindex ys zs → Reindex xs zs
compose {xs} {ys} {zs} a b = record
  { rename = λ i → B.rename (A'.rename i)
  ; same = λ i j → trans (B.same (A'.rename i) (A'.rename j)) (A'.same i j)
  ; pull = back }
  where
  module A' = Reindex a
  module B = Reindex b
  back : ∀ {i d} → At zs i d → Σ ℕ (λ j → (B.rename (A'.rename j) ≡ i) × At xs j d)
  back p with B.pull p
  ... | j , refl , at with A'.pull at
  ...   | l , refl , src = l , refl , src

reindex : ∀ {xs ys} → xs ↭ ys → Reindex xs ys
reindex Perm.refl = record { rename = λ i → i ; same = λ _ _ → refl ; pull = λ p → _ , refl , p }
reindex (Perm.prep x p) = prepend x (reindex p)
reindex (Perm.swap x y p) = compose swap (prepend y (prepend x (reindex p)))
reindex (Perm.trans p q) = compose (reindex p) (reindex q)

transport : ∀ {k xs ys} → xs ↭ ys → Feasible k xs → Feasible k ys
transport {k} {xs} {ys} p (w , valid) = new , proof
  where
  open Reindex (reindex p)
  new : Word
  new t = rename (w t)
  counts : ∀ i s n → count new (rename i) s n ≡ count w i s n
  counts i s zero = refl
  counts i s (suc n) = cong₂ _+_ (same i (w s)) (counts i (suc s) n)
  proof : Legal k ys new
  proof {d = d} at s with pull at
  ... | j , refl , src with valid src s
  ...   | inj₁ enough = inj₁ (subst (k ≤_) (sym (counts j 0 s)) enough)
  ...   | inj₂ seen = inj₂ (subst (1 ≤_) (sym (counts j s d)) seen)
