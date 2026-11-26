{-# OPTIONS --safe --without-K #-}
module TwoVisits.Density where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
  using (*-assoc; *-comm; *-zeroʳ; *-distribˡ-+; *-monoˡ-≤; *-monoʳ-≤;
         *-cancelˡ-≤; *-cancelʳ-≤; +-mono-≤; ≤-refl; ≤-trans; m≤n+m; +-suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import TwoVisits.Model using (denominator; numerator; Density≤1)

-- Each job consumes K/d units of the same integer capacity K.
data Weights (K : ℕ) : List ℕ → ℕ → Set where
  empty : Weights K [] 0
  add   : ∀ {d ds w total} → d * w ≡ K → Weights K ds total →
          Weights K (d ∷ ds) (w + total)

scale : ∀ {K ds total} (c : ℕ) → Weights K ds total → Weights (c * K) ds (c * total)
scale c empty rewrite *-zeroʳ c = empty
scale c (add {d = d} {w = w} {total = t} eq rest) rewrite *-distribˡ-+ c w t =
  add (trans (sym (*-assoc d c w))
       (trans (cong (_* w) (*-comm d c))
       (trans (*-assoc c d w) (cong (c *_) eq)))) (scale c rest)

exact : ∀ ds → Weights (denominator ds) ds (numerator ds)
exact [] = empty
exact (d ∷ ds) = add refl (scale d (exact ds))

positive-product : ∀ {ds} → All (0 <_) ds → 0 < denominator ds
positive-product [] = s≤s z≤n
positive-product {suc d ∷ ds} (s≤s _ ∷ ok) =
  ≤-trans (positive-product ok) (Data.Nat.Properties.m≤m+n (denominator ds) _)

density-tail : ∀ {d ds} → Density≤1 (d ∷ ds) → Density≤1 ds
density-tail {suc d} {ds} (s≤s _ ∷ ok , fits) = ok ,
  *-cancelˡ-≤ (suc d) (≤-trans (m≤n+m _ (denominator ds)) fits)

bounded-count : ∀ {K ds total D} → Weights K ds total → All (_≤ D) ds →
                length ds * K ≤ D * total
bounded-count {D = D} empty [] rewrite *-zeroʳ D = z≤n
bounded-count {D = D} (add {w = w} {total = t} refl rest) (d≤D ∷ ds≤D)
  rewrite *-distribˡ-+ D w t = +-mono-≤ (*-monoˡ-≤ w d≤D) (bounded-count rest ds≤D)

capacity-count : ∀ {K ds w D} → Weights (suc K) ds w → w ≤ suc K →
                 All (_≤ D) ds → length ds ≤ D
capacity-count {K} {ds} {w} {D} weights fits bounded = *-cancelʳ-≤ _ _ (suc K)
  (≤-trans (bounded-count weights bounded) (*-monoʳ-≤ D fits))

open import Data.List.Base using (_++_)
open import Data.Product.Base using (Σ; _×_)
open import Data.Nat.Properties using (+-assoc; +-comm)
open import Data.List.Relation.Binary.Permutation.Propositional as P using (_↭_)

weights-perm : ∀ {K w xs ys} → xs ↭ ys → Weights K xs w → Weights K ys w
weights-perm P.refl wt = wt
weights-perm (P.prep _ perm) (add eq wt) = add eq (weights-perm perm wt)
weights-perm {K} (P.swap x y perm) (add {w = a} ex (add {w = b} {total = c} ey wt)) =
  subst (Weights K _) (trans (sym (+-assoc b a c))
     (trans (cong (_+ c) (+-comm b a)) (+-assoc a b c))) (add ey (add ex (weights-perm perm wt)))
weights-perm (P.trans a b) wt = weights-perm b (weights-perm a wt)

split : ∀ {K ds w} xs → Weights K (xs ++ ds) w →
        Σ ℕ (λ a → Σ ℕ (λ b → Weights K xs a × Weights K ds b × (a + b ≡ w)))
split [] wt = 0 , _ , empty , wt , refl
split (x ∷ xs) (add {w = z} eq wt) with split xs wt
... | a , b , left , right , same =
  z + a , b , add eq left , right , trans (+-assoc z a b) (cong (z +_) same)
