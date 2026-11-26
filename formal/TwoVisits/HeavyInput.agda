{-# OPTIONS --safe --without-K #-}
module TwoVisits.HeavyInput where

open import Data.Nat
open import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length; take; drop; _++_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.AllPairs as Pairs using (AllPairs)
open import Data.List.Relation.Binary.Pointwise.Base as PW using (Pointwise)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
open import TwoVisits.Density using (Weights; empty; add)
open import TwoVisits.Heavy using (prefix; Decreasing)

at : ℕ → List ℕ → ℕ → ℕ
at pad [] i = pad
at pad (x ∷ xs) zero = x
at pad (x ∷ xs) (suc i) = at pad xs i

weightAt : ∀ {S ds W} → Weights S ds W → ℕ → ℕ
weightAt empty i = 0
weightAt (add {w = w} eq rest) zero = w
weightAt (add eq rest) (suc i) = weightAt rest i

gap : ℕ → List ℕ → ℕ → ℕ
gap D ds i = D ∸ at D ds i

lower-at : ∀ {x pad xs} → x ≤ pad → All (x ≤_) xs → ∀ i → x ≤ at pad xs i
lower-at end All.[] i = end
lower-at end (le All.∷ rest) zero = le
lower-at end (le All.∷ rest) (suc i) = lower-at end rest i

upper-at : ∀ {D ds} → All (_≤ D) ds → ∀ i → at D ds i ≤ D
upper-at All.[] i = ≤-refl
upper-at (le All.∷ rest) zero = le
upper-at (le All.∷ rest) (suc i) = upper-at rest i

increasing : ∀ {D ds} → All (_≤ D) ds → AllPairs _≤_ ds →
  ∀ i j → i ≤ j → at D ds i ≤ at D ds j
increasing All.[] Pairs.[] i j le = ≤-refl
increasing (_ All.∷ _) (_ Pairs.∷ _) zero zero le = ≤-refl
increasing (hd All.∷ _) (le Pairs.∷ _) zero (suc j) _ = lower-at hd le j
increasing (_ All.∷ ds) (_ Pairs.∷ os) (suc i) (suc j) (s≤s le) = increasing ds os i j le

gaps-decrease : ∀ {D ds} → All (_≤ D) ds → AllPairs _≤_ ds → Decreasing (gap D ds)
gaps-decrease {D} bounded ordered {i} {j} le = ∸-monoʳ-≤ D (increasing bounded ordered i j le)

weight-at-exact : ∀ {S ds W} D (wt : Weights S ds W) i → i < length ds →
  at D ds i * weightAt wt i ≡ S
weight-at-exact D empty i ()
weight-at-exact D (add eq tail) zero fits = eq
weight-at-exact D (add eq tail) (suc i) (s≤s fits) = weight-at-exact D tail i fits

prefix-shift : ∀ f n → prefix f (suc n) ≡ f 0 + prefix (λ j → f (suc j)) n
prefix-shift f zero = refl
prefix-shift f (suc n) = trans (cong (f (suc n) +_) (prefix-shift f n))
  (solve 3 (λ x y z → x :+ (y :+ z) := y :+ (x :+ z)) refl
    (f (suc n)) (f 0) (prefix (λ j → f (suc j)) n))

prefix-mono : ∀ f {i j} → i ≤ j → prefix f i ≤ prefix f j
prefix-mono f {i} {j} le = by-difference i (j ∸ i) (m+[n∸m]≡n le)
  where
  extend : ∀ i k → prefix f i ≤ prefix f (k + i)
  extend i zero = ≤-refl
  extend i (suc k) = ≤-trans (extend i k) (m≤n+m _ _)
  by-difference : ∀ i k → i + k ≡ j → prefix f i ≤ prefix f j
  by-difference i k eq = subst (prefix f i ≤_) (cong (prefix f) (trans (+-comm k i) eq)) (extend i k)

budget : ∀ {S ds W} D → Weights S ds W → ℕ
budget {ds = ds} D wt = prefix (λ i → gap D ds i * weightAt wt i) (length ds)

budget-identity : ∀ {S ds W} D (wt : Weights S ds W) → All (_≤ D) ds →
  length ds * S + budget D wt ≡ D * W
budget-identity D empty All.[] = sym (*-zeroʳ D)
budget-identity {S} {d ∷ ds} D (add {w = w} {total = T} eq tail) (le All.∷ bounded)
  = trans (cong (((suc (length ds)) * S) +_) (prefix-shift f (length ds)))
  (trans (solve 4 (λ s t g b → (s :+ t) :+ (g :+ b) := (s :+ g) :+ (t :+ b)) refl
    S (length ds * S) ((D ∸ d) * w) (budget D tail))
  (trans (cong₂ _+_ first (budget-identity D tail bounded)) (sym (*-distribˡ-+ D w T))))
  where
  f = λ i → gap D (d ∷ ds) i * weightAt (add eq tail) i
  first : S + (D ∸ d) * w ≡ D * w
  first = trans (cong (_+ (D ∸ d) * w) (sym eq))
    (trans (sym (*-distribʳ-+ w d (D ∸ d))) (cong (_* w) (m+[n∸m]≡n le)))

record Split (g : ℕ → ℕ) (W B m : ℕ) : Set where
  constructor split
  field
    k : ℕ
    in-range : k ≤ m
    heavy : ∀ i → i < k → B < g i * W
    light : ∀ i → k ≤ i → i < m → g i * W ≤ B

classify : ∀ g → Decreasing g → ∀ W B m → Split g W B m
classify g dec W B zero = split 0 z≤n (λ _ ()) (λ _ _ ())
classify g dec W B (suc m) with B <? g m * W
... | yes big = split (suc m) ≤-refl (λ i fits → <-≤-trans big (*-monoˡ-≤ W (dec (≤-pred fits))))
    (λ i more fits → ⊥-elim (<⇒≱ fits more))
... | no small with classify g dec W B m
...   | split k k≤m heavy light = split k (m≤n⇒m≤1+n k≤m) heavy later
  where
  later : ∀ i → k ≤ i → i < suc m → g i * W ≤ B
  later i k≤i i≤m with i <? m
  ... | yes before = light i k≤i before
  ... | no end rewrite ≤∧≮⇒≡ (≤-pred i≤m) end = ≮⇒≥ small

-- When the scaled gap budget vanishes, every individual gap vanishes.
zero-gap : ∀ {q ds W} D (wt : Weights (suc q) ds W) →
  budget D wt ≡ 0 → ∀ i → i < length ds → gap D ds i ≡ 0
zero-gap {q} {ds} D wt no-budget i in-range with weightAt wt i in at-eq
... | zero = ⊥-elim (<-irrefl refl (subst (0 <_) (sym zero-eq) (s≤s z≤n)))
  where
  zero-eq : 0 ≡ suc q
  zero-eq = trans (sym (*-zeroʳ (at D ds i))) (trans
    (cong (at D ds i *_) (sym at-eq)) (weight-at-exact D wt i in-range))
... | suc w = ≤-antisym (≤-trans once
  (subst (contribution i ≤_) no-budget (≤-trans (m≤m+n _ (prefix contribution i))
    (prefix-mono contribution in-range)))) z≤n
  where
  contribution = λ j → gap D ds j * weightAt wt j
  once : gap D ds i ≤ contribution i
  once = subst₂ _≤_ (*-identityʳ (gap D ds i)) (cong (gap D ds i *_) (sym at-eq))
    (*-monoʳ-≤ (gap D ds i) (s≤s {m = 0} {n = w} z≤n))
