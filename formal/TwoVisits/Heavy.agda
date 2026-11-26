{-# OPTIONS --safe --without-K #-}

module TwoVisits.Heavy where

open import Data.Nat
open import Data.Nat.Properties
open import Data.Nat.DivMod
open import Data.Nat.Divisibility.Core using (divides-refl)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; sym; subst; trans)
open ≤-Reasoning

-- The second argument is the predecessor of a positive denominator.
ceilDiv : ℕ → ℕ → ℕ
ceilDiv x b = (x + b) / suc b

ceil-covers : ∀ x b → x ≤ ceilDiv x b * suc b
ceil-covers x b = +-cancelˡ-≤ b _ _ (begin
  b + x ≡⟨ +-comm b x ⟩
  x + b ≡⟨ m≡m%n+[m/n]*n (x + b) (suc b) ⟩
  (x + b) % suc b + ceilDiv x b * suc b
    ≤⟨ +-monoˡ-≤ _ (≤-pred (m%n<n (x + b) (suc b))) ⟩
  b + ceilDiv x b * suc b ∎)

ceil-least : ∀ x b t → x ≤ t * suc b → ceilDiv x b ≤ t
ceil-least x b t bound = ≤-pred (m<n*o⇒m/o<n {n = suc t} (begin-strict
  x + b <⟨ +-mono-≤-< bound (≤-refl {suc b}) ⟩
  t * suc b + suc b ≡⟨ +-comm (t * suc b) (suc b) ⟩
  suc t * suc b ∎))

ceil-mono : ∀ b {x y} → x ≤ y → ceilDiv x b ≤ ceilDiv y b
ceil-mono b le = /-monoˡ-≤ (suc b) (+-monoˡ-≤ b le)

ceil-shift : ∀ b g x → ceilDiv (g * suc b + x) b ≡ g + ceilDiv x b
ceil-shift b g x = begin-equality
  ((g * suc b + x) + b) / suc b
    ≡⟨ cong (_/ suc b) (+-assoc (g * suc b) x b) ⟩
  (g * suc b + (x + b)) / suc b
    ≡⟨ +-distrib-/-∣ˡ (x + b) (divides-refl g) ⟩
  g * suc b / suc b + ceilDiv x b
    ≡⟨ cong (_+ ceilDiv x b) (m*n/n≡m g (suc b)) ⟩
  g + ceilDiv x b ∎

-- For a gap sequence g indexed from zero, prefix g i sums indices < i.
prefix : (ℕ → ℕ) → ℕ → ℕ
prefix g zero = 0
prefix g (suc i) = g i + prefix g i

endpoint : (g : ℕ → ℕ) (scale b i : ℕ) → ℕ
endpoint g scale b i = ceilDiv (prefix g (suc i) * scale) b

Decreasing : (ℕ → ℕ) → Set
Decreasing g = ∀ {i j} → i ≤ j → g j ≤ g i

-- The j−i summands between two prefix endpoints all dominate g(j).
prefix-between : ∀ g → Decreasing g → ∀ delta i →
  delta * g (delta + i) + prefix g (suc i) ≤ prefix g (suc (delta + i))
prefix-between g dec zero i = ≤-refl
prefix-between g dec (suc d) i = begin
  (g (suc (d + i)) + d * g (suc (d + i))) + prefix g (suc i)
    ≡⟨ +-assoc (g (suc (d + i))) (d * g (suc (d + i))) (prefix g (suc i)) ⟩
  g (suc (d + i)) + (d * g (suc (d + i)) + prefix g (suc i))
    ≤⟨ +-monoʳ-≤ (g (suc (d + i))) (+-monoˡ-≤ (prefix g (suc i)) (*-monoʳ-≤ d (dec (n≤1+n (d + i))))) ⟩
  g (suc (d + i)) + (d * g (d + i) + prefix g (suc i))
    ≤⟨ +-monoʳ-≤ (g (suc (d + i))) (prefix-between g dec d i) ⟩
  prefix g (suc (suc (d + i))) ∎

-- Multiplying all rational quantities by scale gives β = (suc b)/scale.
-- If delta ≥ ceil β, the later interval starts at or after the earlier end.
separated : ∀ g → Decreasing g → ∀ scale b delta i →
  suc b ≤ delta * scale →
  g (delta + i) + endpoint g scale b i ≤ endpoint g scale b (delta + i)
separated g dec scale b delta i spacing = begin
  gap + endpoint g scale b i
    ≡⟨ sym (ceil-shift b gap (pre * scale)) ⟩
  ceilDiv (gap * suc b + pre * scale) b
    ≤⟨ ceil-mono b (begin
      gap * suc b + pre * scale
        ≤⟨ +-monoˡ-≤ _ (*-monoʳ-≤ gap spacing) ⟩
      gap * (delta * scale) + pre * scale
        ≡⟨ algebra gap delta scale pre ⟩
      (delta * gap + pre) * scale
        ≤⟨ *-monoˡ-≤ scale (prefix-between g dec delta i) ⟩
      prefix g (suc (delta + i)) * scale ∎) ⟩
  endpoint g scale b (delta + i) ∎
  where
  gap = g (delta + i)
  pre = prefix g (suc i)
  algebra : ∀ a b c d → a * (b * c) + d * c ≡ (b * a + d) * c
  algebra a b c d = trans (cong (_+ d * c) (trans (sym (*-assoc a b c)) (cong (_* c) (*-comm a b)))) (sym (*-distribʳ-+ c (b * a) d))

-- Endpoints stay within their own deadlines as soon as the prefix debt is
-- paid by the available budget. The finite sum discharging this condition
-- is proved below.
endpoint-eligible : ∀ g scale b i d →
  prefix g (suc i) * scale ≤ d * suc b → endpoint g scale b i ≤ d
endpoint-eligible g scale b i d = ceil-least _ b d

-- Number of marked indices among i,...,i+n−1.
countFrom : (ℕ → Bool) → ℕ → ℕ → ℕ
countFrom f i zero = 0
countFrom f i (suc n) with f i
... | true  = suc (countFrom f (suc i) n)
... | false = countFrom f (suc i) n

count-cut : ∀ (f : ℕ → Bool) m i n →
  (∀ d → m ≤ d → f (d + i) ≡ false) → countFrom f i n ≤ m
count-cut f m i zero cut = z≤n
count-cut f zero i (suc n) cut rewrite cut 0 z≤n =
  count-cut f 0 (suc i) n (λ d _ → trans (cong f (+-suc d i)) (cut (suc d) z≤n))
count-cut f (suc m) i (suc n) cut with f i
... | true = s≤s (count-cut f m (suc i) n
  (λ d le → trans (cong f (+-suc d i)) (cut (suc d) (s≤s le))))
... | false = m≤n⇒m≤1+n (count-cut f m (suc i) n
  (λ d le → trans (cong f (+-suc d i)) (cut (suc d) (s≤s le))))

false-if-impossible : (b : Bool) → (b ≡ true → ⊥) → b ≡ false
false-if-impossible true bad = ⊥-elim (bad refl)
false-if-impossible false bad = refl

-- Pairwise distance of two hits is < k. Counting starts at any index i.
bounded-diameter : ∀ f k i n →
  (∀ a d → k ≤ d → f a ≡ true → f (d + a) ≡ true → ⊥) →
  countFrom f i n ≤ k
bounded-diameter f k i zero apart = z≤n
bounded-diameter f k i (suc n) apart with f i in eq
... | false = bounded-diameter f k (suc i) n apart
... | true with k
...   | zero = ⊥-elim (apart i 0 z≤n eq eq)
...   | suc l = s≤s (count-cut f l (suc i) n λ d le →
  trans (cong f (+-suc d i))
        (false-if-impossible (f (suc d + i)) (apart i (suc d) (s≤s le) eq)))

-- Translate both endpoints by offset (in the application offset = D).
-- This represents negative v = day−D without any truncated subtraction.
active : ℕ → ℕ → ℕ → ℕ → Bool
active offset day e g with offset + e ≤? day + g | day <? offset + e
... | yes _ | yes _ = true
... | _     | _     = false

active-sound : ∀ offset day e g → active offset day e g ≡ true →
  (offset + e ≤ day + g) × (day < offset + e)
active-sound offset day e g with offset + e ≤? day + g | day <? offset + e
... | yes l | yes r = λ _ → l , r
... | yes l | no  r = λ ()
... | no  l | yes r = λ ()
... | no  l | no  r = λ ()

bounded-overlap : ∀ g → Decreasing g → ∀ q b offset day i n →
  countFrom (λ j → active offset day (endpoint g (suc q) b j) (g j)) i n
    ≤ ceilDiv (suc b) q
bounded-overlap g dec q b offset day i n = bounded-diameter hits k i n apart
  where
  k = ceilDiv (suc b) q
  e = endpoint g (suc q) b
  hits = λ j → active offset day (e j) (g j)
  reorder : ∀ x y z → x + (y + z) ≡ (x + z) + y
  reorder x y z = trans (cong (x +_) (+-comm y z)) (sym (+-assoc x z y))
  apart : ∀ a d → k ≤ d → hits a ≡ true → hits (d + a) ≡ true → ⊥
  apart a d k≤d a-hit j-hit with active-sound offset day (e a) (g a) a-hit |
                                 active-sound offset day (e j) (g j) j-hit
    where j = d + a
  ... | _ , before | after , _ = <-irrefl refl (<-≤-trans
    (+-monoˡ-< (g j) before)
    (begin
      (offset + e a) + g j ≡⟨ sym (reorder offset (g j) (e a)) ⟩
      offset + (g j + e a) ≤⟨ +-monoʳ-≤ offset
        (separated g dec (suc q) b d a
          (≤-trans (ceil-covers (suc b) q) (*-monoˡ-≤ (suc q) k≤d))) ⟩
      offset + e j ≤⟨ after ⟩
      day + g j ∎))
    where j = d + a

-- An exact integer weight w(j) represents 1/d(j) when d(j)w(j)=scale.
-- Therefore the scaled gap budget accumulated up to i suffices to pay for
-- every earlier gap at the current (largest) deadline.
prefix-budget : ∀ (g w d : ℕ → ℕ) (scale target n : ℕ) →
  (∀ j → j < n → d j ≤ target) →
  (∀ j → j < n → d j * w j ≡ scale) →
  prefix g n * scale ≤ target * prefix (λ j → g j * w j) n
prefix-budget g w d S target zero before exact
  rewrite *-zeroʳ target = z≤n
prefix-budget g w d S target (suc n) before exact = begin
  (g n + prefix g n) * S
    ≡⟨ *-distribʳ-+ S (g n) (prefix g n) ⟩
  g n * S + prefix g n * S
    ≤⟨ +-mono-≤ head (prefix-budget g w d S target n
      (λ j lt → before j (m≤n⇒m≤1+n lt))
      (λ j lt → exact j (m≤n⇒m≤1+n lt))) ⟩
  target * (g n * w n) + target * prefix (λ j → g j * w j) n
    ≡⟨ sym (*-distribˡ-+ target (g n * w n) (prefix (λ j → g j * w j) n)) ⟩
  target * prefix (λ j → g j * w j) (suc n) ∎
  where
  head = begin
    g n * S ≡⟨ cong (g n *_) (sym (exact n ≤-refl)) ⟩
    g n * (d n * w n) ≡⟨ sym (*-assoc (g n) (d n) (w n)) ⟩
    (g n * d n) * w n ≡⟨ cong (_* w n) (*-comm (g n) (d n)) ⟩
    (d n * g n) * w n ≡⟨ *-assoc (d n) (g n) (w n) ⟩
    d n * (g n * w n) ≤⟨ *-monoˡ-≤ (g n * w n) (before n ≤-refl) ⟩
    target * (g n * w n) ∎

eligible-from-weights : ∀ (g w d : ℕ → ℕ) (S b i : ℕ) →
  (∀ j → j ≤ i → d j ≤ d i) →
  (∀ j → j ≤ i → d j * w j ≡ S) →
  prefix (λ j → g j * w j) (suc i) ≤ suc b →
  endpoint g S b i ≤ d i
eligible-from-weights g w d S b i before exact budget =
  endpoint-eligible g S b i (d i) (≤-trans
    (prefix-budget g w d S (d i) (suc i)
      (λ j lt → before j (≤-pred lt)) (λ j lt → exact j (≤-pred lt)))
    (*-monoʳ-≤ (d i) budget))

-- Each large gap contributes at least B units after multiplication by W.
prefix-large : ∀ g W B n → (∀ j → j < n → B ≤ g j * W) →
  n * B ≤ prefix g n * W
prefix-large g W B zero large = z≤n
prefix-large g W B (suc n) large = begin
  B + n * B
    ≤⟨ +-mono-≤ (large n ≤-refl)
       (prefix-large g W B n (λ j lt → large j (m≤n⇒m≤1+n lt))) ⟩
  g n * W + prefix g n * W ≡⟨ sym (*-distribʳ-+ W (g n) (prefix g n)) ⟩
  prefix g (suc n) * W ∎

swap-product : ∀ a b c → (a * b) * c ≡ (a * c) * b
swap-product a b c = trans (*-assoc a b c)
  (trans (cong (a *_) (*-comm b c)) (sym (*-assoc a c b)))

endpoint-rank : ∀ g S W b i →
  (∀ j → j ≤ i → suc b ≤ g j * W) →
  suc i * S ≤ endpoint g S b i * W
endpoint-rank g S W b i large = *-cancelʳ-≤ _ _ (suc b) (begin
  (suc i * S) * suc b ≡⟨ swap-product (suc i) S (suc b) ⟩
  (suc i * suc b) * S
    ≤⟨ *-monoˡ-≤ S (prefix-large g W (suc b) (suc i)
                    (λ j lt → large j (≤-pred lt))) ⟩
  (pre * W) * S ≡⟨ swap-product pre W S ⟩
  (pre * S) * W ≤⟨ *-monoˡ-≤ W (ceil-covers (pre * S) b) ⟩
  (e * suc b) * W ≡⟨ swap-product e (suc b) W ⟩
  (e * W) * suc b ∎)
  where
  pre = prefix g (suc i)
  e = endpoint g S b i

endpoint-strict : ∀ g S b i → suc b ≤ g (suc i) * S →
  endpoint g S b i < endpoint g S b (suc i)
endpoint-strict g S b i substantial = begin
  1 + endpoint g S b i ≡⟨ sym (ceil-shift b 1 (pre * S)) ⟩
  ceilDiv (1 * suc b + pre * S) b
    ≤⟨ ceil-mono b (begin
       1 * suc b + pre * S ≡⟨ cong (_+ pre * S) (*-identityˡ (suc b)) ⟩
       suc b + pre * S ≤⟨ +-monoˡ-≤ (pre * S) substantial ⟩
       g (suc i) * S + pre * S ≡⟨ sym (*-distribʳ-+ S (g (suc i)) pre) ⟩
       prefix g (suc (suc i)) * S ∎) ⟩
  endpoint g S b (suc i) ∎
  where pre = prefix g (suc i)
