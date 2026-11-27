{-# OPTIONS --safe --without-K #-}
module KVisits.ObstructionLocal where

open import KVisits.Model
open import KVisits.ObstructionCounts
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Bool.Base using (Bool; false; true; T; not; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)

-- Any other label may be replaced by X. This preserves all required visits.
data Day : Set where A B C X : Day

code : Day → ℕ
code A = 0
code B = 1
code C = 2
code X = 3

tag : ℕ → Day
tag 0 = A
tag 1 = B
tag 2 = C
tag (suc (suc (suc n))) = X

compress : Word → Word
compress w n = code (tag (w n))

hit-compress : ∀ i x → i ≤ 3 → hit i x ≤ hit i (code (tag x))
hit-compress i 0 _ = ≤-refl
hit-compress i 1 _ = ≤-refl
hit-compress i 2 _ = ≤-refl
hit-compress i 3 _ = ≤-refl
hit-compress 0 (suc (suc (suc (suc n)))) _ = z≤n
hit-compress 1 (suc (suc (suc (suc n)))) _ = z≤n
hit-compress 2 (suc (suc (suc (suc n)))) _ = z≤n
hit-compress 3 (suc (suc (suc (suc n)))) _ = z≤n
hit-compress (suc (suc (suc (suc i)))) x (s≤s (s≤s (s≤s ())))

count-compress : ∀ w i → i ≤ 3 → ∀ s n → count w i s n ≤ count (compress w) i s n
count-compress w i small s zero = z≤n
count-compress w i small s (suc n) = +-mono-≤ (hit-compress i (w s) small)
  (count-compress w i small (suc s) n)

live-compress : ∀ {k w i d} → i ≤ 3 → Live k w i d → Live k (compress w) i d
live-compress {w = w} {i} {d} small live s with live s
... | inj₁ done = inj₁ (≤-trans done (count-compress w i small 0 s))
... | inj₂ visit = inj₂ (≤-trans visit (count-compress w i small s d))

join : ∀ {b c} → T b → T c → T (b ∧ c)
join {true} p q = q

left : ∀ b c → T (b ∧ c) → T b
left true c p = tt

right : ∀ b c → T (b ∧ c) → T c
right true c p = p

clash : ∀ b → T (not b) → T b → ⊥
clash false p ()
clash true () q

positive : ℕ → Bool
positive zero = false
positive (suc n) = true

pos : ∀ {n} → 1 ≤ n → T (positive n)
pos (s≤s p) = tt

ifTrue : Bool → Bool → Bool
ifTrue false c = true
ifTrue true c = c

when : ∀ b c → T (ifTrue b c) → T b → T c
when false c yes ()
when true c yes ok = yes

table : ∀ n → (Vec Day n → Bool) → Bool
table zero p = p []
table (suc n) p = table n (λ xs → p (A ∷ xs)) ∧
  (table n (λ xs → p (B ∷ xs)) ∧ (table n (λ xs → p (C ∷ xs)) ∧ table n (λ xs → p (X ∷ xs))))

row : ∀ {n} (p : Vec Day n → Bool) → T (table n p) → ∀ xs → T (p xs)
row {0} p ok [] = ok
row {suc n} p ok (v ∷ xs) = select v
  where
  u = λ d → table n (λ ys → p (d ∷ ys))
  bcx = right (u A) _ ok
  cx = right (u B) _ bcx
  select : ∀ d → T (p (d ∷ xs))
  select A = row _ (left (u A) _ ok) xs
  select B = row _ (left (u B) _ bcx) xs
  select C = row _ (left (u C) _ cx) xs
  select X = row _ (right (u C) _ cx) xs

readDays : ∀ {n} → Vec Day n → Word
readDays [] t = 3
readDays (d ∷ ds) zero = code d
readDays (d ∷ ds) (suc t) = readDays ds t

on : Word → ℕ → ℕ → ℕ → Bool
on w i t n = positive (count w i t n)

-- Does this seven-day word satisfy every length-d window containing
-- its middle day? For A we include all four starts from the local prefix.
fourStarts : Word → ℕ → ℕ → ℕ → Bool
fourStarts w i d u = on w i u d ∧ (on w i (1 + u) d ∧
                     (on w i (2 + u) d ∧ on w i (3 + u) d))

pass : Word → ℕ → Bool
pass w u = fourStarts w 0 3 u ∧ (fourStarts w 1 4 u ∧ fourStarts w 2 4 u)

centre-test : Vec Day 6 → Bool
centre-test (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []) =
  not (pass (readDays (a ∷ b ∷ c ∷ X ∷ d ∷ e ∷ f ∷ [])) 0)

centre-table : T (table 6 centre-test)
centre-table = tt

centre : (g : ℕ → Day) (u : ℕ) → g (3 + u) ≡ X →
  T (pass (λ t → code (g t)) u) → ⊥
centre g u center valid with g (3 + u) | center
... | X | refl = clash _ (row centre-test centre-table
  (g u ∷ g (1 + u) ∷ g (2 + u) ∷ g (4 + u) ∷ g (5 + u) ∷ g (6 + u) ∷ [])) valid

-- Position after the last foreign day among the first three, or zero.
foreign? : Day → Bool
foreign? X = true
foreign? _ = false

skip : Day → Day → Day → ℕ
skip a b c with foreign? c | foreign? b | foreign? a
... | true  | _     | _     = 3
... | false | true  | _     = 2
... | false | false | true  = 1
... | false | false | false = 0

blue : ∀ d → code d ≡ 3 → d ≡ X
blue X _ = refl

no-positive-zero : ∀ {n} → suc n ≤ 0 → ⊥
no-positive-zero ()

after-early : ∀ (g : ℕ → Day) t → skip (g 0) (g 1) (g 2) ≤ t → g t ≡ X → 3 ≤ t
after-early g 0 le eq rewrite eq with foreign? (g 2) | foreign? (g 1)
... | true  | b     = ⊥-elim (no-positive-zero le)
... | false | true  = ⊥-elim (no-positive-zero le)
... | false | false = ⊥-elim (no-positive-zero le)
after-early g 1 le eq rewrite eq with foreign? (g 2)
... | true  = ⊥-elim (no-positive-zero (≤-pred le))
... | false = ⊥-elim (no-positive-zero (≤-pred le))
after-early g 2 le eq rewrite eq = ⊥-elim (no-positive-zero (≤-pred (≤-pred le)))
after-early g (suc (suc (suc n))) le eq = s≤s (s≤s (s≤s z≤n))

record Fact : Set where
  constructor fact
  field
    checked : Bool
    evidence : T checked
open Fact

infixr 4 _and_
_and_ : Fact → Fact → Fact
fact b p and fact c q = fact (b ∧ c) (join {b = b} {c = c} p q)

fact-at : ∀ w i d t → 1 ≤ count w i t d → Fact
fact-at w i d t seen = fact (on w i t d) (pos seen)

Window : Word → ℕ → ℕ → ℕ → Set
Window w i d end = ∀ t → t ≤ end → 1 ≤ count w i t d

check-four : ∀ w i d u → Window w i d (3 + u) → Fact
check-four w i d u seen =
  fact-at w i d u (seen u (+-monoˡ-≤ u z≤n)) and
  fact-at w i d (1 + u) (seen (1 + u) (+-monoˡ-≤ u (s≤s z≤n))) and
  fact-at w i d (2 + u) (seen (2 + u) (+-monoˡ-≤ u (s≤s (s≤s z≤n)))) and
  fact-at w i d (3 + u) (seen (3 + u) ≤-refl)

pass-proof : ∀ w u → Window w 0 3 (3 + u) → Window w 1 4 (3 + u) →
  Window w 2 4 (3 + u) → T (pass w u)
pass-proof w u a b c = evidence
  (check-four w 0 3 u a and check-four w 1 4 u b and check-four w 2 4 u c)
