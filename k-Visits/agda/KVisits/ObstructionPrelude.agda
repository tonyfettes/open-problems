{-# OPTIONS --safe --without-K #-}
module KVisits.ObstructionPrelude where

open import KVisits.Model
open import KVisits.ObstructionLocal
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false; T; _∧_; _∨_)
open import Data.Unit.Base using (tt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality

-- For k=2 a task can already have finished on day two. The first five
-- days must still satisfy every window whose task has fewer than two visits.
required : Word → ℕ → ℕ → ℕ → Bool
required w i d t = (2 ≤ᵇ count w i 0 t) ∨ on w i t d

good : Word → Bool
good w = required w 0 3 0 ∧ (required w 0 3 1 ∧ (required w 0 3 2 ∧
  (required w 1 4 0 ∧ (required w 1 4 1 ∧ (required w 2 4 0 ∧ required w 2 4 1)))))

-- What the initial cut guarantees about the prefix of length s.
data Start (w : Word) : ℕ → Set where
  none : Start w 0
  first : count w 0 0 1 ≡ 0 → count w 3 0 1 ≡ 1 → Start w 1
  second : count w 0 0 2 ≡ 0 → count w 3 0 2 ≡ 1 → Start w 2

description : Word → ℕ → Bool
description w 0 = true
description w 1 = (count w 0 0 1 ≡ᵇ 0) ∧ (count w 3 0 1 ≡ᵇ 1)
description w 2 = (count w 0 0 2 ≡ᵇ 0) ∧ (count w 3 0 2 ≡ᵇ 1)
description w (suc (suc (suc j))) = false

test : Vec Day 5 → Bool
test ds@(a ∷ b ∷ c ∷ d ∷ e ∷ []) =
  ifTrue (good (readDays ds)) (description (readDays ds) (skip a b c))

certificate : T (table 5 test)
certificate = tt

left-or : ∀ b c → T b → T (b ∨ c)
left-or true c t = tt

right-or : ∀ b c → T c → T (b ∨ c)
right-or false c t = t
right-or true c t = tt

checked-window : ∀ {k} w i d → 2 ≤ k → Live k w i d → ∀ t → T (required w i d t)
checked-window w i d two live t with live t
... | inj₁ done = left-or _ (on w i t d) (≤⇒≤ᵇ (≤-trans two done))
... | inj₂ seen = right-or (2 ≤ᵇ count w i 0 t) _ (pos seen)

initial : ∀ {k} (g : ℕ → Day) → let w = λ t → code (g t) in
  2 ≤ k → Live k w 0 3 → Live k w 1 4 → Live k w 2 4 →
  Start w (skip (g 0) (g 1) (g 2))
initial {k} g two a b c = transport s (when (good v) (description v s)
  (row test certificate xs) verified)
  where
  w = λ t → code (g t)
  xs = g 0 ∷ g 1 ∷ g 2 ∷ g 3 ∷ g 4 ∷ []
  v = readDays xs
  s = skip (g 0) (g 1) (g 2)
  f : ∀ i d → Live k w i d → ∀ t → Fact
  f i d live t = fact (required w i d t) (checked-window w i d two live t)
  verified : T (good v)
  verified = Fact.evidence (f 0 3 a 0 and f 0 3 a 1 and f 0 3 a 2 and
                       f 1 4 b 0 and f 1 4 b 1 and f 2 4 c 0 and f 2 4 c 1)
  transport : ∀ t → T (description v t) → Start w t
  transport 0 info = none
  transport 1 info = first
    (≡ᵇ⇒≡ _ 0 (left (count v 0 0 1 ≡ᵇ 0) _ info))
    (≡ᵇ⇒≡ _ 1 (right (count v 0 0 1 ≡ᵇ 0) (count v 3 0 1 ≡ᵇ 1) info))
  transport 2 info = second
    (≡ᵇ⇒≡ _ 0 (left (count v 0 0 2 ≡ᵇ 0) _ info))
    (≡ᵇ⇒≡ _ 1 (right (count v 0 0 2 ≡ᵇ 0) (count v 3 0 2 ≡ᵇ 1) info))
  transport (suc (suc (suc j))) ()
