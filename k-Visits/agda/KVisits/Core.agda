{-# OPTIONS --safe --without-K #-}
module KVisits.Core where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-identityʳ; ≤-refl; ≤-trans; m≤m+n; m≤n+m; m≤n⇒m≤1+n)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᵃ; _∷_ to _∷ᵃ_)
open import Data.Product.Base using (_,_)
open import Data.Nat.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym)
open import KVisits.Model
open import KVisits.CoreWords
open import Data.Nat.Base using (_≤ᵇ_)
open import Data.Nat.Properties using (≤ᵇ⇒≤)
open import Data.Bool.Base using (T)
open import Data.Unit.Base using (tt)

within : ∀ {a d} → T (a ≤ᵇ d) → a ≤ d
within = ≤ᵇ⇒≤ _ _

boundary-even : ∀ m → boundary (m * 2) ≡ m * 4
boundary-even zero = refl
boundary-even (suc m) = cong (4 +_) (boundary-even m)

boundary-odd : ∀ m → boundary (suc (m * 2)) ≡ suc (m * 4)
boundary-odd zero = refl
boundary-odd (suc m) = cong (4 +_) (boundary-odd m)

-- Even visit count, deadlines 3, 4, 4, M.
four-even : (q M : ℕ) → let m = suc q in
  suc (m * 4) ≤ M → 3 ≤ M →
  Bounded (m * 2) (3 ∷ 4 ∷ 4 ∷ M ∷ []) ((m * 2) * 4)
four-even q M first small = stream word , legal , complete
  where
  headBlock = 0 ∷ 1 ∷ 2 ∷ 0 ∷ []
  tailBlock = 1 ∷ 2 ∷ 3 ∷ []
  singles = copies q (3 ∷ []) []
  after = copies q tailBlock singles
  suffix = 3 ∷ 1 ∷ 2 ∷ 3 ∷ after
  word = copies (suc q) headBlock suffix

  size : length word ≡ (suc q * 2) * 4
  size rewrite length-copies (suc q) headBlock suffix | length-copies q tailBlock singles | length-copies q (3 ∷ []) [] = solve (q ∷ [])

  period-0 : Segment 0 3 0 headBlock 2 0
  period-0 = take refl (within tt) (pass refl (pass refl (take refl (within tt) end)))

  task-0 : Visits 0 3 (suc q * 2) 0 word
  task-0 = relax z≤n (recount {n′ = (suc q * 2)} (loop (suc q) period-0 (retired)) (solve (q ∷ [])))

  period-1 : Segment 1 4 2 headBlock 1 2
  period-1 = pass refl (take refl (within tt) (pass refl (pass refl end)))

  suffix-1 : Segment 1 4 2 tailBlock 1 2
  suffix-1 = take refl (within tt) (pass refl (pass refl end))

  task-1 : Visits 1 4 (suc q * 2) 0 word
  task-1 = relax z≤n (recount {n′ = (suc q * 2)} (loop (suc q) period-1 (skip refl (served refl (within tt) (skip refl (skip refl (loop q suffix-1 retired)))))) (solve (q ∷ [])))

  period-2 : Segment 2 4 1 headBlock 1 1
  period-2 = pass refl (pass refl (take refl (within tt) (pass refl end)))

  suffix-2 : Segment 2 4 1 tailBlock 1 1
  suffix-2 = pass refl (take refl (within tt) (pass refl end))

  task-2 : Visits 2 4 (suc q * 2) 0 word
  task-2 = relax z≤n (recount {n′ = (suc q * 2)} (loop (suc q) period-2 (skip refl (skip refl (served refl (within tt) (skip refl (loop q suffix-2 retired)))))) (solve (q ∷ [])))

  suffix-3 : Segment 3 M 0 tailBlock 1 0
  suffix-3 = pass refl (pass refl (take refl small end))

  single : Segment 3 M 0 (3 ∷ []) 1 0
  single = take refl (≤-trans (s≤s z≤n) small) end

  first-gap : suc (suc q * 4 + 0) ≤ M
  first-gap rewrite +-identityʳ (suc q * 4) = first

  tail-visits : Visits 3 M (suc (suc (q * 1 + (q * 1 + 0)))) (suc q * 4 + 0) suffix
  tail-visits = served refl first-gap (join suffix-3 (loop q suffix-3 (loop q single retired)))

  task-3 : Visits 3 M (suc q * 2) 0 word
  task-3 = recount {n′ = (suc q * 2)} (wait {xs = headBlock} (suc q) 0 (refl ∷ᵃ refl ∷ᵃ refl ∷ᵃ refl ∷ᵃ []ᵃ) tail-visits) (solve (q ∷ []))

  tasks : ∀ {i d} → At (3 ∷ 4 ∷ 4 ∷ M ∷ []) i d → Visits i d (suc q * 2) 0 word
  tasks here = task-0
  tasks (there here) = task-1
  tasks (there (there here)) = task-2
  tasks (there (there (there here))) = task-3
  tasks (there (there (there (there ()))))

  legal : Legal (suc q * 2) (3 ∷ 4 ∷ 4 ∷ M ∷ []) (stream word)
  legal p = live (tasks p)

  complete : ∀ {i d} → At (3 ∷ 4 ∷ 4 ∷ M ∷ []) i d → (suc q * 2) ≤ count (stream word) i 0 ((suc q * 2) * 4)
  complete {i} p = subst (λ L → (suc q * 2) ≤ count (stream word) i 0 L) size (finished (tasks p))

-- Odd visit count, deadlines 3, 4, 4, M.
four-odd : (q M : ℕ) → let m = suc q in
  suc (suc (m * 4)) ≤ M → 3 ≤ M →
  Bounded (suc (m * 2)) (3 ∷ 4 ∷ 4 ∷ M ∷ []) ((suc (m * 2)) * 4)
four-odd q M first small = stream word , legal , complete
  where
  headBlock = 0 ∷ 0 ∷ 1 ∷ 2 ∷ []
  tailBlock = 1 ∷ 2 ∷ 3 ∷ []
  singles = copies q (3 ∷ []) []
  after = copies (suc q) tailBlock singles
  suffix = 3 ∷ 1 ∷ 2 ∷ 3 ∷ after
  word = copies (suc q) headBlock (0 ∷ suffix)

  size : length word ≡ (suc (suc q * 2)) * 4
  size rewrite length-copies (suc q) headBlock (0 ∷ suffix) | length-copies (suc q) tailBlock singles | length-copies q (3 ∷ []) [] = solve (q ∷ [])

  period-0 : Segment 0 3 2 headBlock 2 2
  period-0 = take refl (within tt) (take refl (within tt) (pass refl (pass refl end)))

  task-0 : Visits 0 3 (suc (suc q * 2)) 0 word
  task-0 = relax z≤n (recount {n′ = (suc (suc q * 2))} (loop (suc q) period-0 (served refl (within tt) retired)) (solve (q ∷ [])))

  period-1 : Segment 1 4 1 headBlock 1 1
  period-1 = pass refl (pass refl (take refl (within tt) (pass refl end)))

  suffix-1 : Segment 1 4 2 tailBlock 1 2
  suffix-1 = take refl (within tt) (pass refl (pass refl end))

  task-1 : Visits 1 4 (suc (suc q * 2)) 0 word
  task-1 = relax z≤n (recount {n′ = (suc (suc q * 2))} (loop (suc q) period-1 (skip refl (skip refl (served refl (within tt) (skip refl (skip refl (loop (suc q) suffix-1 retired))))))) (solve (q ∷ [])))

  period-2 : Segment 2 4 0 headBlock 1 0
  period-2 = pass refl (pass refl (pass refl (take refl (within tt) end)))

  suffix-2 : Segment 2 4 1 tailBlock 1 1
  suffix-2 = pass refl (take refl (within tt) (pass refl end))

  task-2 : Visits 2 4 (suc (suc q * 2)) 0 word
  task-2 = relax z≤n (recount {n′ = (suc (suc q * 2))} (loop (suc q) period-2 (skip refl (skip refl (skip refl (served refl (within tt) (skip refl (loop (suc q) suffix-2 retired))))))) (solve (q ∷ [])))

  suffix-3 : Segment 3 M 0 tailBlock 1 0
  suffix-3 = pass refl (pass refl (take refl small end))

  single : Segment 3 M 0 (3 ∷ []) 1 0
  single = take refl (≤-trans (s≤s z≤n) small) end

  first-gap : suc (suc (suc q * 4 + 0 )) ≤ M
  first-gap rewrite +-identityʳ (suc q * 4) = first

  tail-visits : Visits 3 M (suc (suc (suc q * 1 + (q * 1 + 0)))) (suc (suc q * 4 + 0 )) suffix
  tail-visits = served refl first-gap (join suffix-3 (loop (suc q) suffix-3 (loop q single retired)))

  task-3 : Visits 3 M (suc (suc q * 2)) 0 word
  task-3 = recount {n′ = (suc (suc q * 2))} (wait {xs = headBlock} (suc q) 0 (refl ∷ᵃ refl ∷ᵃ refl ∷ᵃ refl ∷ᵃ []ᵃ) (skip refl tail-visits)) (solve (q ∷ []))

  tasks : ∀ {i d} → At (3 ∷ 4 ∷ 4 ∷ M ∷ []) i d → Visits i d (suc (suc q * 2)) 0 word
  tasks here = task-0
  tasks (there here) = task-1
  tasks (there (there here)) = task-2
  tasks (there (there (there here))) = task-3
  tasks (there (there (there (there ()))))

  legal : Legal (suc (suc q * 2)) (3 ∷ 4 ∷ 4 ∷ M ∷ []) (stream word)
  legal p = live (tasks p)

  complete : ∀ {i d} → At (3 ∷ 4 ∷ 4 ∷ M ∷ []) i d → (suc (suc q * 2)) ≤ count (stream word) i 0 ((suc (suc q * 2)) * 4)
  complete {i} p = subst (λ L → (suc (suc q * 2)) ≤ count (stream word) i 0 L) size (finished (tasks p))

-- Even visit count, deadlines 2, 3, M.
three-even : (q M : ℕ) → let m = suc q in
  suc (m * 3) ≤ M → 2 ≤ M →
  Bounded (m * 2) (2 ∷ 3 ∷ M ∷ []) ((m * 2) * 3)
three-even q M first small = stream word , legal , complete
  where
  headBlock = 0 ∷ 0 ∷ 1 ∷ []
  tailBlock = 1 ∷ 2 ∷ []
  singles = copies q (2 ∷ []) []
  after = copies q tailBlock singles
  suffix = 2 ∷ 1 ∷ 2 ∷ after
  word = copies (suc q) headBlock suffix

  size : length word ≡ (suc q * 2) * 3
  size rewrite length-copies (suc q) headBlock suffix | length-copies q tailBlock singles | length-copies q (2 ∷ []) [] = solve (q ∷ [])

  period-0 : Segment 0 2 1 headBlock 2 1
  period-0 = take refl (within tt) (take refl (within tt) (pass refl end))

  task-0 : Visits 0 2 (suc q * 2) 0 word
  task-0 = relax z≤n (recount {n′ = (suc q * 2)} (loop (suc q) period-0 (retired)) (solve (q ∷ [])))

  period-1 : Segment 1 3 0 headBlock 1 0
  period-1 = pass refl (pass refl (take refl (within tt) end))

  suffix-1 : Segment 1 3 1 tailBlock 1 1
  suffix-1 = take refl (within tt) (pass refl end)

  task-1 : Visits 1 3 (suc q * 2) 0 word
  task-1 = relax z≤n (recount {n′ = (suc q * 2)} (loop (suc q) period-1 (skip refl (served refl (within tt) (skip refl (loop q suffix-1 retired))))) (solve (q ∷ [])))

  suffix-2 : Segment 2 M 0 tailBlock 1 0
  suffix-2 = pass refl (take refl small end)

  single : Segment 2 M 0 (2 ∷ []) 1 0
  single = take refl (≤-trans (s≤s z≤n) small) end

  first-gap : suc (suc q * 3 + 0) ≤ M
  first-gap rewrite +-identityʳ (suc q * 3) = first

  tail-visits : Visits 2 M (suc (suc (q * 1 + (q * 1 + 0)))) (suc q * 3 + 0) suffix
  tail-visits = served refl first-gap (join suffix-2 (loop q suffix-2 (loop q single retired)))

  task-2 : Visits 2 M (suc q * 2) 0 word
  task-2 = recount {n′ = (suc q * 2)} (wait {xs = headBlock} (suc q) 0 (refl ∷ᵃ refl ∷ᵃ refl ∷ᵃ []ᵃ) tail-visits) (solve (q ∷ []))

  tasks : ∀ {i d} → At (2 ∷ 3 ∷ M ∷ []) i d → Visits i d (suc q * 2) 0 word
  tasks here = task-0
  tasks (there here) = task-1
  tasks (there (there here)) = task-2
  tasks (there (there (there ())))

  legal : Legal (suc q * 2) (2 ∷ 3 ∷ M ∷ []) (stream word)
  legal p = live (tasks p)

  complete : ∀ {i d} → At (2 ∷ 3 ∷ M ∷ []) i d → (suc q * 2) ≤ count (stream word) i 0 ((suc q * 2) * 3)
  complete {i} p = subst (λ L → (suc q * 2) ≤ count (stream word) i 0 L) size (finished (tasks p))

-- Odd visit count, deadlines 2, 3, M.
three-odd : (q M : ℕ) → let m = suc q in
  suc (suc (m * 3)) ≤ M → 2 ≤ M →
  Bounded (suc (m * 2)) (2 ∷ 3 ∷ M ∷ []) ((suc (m * 2)) * 3)
three-odd q M first small = stream word , legal , complete
  where
  headBlock = 0 ∷ 0 ∷ 1 ∷ []
  tailBlock = 1 ∷ 2 ∷ []
  singles = copies q (2 ∷ []) []
  after = copies (suc q) tailBlock singles
  suffix = 2 ∷ 1 ∷ 2 ∷ after
  word = copies (suc q) headBlock (0 ∷ suffix)

  size : length word ≡ (suc (suc q * 2)) * 3
  size rewrite length-copies (suc q) headBlock (0 ∷ suffix) | length-copies (suc q) tailBlock singles | length-copies q (2 ∷ []) [] = solve (q ∷ [])

  period-0 : Segment 0 2 1 headBlock 2 1
  period-0 = take refl (within tt) (take refl (within tt) (pass refl end))

  task-0 : Visits 0 2 (suc (suc q * 2)) 0 word
  task-0 = relax z≤n (recount {n′ = (suc (suc q * 2))} (loop (suc q) period-0 (served refl (within tt) retired)) (solve (q ∷ [])))

  period-1 : Segment 1 3 0 headBlock 1 0
  period-1 = pass refl (pass refl (take refl (within tt) end))

  suffix-1 : Segment 1 3 1 tailBlock 1 1
  suffix-1 = take refl (within tt) (pass refl end)

  task-1 : Visits 1 3 (suc (suc q * 2)) 0 word
  task-1 = relax z≤n (recount {n′ = (suc (suc q * 2))} (loop (suc q) period-1 (skip refl (skip refl (served refl (within tt) (skip refl (loop (suc q) suffix-1 retired)))))) (solve (q ∷ [])))

  suffix-2 : Segment 2 M 0 tailBlock 1 0
  suffix-2 = pass refl (take refl small end)

  single : Segment 2 M 0 (2 ∷ []) 1 0
  single = take refl (≤-trans (s≤s z≤n) small) end

  first-gap : suc (suc (suc q * 3 + 0 )) ≤ M
  first-gap rewrite +-identityʳ (suc q * 3) = first

  tail-visits : Visits 2 M (suc (suc (suc q * 1 + (q * 1 + 0)))) (suc (suc q * 3 + 0 )) suffix
  tail-visits = served refl first-gap (join suffix-2 (loop (suc q) suffix-2 (loop q single retired)))

  task-2 : Visits 2 M (suc (suc q * 2)) 0 word
  task-2 = recount {n′ = (suc (suc q * 2))} (wait {xs = headBlock} (suc q) 0 (refl ∷ᵃ refl ∷ᵃ refl ∷ᵃ []ᵃ) (skip refl tail-visits)) (solve (q ∷ []))

  tasks : ∀ {i d} → At (2 ∷ 3 ∷ M ∷ []) i d → Visits i d (suc (suc q * 2)) 0 word
  tasks here = task-0
  tasks (there here) = task-1
  tasks (there (there here)) = task-2
  tasks (there (there (there ())))

  legal : Legal (suc (suc q * 2)) (2 ∷ 3 ∷ M ∷ []) (stream word)
  legal p = live (tasks p)

  complete : ∀ {i d} → At (2 ∷ 3 ∷ M ∷ []) i d → (suc (suc q * 2)) ≤ count (stream word) i 0 ((suc (suc q * 2)) * 3)
  complete {i} p = subst (λ L → (suc (suc q * 2)) ≤ count (stream word) i 0 L) size (finished (tasks p))


data Parity (k : ℕ) : Set where
  even : (m : ℕ) → k ≡ m * 2 → Parity k
  odd : (m : ℕ) → k ≡ suc (m * 2) → Parity k

parity : ∀ k → Parity k
parity zero = even 0 refl
parity (suc zero) = odd 0 refl
parity (suc (suc k)) with parity k
... | even m eq = even (suc m) (cong (λ x → suc (suc x)) eq)
... | odd m eq = odd (suc m) (cong (λ x → suc (suc x)) eq)

core344 : ∀ {k M} → 2 ≤ k → suc (boundary k) ≤ M →
          Bounded k (3 ∷ 4 ∷ 4 ∷ M ∷ []) (k * 4)
core344 {k} {M} large bound with parity k
... | even zero refl = impossible large where impossible : 2 ≤ 0 → _ ; impossible ()
... | odd zero refl = impossible large where impossible : 2 ≤ 1 → _ ; impossible (s≤s ())
... | even (suc p) refl rewrite boundary-even (suc p) =
  four-even p M bound (≤-trans (s≤s (s≤s (s≤s z≤n))) bound)
... | odd (suc p) refl rewrite boundary-odd (suc p) =
  four-odd p M bound (≤-trans (s≤s (s≤s (s≤s z≤n))) bound)

core23 : ∀ {k M} → 2 ≤ k → boundary k ≤ M →
         Bounded k (2 ∷ 3 ∷ M ∷ []) (k * 3)
core23 {k} {M} large bound with parity k
... | even zero refl = impossible large where impossible : 2 ≤ 0 → _ ; impossible ()
... | odd zero refl = impossible large where impossible : 2 ≤ 1 → _ ; impossible (s≤s ())
... | even (suc p) refl rewrite boundary-even (suc p) =
  three-even p M (≤-trans (s≤s (s≤s (s≤s (s≤s (grow p))))) bound) (≤-trans (s≤s (s≤s z≤n)) bound)
  where
  grow : ∀ n → n * 3 ≤ n * 4
  grow n = *-monoʳ-≤ n (s≤s (s≤s (s≤s z≤n)))
    where open import Data.Nat.Properties using (*-monoʳ-≤)
... | odd (suc p) refl rewrite boundary-odd (suc p) =
  three-odd p M (≤-trans (s≤s (s≤s (s≤s (s≤s (s≤s (grow p)))))) bound) (≤-trans (s≤s (s≤s z≤n)) bound)
  where
  grow : ∀ n → n * 3 ≤ n * 4
  grow n = *-monoʳ-≤ n (s≤s (s≤s (s≤s z≤n)))
    where open import Data.Nat.Properties using (*-monoʳ-≤)

alone23 : (k : ℕ) → Bounded k (2 ∷ 3 ∷ []) (k * 2)
alone23 k = stream word , (λ p → live (tasks p)) , total
  where
  frame = 0 ∷ 1 ∷ []
  word = copies k frame []
  size : length word ≡ k * 2
  size rewrite length-copies k frame [] = solve (k ∷ [])
  frame-0 : Segment 0 2 1 frame 1 1
  frame-0 = take refl (within tt) (pass refl end)
  frame-1 : Segment 1 3 0 frame 1 0
  frame-1 = pass refl (take refl (within tt) end)
  tasks : ∀ {i d} → At (2 ∷ 3 ∷ []) i d → Visits i d k 0 word
  tasks here = relax z≤n (recount (loop k frame-0 retired) (solve (k ∷ [])))
  tasks (there here) = relax z≤n (recount (loop k frame-1 retired) (solve (k ∷ [])))
  tasks (there (there ()))
  total : ∀ {i d} → At (2 ∷ 3 ∷ []) i d → k ≤ count (stream word) i 0 (k * 2)
  total {i} p = subst (λ L → k ≤ count (stream word) i 0 L) size (finished (tasks p))

alone344 : (k : ℕ) → Bounded k (3 ∷ 4 ∷ 4 ∷ []) (k * 3)
alone344 k = stream word , (λ p → live (tasks p)) , total
  where
  frame = 0 ∷ 1 ∷ 2 ∷ []
  word = copies k frame []
  size : length word ≡ k * 3
  size rewrite length-copies k frame [] = solve (k ∷ [])
  frame-0 : Segment 0 3 2 frame 1 2
  frame-0 = take refl (within tt) (pass refl (pass refl end))
  frame-1 : Segment 1 4 1 frame 1 1
  frame-1 = pass refl (take refl (within tt) (pass refl end))
  frame-2 : Segment 2 4 0 frame 1 0
  frame-2 = pass refl (pass refl (take refl (within tt) end))
  tasks : ∀ {i d} → At (3 ∷ 4 ∷ 4 ∷ []) i d → Visits i d k 0 word
  tasks here = relax z≤n (recount (loop k frame-0 retired) (solve (k ∷ [])))
  tasks (there here) = relax z≤n (recount (loop k frame-1 retired) (solve (k ∷ [])))
  tasks (there (there here)) = relax z≤n (recount (loop k frame-2 retired) (solve (k ∷ [])))
  tasks (there (there (there ())))
  total : ∀ {i d} → At (3 ∷ 4 ∷ 4 ∷ []) i d → k ≤ count (stream word) i 0 (k * 3)
  total {i} p = subst (λ L → k ≤ count (stream word) i 0 L) size (finished (tasks p))
