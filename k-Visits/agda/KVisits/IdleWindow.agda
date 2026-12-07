{-# OPTIONS --safe --without-K #-}
module KVisits.IdleWindow where

open import KVisits.Model
open import KVisits.Template using (allBelow; lookupBelow)
open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation using (¬_)

private
  -- All task IDs beyond the core are indistinguishable to its four windows.
  tag : ℕ → ℕ
  tag 0 = 0
  tag 1 = 1
  tag 2 = 2
  tag 3 = 3
  tag (suc (suc (suc (suc _)))) = 4

  bounded : ∀ v → tag v < 5
  bounded 0 = s≤s z≤n
  bounded 1 = s≤s (s≤s z≤n)
  bounded 2 = s≤s (s≤s (s≤s z≤n))
  bounded 3 = s≤s (s≤s (s≤s (s≤s z≤n)))
  bounded (suc (suc (suc (suc _)))) = N.≤-refl

  same : ∀ i v → i < 4 → (i ≡ᵇ v) ≡ (i ≡ᵇ tag v)
  same i 0 _ = refl
  same i 1 _ = refl
  same i 2 _ = refl
  same i 3 _ = refl
  same 0 (suc (suc (suc (suc _)))) _ = refl
  same 1 (suc (suc (suc (suc _)))) _ = refl
  same 2 (suc (suc (suc (suc _)))) _ = refl
  same 3 (suc (suc (suc (suc _)))) _ = refl
  same (suc (suc (suc (suc _)))) _ (s≤s (s≤s (s≤s (s≤s ()))))

  segment : Word → ℕ → ℕ → List ℕ
  segment w s zero = []
  segment w s (suc n) = tag (w s) ∷ segment w (suc s) n

  -- A window wholly contained in the segment must contain its task.
  window : ℕ → ℕ → List ℕ → Bool
  window i zero xs = false
  window i (suc d) [] = true
  window i (suc d) (x ∷ xs) = if i ≡ᵇ x then true else window i d xs

  window-proof : ∀ w i d s n → i < 4 → 1 ≤ count w i s d →
                 T (window i d (segment w s n))
  window-proof w i zero s n small ()
  window-proof w i (suc d) s zero small seen = tt
  window-proof w i (suc d) s (suc n) small seen
    rewrite same i (w s) small with i ≡ᵇ tag (w s)
  ... | true = tt
  ... | false = window-proof w i d (suc s) n small seen

  valid : List ℕ → Bool
  valid xs = window 0 3 xs ∧ (window 1 4 xs ∧ (window 2 7 xs ∧ window 3 9 xs))

  both : ∀ b c → T b → T c → T (b ∧ c)
  both true c _ ok = ok

  core = 3 ∷ 4 ∷ 7 ∷ 9 ∷ []

  Windows : Word → Set
  Windows w = ∀ {i d} → At core i d → ∀ s → 1 ≤ count w i s d

  valid-proof : ∀ w → Windows w → ∀ s n → T (valid (segment w s n))
  valid-proof w ok s n = both _ _ a (both _ _ b (both _ _ c e))
    where
    a = window-proof w 0 3 s n (s≤s z≤n) (ok here s)
    b = window-proof w 1 4 s n (s≤s (s≤s z≤n)) (ok (there here) s)
    c = window-proof w 2 7 s n (s≤s (s≤s (s≤s z≤n))) (ok (there (there here)) s)
    e = window-proof w 3 9 s n N.≤-refl (ok (there (there (there here))) s)

  -- Prepend the eleven days from right to left. Discard a branch as soon
  -- as a complete deadline window is missed. Day six must be a foreign ID.
  choices : ℕ → (ℕ → Bool) → Bool
  choices n branch with n N.≟ 5
  ... | yes _ = branch 4
  ... | no _ = allBelow 5 branch

  choose : ∀ n branch v → (n ≡ 5 → tag v ≡ 4) →
           T (choices n branch) → T (branch (tag v))
  choose n branch v forced cert with n N.≟ 5
  ... | yes eq rewrite forced eq = cert
  ... | no _ = lookupBelow 5 branch cert (tag v) (bounded v)

  impossible : ℕ → List ℕ → Bool
  impossible zero xs = false
  impossible (suc n) xs = choices n
    (λ i → if valid (i ∷ xs) then impossible n (i ∷ xs) else true)

  certificate : T (impossible 11 [])
  certificate = tt

  descend : ∀ b c → T b → T (if b then c else true) → T c
  descend true c _ ok = ok

  follow : ∀ n xs v → (n ≡ 5 → tag v ≡ 4) → T (valid (tag v ∷ xs)) →
           T (impossible (suc n) xs) → T (impossible n (tag v ∷ xs))
  follow n xs v forced valid-xs blocked =
    descend _ _ valid-xs (choose n branch v forced blocked)
    where
    branch = λ i → if valid (i ∷ xs) then impossible n (i ∷ xs) else true

  blocked-window : ∀ w → Windows w → ∀ u → tag (w (5 + u)) ≡ 4 → ⊥
  blocked-window w windows u middle = replay 11 0 certificate
    where
    replay : ∀ n len → T (impossible n (segment w (n + u) len)) → ⊥
    replay zero len ()
    replay (suc n) len blocked = replay n (suc len)
      (follow n _ (w (n + u)) (λ { refl → middle })
        (valid-proof w windows (n + u) (suc len)) blocked)

  -- All counts of the fifth task after the first five days are zero.
  absent : ∀ w → Windows w → ∀ u d → count w 4 (5 + u) d ≡ 0
  absent w windows u zero = refl
  absent w windows u (suc d) with w (5 + u) in eq
  ... | 0 = absent w windows (suc u) d
  ... | 1 = absent w windows (suc u) d
  ... | 2 = absent w windows (suc u) d
  ... | 3 = absent w windows (suc u) d
  ... | suc (suc (suc (suc v))) = ⊥-elim (blocked-window w windows u (cong tag eq))

-- No fifth task, of any deadline, has an infinite schedule with this prefix.
no-infinite-extension : ∀ d ds → ¬ Infinite (3 ∷ 4 ∷ 7 ∷ 9 ∷ d ∷ ds)
no-infinite-extension d ds (w , all) = impossible-count
  (subst (1 ≤_) (absent w core-windows 0 d) (all (there (there (there (there here)))) 5))
  where
  impossible-count : 1 ≤ 0 → ⊥
  impossible-count ()

  core-windows : Windows w
  core-windows here = all here
  core-windows (there here) = all (there here)
  core-windows (there (there here)) = all (there (there here))
  core-windows (there (there (there here))) = all (there (there (there here)))
