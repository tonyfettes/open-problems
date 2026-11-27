{-# OPTIONS --safe --without-K #-}
module KVisits.Obstruction where

open import KVisits.Model
open import KVisits.ObstructionCounts
open import KVisits.ObstructionLocal
open import KVisits.ObstructionPrelude
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Data.Bool.Base using (T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality

-- m ≥ 1 and r is the parity remainder. All counting bounds below use the
-- actual prefix length H = s + b, keeping the day of an early visit to X.
module Case (n r : ℕ) (g : ℕ → Day) where
  m = suc n
  k = m + m + r
  b = m * 4 + r
  w = λ t → code (g t)

  two : 2 ≤ k
  two = ≤-trans (+-mono-≤ (s≤s z≤n) (s≤s z≤n)) (m≤m+n (m + m) r)

  half≤k : m ≤ k
  half≤k = ≤-trans (m≤m+n m m) (m≤m+n (m + m) r)

  -- B and C each need m visits by H. If s=2, A fits m+1 full
  -- deadline windows by H; for s=0,1 we only need m such windows.
  aQuota : ℕ → ℕ
  aQuota 0 = m
  aQuota 1 = m
  aQuota (suc (suc t)) = suc m

  xQuota : ℕ → ℕ
  xQuota 0 = 1
  xQuota (suc t) = 2

  fills : ∀ {s} → Start w s → aQuota s + k + m + xQuota s ≡ suc (s + b)
  fills none = eq m r
    where
    eq = solve 2 (λ x y → x :+ (x :+ x :+ y) :+ x :+ con 1 :=
      con 1 :+ (x :* con 4 :+ y)) refl
  fills (first a x) = eq m r
    where
    eq = solve 2 (λ x y → x :+ (x :+ x :+ y) :+ x :+ con 2 :=
      con 2 :+ (x :* con 4 :+ y)) refl
  fills (second a x) = eq m r
    where
    eq = solve 2 (λ x y → (con 1 :+ x) :+ (x :+ x :+ y) :+ x :+ con 2 :=
      con 3 :+ (x :* con 4 :+ y)) refl

  a-start : ∀ {s} → Start w s → count w 0 0 s ≡ 0
  a-start none = refl
  a-start (first a _) = a
  a-start (second a _) = a

  x-at-start : ∀ {s} → Start w s → count w 3 0 s ≤ 1
  x-at-start none = z≤n
  x-at-start (first _ eq) = ≤-reflexive eq
  x-at-start (second _ eq) = ≤-reflexive eq

  x-in-prefix : ∀ {s} → Start w s → 1 ≤ count w 3 s b → xQuota s ≤ count w 3 0 (s + b)
  x-in-prefix none seen = seen
  x-in-prefix (first _ eq) seen rewrite prefix w 3 1 b | eq = s≤s seen
  x-in-prefix (second _ eq) seen rewrite prefix w 3 2 b | eq = s≤s seen

  visits-by : ∀ i d → Live k w i d → ∀ c H → c ≤ k → c * d ≤ H → c ≤ count w i 0 H
  visits-by i d live c H room fits = ≤-trans (≤-reflexive (sym (+-identityʳ c))) (≤-trans
    (grow {k} {w} {i} {d} live d ≤-refl 0 0 c (≤-trans (≤-reflexive (+-identityʳ c)) room) z≤n)
    (mono w i 0 (≤-trans (≤-reflexive (+-identityʳ (c * d))) fits)))

  a-in-prefix : ∀ {s} → Start w s → Live k w 0 3 → aQuota s ≤ count w 0 0 (s + b)
  a-in-prefix none live = visits-by 0 3 live m b half≤k
    (≤-trans (*-monoʳ-≤ m (s≤s (s≤s (s≤s z≤n)))) (m≤m+n (m * 4) r))
  a-in-prefix (first _ _) live = ≤-trans (a-in-prefix none live) (mono w 0 0 (n≤1+n b))
  a-in-prefix (second _ _) live = visits-by 0 3 live (suc m) (2 + b) room fits
    where
    room : suc m ≤ k
    room = ≤-trans (+-monoˡ-≤ m (s≤s z≤n)) (m≤m+n (m + m) r)
    eq : ∀ x y → (2 + x) * 3 + (x + y) ≡ 2 + ((1 + x) * 4 + y)
    eq = solve 2 (λ x y → (con 2 :+ x) :* con 3 :+ (x :+ y) :=
      con 2 :+ ((con 1 :+ x) :* con 4 :+ y)) refl
    fits = ≤-trans (m≤m+n ((suc m) * 3) (n + r)) (≤-reflexive (eq n r))

  case-proof : Live k w 0 3 → Live k w 1 4 → Live k w 2 4 → Live k w 3 b → ⊥
  case-proof aLive bLive cLive xLive = contradiction
    where
    s = skip (g 0) (g 1) (g 2)
    start = initial g two aLive bLive cLive
    H = s + b
    aStart = a-start start

    xWindow : 1 ≤ count w 3 s b
    xWindow with xLive s
    ... | inj₂ visit = visit
    ... | inj₁ done = ⊥-elim (≤⇒≯ (≤-trans done (x-at-start start)) two)

    -- A B or C retirement would require more than H occupied slots in
    -- [0,H). The known foreign visits contribute one or two of them.
    commonH : ∀ i → Live k w i 4 → m ≤ count w i 0 H
    commonH i live = visits-by i 4 live m H half≤k
      (≤-trans (m≤m+n (m * 4) r) (m≤n+m b s))

    ax = a-in-prefix start aLive
    xx = x-in-prefix start xWindow

    bOpen : ¬ (k ≤ count w 1 0 H)
    bOpen done = ≤⇒≯ (within w 0 H ax done (commonH 2 cLive) xx)
      (≤-reflexive (sym (fills start)))

    cOpen : ¬ (k ≤ count w 2 0 H)
    cOpen done = ≤⇒≯ (within w 0 H ax (commonH 1 bLive) done xx)
      (≤-reflexive (trans (sym (fills start)) (exchange (aQuota s) k m (xQuota s))))
      where
      exchange = solve 4 (λ a z c x → a :+ z :+ c :+ x := a :+ c :+ z :+ x) refl

    bw = not-done-window {k} {w} {1} {4} {H} bLive bOpen
    cw = not-done-window {k} {w} {2} {4} {H} cLive cOpen
    -- At the first X after s, the period-three job must have retired.
    no-live-X : ∀ u → 3 + u ≤ s + b → g (3 + u) ≡ X →
      ¬ (k ≤ count w 0 0 (s + b)) → ⊥
    no-live-X u t≤end eq openA = centre g u eq (pass-proof w u
      (λ t le → not-done-window {k} {w} {0} {3} {s + b} aLive openA t (≤-trans le t≤end))
      (λ t le → bw t (≤-trans le t≤end))
      (λ t le → cw t (≤-trans le t≤end)))

    after : ∀ t → 3 ≤ t → t ≤ s + b → g t ≡ X →
      ¬ (k ≤ count w 0 0 (s + b)) → ⊥
    after 1 (s≤s ())
    after 2 (s≤s (s≤s ()))
    after (suc (suc (suc u))) _ = no-live-X u

    aDone : k ≤ count w 0 0 (s + b)
    aDone with k ≤? count w 0 0 (s + b) | locate w s b xWindow
    ... | yes done | _ = done
    ... | no openA | t , lo , hi , isX = ⊥-elim (after t
      (after-early g t lo (blue (g t) isX))
      (subst (t ≤_) (+-comm b s) (<⇒≤ hi)) (blue (g t) isX) openA)

    mwin : ∀ i → Window w i 4 H → m ≤ count w i s b
    mwin i fresh = ≤-trans (blocks {w} {i} {H} 4 fresh s m contained)
      (mono w i s (m≤m+n (m * 4) r))
      where
      contained : m * 4 + s ≤ H
      contained = ≤-trans (+-monoˡ-≤ s (m≤m+n (m * 4) r))
        (≤-reflexive (+-comm b s))

    contradiction : ⊥
    contradiction = ≤⇒≯ (within w s b
      (subst (k ≤_) (zero-prefix w 0 s b aStart) aDone)
      (mwin 1 bw) (mwin 2 cw) xWindow) (≤-reflexive (eq m r))
      where
      eq : ∀ m r → suc (m * 4 + r) ≡ (m + m + r) + m + m + 1
      eq = solve 2 (λ x y → con 1 :+ (x :* con 4 :+ y) :=
        (x :+ x :+ y) :+ x :+ x :+ con 1) refl

private
  data Shape : ℕ → ℕ → Set where
    half : ∀ n r → r ≤ 1 → let m = 1 + n in Shape ((m + m) + r) (m * 4 + r)

  advance : ∀ {k b} → Shape k b → Shape (2 + k) (4 + b)
  advance (half n r le) = subst (λ z → Shape z (4 + ((1 + n) * 4 + r)))
    (cong (λ t → suc t + r) (+-suc (1 + n) (1 + n))) (half (suc n) r le)

  large-shape : ∀ j → Shape (2 + j) (boundary (2 + j))
  large-shape zero = half 0 0 z≤n
  large-shape (suc zero) = half 0 1 ≤-refl
  large-shape (suc (suc j)) = advance (large-shape j)

  impossible : ∀ {k b} → Shape k b → ¬ Feasible k (3 ∷ 4 ∷ 4 ∷ b ∷ [])
  impossible (half n r small) (w , live) = Case.case-proof n r (λ t → tag (w t))
    (live-compress {w = w} {0} {3} z≤n (live here))
    (live-compress {w = w} {1} {4} (s≤s z≤n) (live (there here)))
    (live-compress {w = w} {2} {4} (s≤s (s≤s z≤n)) (live (there (there here))))
    (live-compress {w = w} {3} {(1 + n) * 4 + r} ≤-refl (live (there (there (there here)))))

endpoint-obstruction : ∀ k → 2 ≤ k → ¬ Feasible k (3 ∷ 4 ∷ 4 ∷ boundary k ∷ [])
endpoint-obstruction k large = impossible (subst (λ j → Shape j (boundary j))
  (m+[n∸m]≡n large) (large-shape (k ∸ 2)))
