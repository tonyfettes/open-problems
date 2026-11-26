{-# OPTIONS --safe --without-K #-}

module TwoVisits.HeavyCalendar where

open import Data.Nat
open import Data.Nat.Properties
open import Data.Nat.DivMod using (m/n*n≤m)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; cong₂; subst; trans)
open import TwoVisits.Heavy using (ceilDiv; countFrom)
open import TwoVisits.HeavyRows using (rank-slack; swap-last)
open import TwoVisits.Hall using (count≤; count-permutation)
open ≤-Reasoning

+-interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-interchange a b c d = trans (sym (+-assoc (a + b) c d))
  (trans (cong (_+ d) (swap-last a b c)) (+-assoc (a + c) b d))

ceil-upper : ∀ B q → ceilDiv B q * suc q < B + suc q
ceil-upper B q = ≤-<-trans (m/n*n≤m (B + q) (suc q))
                           (+-monoʳ-< B (≤-refl {suc q}))

bit : Bool → ℕ
bit true = 1
bit false = 0

count-unfold : ∀ f i n → countFrom f i (suc n) ≡ bit (f i) + countFrom f (suc i) n
count-unfold f i n with f i
... | true = refl
... | false = refl

bit-split : ∀ a b c → (a ≡ true → (b ≡ true) ⊎ (c ≡ true)) →
  bit a ≤ bit b + bit c
bit-split false b c f = z≤n
bit-split true true c f = s≤s z≤n
bit-split true false true f = ≤-refl
bit-split true false false f with f refl
... | inj₁ ()
... | inj₂ ()

count-split : ∀ a b c i n →
  (∀ j → j < n → a (j + i) ≡ true →
     (b (j + i) ≡ true) ⊎ (c (j + i) ≡ true)) →
  countFrom a i n ≤ countFrom b i n + countFrom c i n
count-split a b c i zero split = z≤n
count-split a b c i (suc n) split = begin
  countFrom a i (suc n) ≡⟨ count-unfold a i n ⟩
  bit (a i) + countFrom a (suc i) n
    ≤⟨ +-mono-≤ (bit-split (a i) (b i) (c i) (split 0 (s≤s z≤n)))
                (count-split a b c (suc i) n tail) ⟩
  (bit (b i) + bit (c i)) + (countFrom b (suc i) n + countFrom c (suc i) n)
    ≡⟨ +-interchange (bit (b i)) (bit (c i)) (countFrom b (suc i) n) (countFrom c (suc i) n) ⟩
  (bit (b i) + countFrom b (suc i) n) + (bit (c i) + countFrom c (suc i) n)
    ≡⟨ cong₂ _+_ (sym (count-unfold b i n)) (sym (count-unfold c i n)) ⟩
  countFrom b i (suc n) + countFrom c i (suc n) ∎
  where
  tail : ∀ j → j < n → a (j + suc i) ≡ true →
             (b (j + suc i) ≡ true) ⊎ (c (j + suc i) ≡ true)
  tail j lt rewrite +-suc j i = split (suc j) (s≤s lt)

open import TwoVisits.Sample public using (sample; map-sample; by; by-sound; by-complete; sample-count)

-- Pull the count for a monotone rank-cost back to the canonical list 1..m.
count-ranks : ∀ r h u m → sample r 0 m ↭ sample suc 0 m →
  countFrom (by (λ j → h (r j)) u) 0 m ≡ countFrom (by (λ j → h (suc j)) u) 0 m
count-ranks r h u m perm = trans (sym (sample-count (λ j → h (r j)) u 0 m))
  (trans (cong (count≤ u) (sym (map-sample r h 0 m)))
  (trans (count-permutation u (map⁺ h perm))
  (trans (cong (count≤ u) (map-sample suc h 0 m))
         (sample-count (λ j → h (suc j)) u 0 m))))

-- In a sequence starting at offset i+1, if c≥j>0 entries of monotone
-- rank cost h have arrived, then h(i+j) has arrived.
rank-reached : ∀ (h : ℕ → ℕ) → (∀ {a b : ℕ} → a ≤ b → h a ≤ h b) → ∀ u i n j →
  suc j ≤ countFrom (by (λ k → h (suc k)) u) i n → h (i + suc j) ≤ u
rank-reached h mono u i zero j ()
rank-reached h mono u i (suc n) j enough with h (suc i) ≤? u
... | no _ = ≤-trans (mono (n≤1+n (i + suc j))) (rank-reached h mono u (suc i) n j enough)
... | yes hit with j
...   | zero rewrite +-comm i 1 = hit
...   | suc j rewrite +-suc i (suc j) = rank-reached h mono u (suc i) n j (≤-pred enough)

rank-count-law : ∀ (r h : ℕ → ℕ) → (∀ {a b : ℕ} → a ≤ b → h a ≤ h b) → ∀ u m →
  sample r 0 m ↭ sample suc 0 m → ∀ c →
  countFrom (by (λ j → h (r j)) u) 0 m ≡ suc c → h (suc c) ≤ u
rank-count-law r h mono u m perm c eq = rank-reached h mono u 0 m c
  (≤-reflexive (trans (sym eq) (count-ranks r h u m perm)))

-- Scale and combine the unshifted interval budget and the residual ranks.
occupancy-bound : ∀ {A L c B q W u : ℕ} →
  L ≤ ceilDiv B q + c →
  (A + c) * suc q + B ≤ u * W →
  (A + L) * suc q < u * W + suc q
occupancy-bound {A} {L} {c} {B} {q} {W} {u} leaked parked = begin-strict
  (A + L) * S ≤⟨ *-monoˡ-≤ S (+-monoʳ-≤ A leaked) ⟩
  (A + (k + c)) * S ≡⟨ cong (_* S) (sym (+-assoc A k c)) ⟩
  (A + k + c) * S ≡⟨ cong (_* S) (swap-last A k c) ⟩
  (A + c + k) * S ≡⟨ *-distribʳ-+ S (A + c) k ⟩
  (A + c) * S + k * S <⟨ +-monoʳ-< ((A + c) * S) (ceil-upper B q) ⟩
  (A + c) * S + (B + S) ≡⟨ sym (+-assoc ((A + c) * S) B S) ⟩
  (A + c) * S + B + S ≤⟨ +-monoˡ-≤ S parked ⟩
  u * W + S ∎
  where
  S = suc q
  k = ceilDiv B q

count-limit : ∀ f i n → countFrom f i n ≤ n
count-limit f i zero = z≤n
count-limit f i (suc n) with f i
... | true = s≤s (count-limit f (suc i) n)
... | false = m≤n⇒m≤1+n (count-limit f (suc i) n)

count-inclusion : ∀ f h i n → (∀ j → j < n → f (j + i) ≡ true → h (j + i) ≡ true) →
  countFrom f i n ≤ countFrom h i n
count-inclusion f h i zero sub = z≤n
count-inclusion f h i (suc n) sub = begin
  countFrom f i (suc n) ≡⟨ count-unfold f i n ⟩
  bit (f i) + countFrom f (suc i) n
    ≤⟨ +-mono-≤ (less-bit (f i) (h i) (sub 0 (s≤s z≤n)))
                (count-inclusion f h (suc i) n tail) ⟩
  bit (h i) + countFrom h (suc i) n ≡⟨ sym (count-unfold h i n) ⟩
  countFrom h i (suc n) ∎
  where
  less-bit : ∀ a b → (a ≡ true → b ≡ true) → bit a ≤ bit b
  less-bit false b ok = z≤n
  less-bit true true ok = ≤-refl
  less-bit true false ok with ok refl
  ... | ()
  tail : ∀ j → j < n → f (j + suc i) ≡ true → h (j + suc i) ≡ true
  tail j lt rewrite +-suc j i = sub (suc j) (s≤s lt)

open import TwoVisits.Heavy using (bounded-overlap; active; endpoint; Decreasing)

-- Any row assignment satisfying the two explicit row-wise charging lemmas
-- has the ceiling occupancy bound at *every* date. r assigns each job its
-- one-based row rank, and g is the original decreasing sequence of deficits.
heavy-calendar : ∀ (g r cutoff : ℕ → ℕ) H m W q b → Decreasing g →
  sample r 0 m ↭ sample suc 0 m →
  W ≤ suc q → m * suc q + suc b ≡ (H + m) * W →
  (∀ j → j < m → H + r j ≤ cutoff j) →
  (∀ u j → j < m → cutoff j ≤ u →
    (active (H + m) u (endpoint g (suc q) b j) (g j) ≡ true) ⊎
    ((H + m) * W + r j * suc q ≤ u * W)) →
  ∀ u → (countFrom (by (λ j → H + r j) u) 0 m + countFrom (by cutoff u) 0 m) * suc q
       < u * W + suc q
heavy-calendar g r cutoff H m W q b dec perm W≤S budget row≤cut charge u =
  finish A c refl refl
  where
  S = suc q
  B = suc b
  D = H + m
  pos = λ t → H + t
  cost = λ t → D * W + t * S
  row = λ j → pos (r j)
  raw = λ j → active D u (endpoint g S b j) (g j)
  rank = λ j → cost (r j)
  A = countFrom (by row u) 0 m
  L = countFrom (by cutoff u) 0 m
  c = countFrom (by rank (u * W)) 0 m
  k = ceilDiv B q
  A≤m = count-limit (by row u) 0 m
  ordinary = count-inclusion (by cutoff u) (by row u) 0 m (λ j lt →
    subst (λ t → by cutoff u t ≡ true → by row u t ≡ true) (sym (+-identityʳ j))
      (λ hit → by-complete row u j (≤-trans (row≤cut j lt) (by-sound cutoff u j hit))))
  cost-mono : ∀ {a b} → a ≤ b → cost a ≤ cost b
  cost-mono le = +-monoʳ-≤ (D * W) (*-monoˡ-≤ S le)
  split : ∀ j → j < m → by cutoff u j ≡ true →
    (raw j ≡ true) ⊎ (by rank (u * W) j ≡ true)
  split j lt hit with charge u j lt (by-sound cutoff u j hit)
  ... | inj₁ raw-hit = inj₁ raw-hit
  ... | inj₂ rank-paid = inj₂ (by-complete rank (u * W) j rank-paid)
  leaked : L ≤ k + c
  leaked = ≤-trans (count-split (by cutoff u) raw (by rank (u * W)) 0 m
    (λ j lt → subst (λ t → by cutoff u t ≡ true →
      (raw t ≡ true) ⊎ (by rank (u * W) t ≡ true)) (sym (+-identityʳ j)) (split j lt)))
    (+-monoˡ-≤ c (bounded-overlap g dec q b D u 0 m))
  finish : ∀ a t → A ≡ a → c ≡ t → (A + L) * S < u * W + S
  finish zero zero a-eq c-eq with subst (L ≤_) a-eq ordinary
  ... | le rewrite a-eq | ≤-antisym le z≤n = ≤-trans (s≤s z≤n) (m≤n+m S (u * W))
  finish (suc a) zero a-eq c-eq = occupancy-bound {A} {L} {c} {B} {q} {W} {u}
    leaked (subst (λ x → (A + x) * S + B ≤ u * W) (sym c-eq)
      (subst (λ x → x * S + B ≤ u * W) (sym (+-identityʳ A)) parked))
    where
    when : H + suc a ≤ u
    when = rank-count-law r pos (+-monoʳ-≤ H) u m perm a a-eq
    paid : suc a * S + B ≤ u * W
    paid = ≤-trans (rank-slack H m (suc a) S W B (subst (_≤ m) a-eq A≤m) W≤S budget)
                   (*-monoˡ-≤ W when)
    parked = subst (λ x → x * S + B ≤ u * W) (sym a-eq) paid
  finish a (suc t) a-eq c-eq = occupancy-bound {A} {L} {c} {B} {q} {W} {u}
    leaked (begin
    (A + c) * S + B
      ≡⟨ cong (_+ B) (*-distribʳ-+ S A c) ⟩
    A * S + c * S + B ≡⟨ swap-last (A * S) (c * S) B ⟩
    A * S + B + c * S ≤⟨ +-monoˡ-≤ (c * S) (+-monoˡ-≤ B (*-monoˡ-≤ S A≤m)) ⟩
    m * S + B + c * S ≡⟨ cong (_+ c * S) budget ⟩
    D * W + c * S ≤⟨ subst (λ x → cost x ≤ u * W) (sym c-eq)
      (rank-count-law r cost cost-mono (u * W) m perm t c-eq) ⟩
    u * W ∎)
