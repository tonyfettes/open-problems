{-# OPTIONS --safe --without-K #-}

module TwoVisits.HeavyRows where

open import Data.Nat
open import Data.Nat.Properties
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (true; false)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; subst; trans)
open import TwoVisits.Heavy using (active)
open ≤-Reasoning

swap-last : ∀ a b c → (a + b) + c ≡ (a + c) + b
swap-last a b c = trans (+-assoc a b c)
   (trans (cong (a +_) (+-comm b c)) (sym (+-assoc a c b)))

-- B is the scaled slack D·W−m·S, and W≤S is the local density condition.
-- Every row of rank r receives at least r·S+B by its reserved date.
rank-slack : ∀ H m r S W B → r ≤ m → W ≤ S →
  m * S + B ≡ (H + m) * W →
  r * S + B ≤ (H + r) * W
rank-slack H m r S W B r≤m W≤S budget = +-cancelʳ-≤ (extra * S) _ _ (begin
  r * S + B + extra * S ≡⟨ swap-last (r * S) B (extra * S) ⟩
  r * S + extra * S + B ≡⟨ cong (_+ B) (sym (*-distribʳ-+ S r extra)) ⟩
  (r + extra) * S + B ≡⟨ cong (λ t → t * S + B) complete ⟩
  m * S + B ≡⟨ budget ⟩
  (H + m) * W ≡⟨ cong (λ t → (H + t) * W) (sym complete) ⟩
  (H + (r + extra)) * W ≡⟨ cong (_* W) (sym (+-assoc H r extra)) ⟩
  (H + r + extra) * W ≡⟨ *-distribʳ-+ W (H + r) extra ⟩
  (H + r) * W + extra * W ≤⟨ +-monoʳ-≤ ((H + r) * W) (*-monoʳ-≤ extra W≤S) ⟩
  (H + r) * W + extra * S ∎)
  where
  extra = m ∸ r
  complete = m+[n∸m]≡n r≤m

-- For a large gap with raw endpoint e, the implemented row has date
-- max(H+j,e). Its rank receives the needed share already by time e.
shifted-rank : ∀ H r j e S W B →
  H + r ≡ (H + j) ⊔ e →
  j * S ≤ e * W → r * S + B ≤ (H + r) * W →
  r * S ≤ e * W
shifted-rank H r j e S W B chosen rank slack with H + j ≤? e
... | yes bound = begin
  r * S ≤⟨ m≤m+n (r * S) B ⟩
  r * S + B ≤⟨ slack ⟩
  (H + r) * W ≡⟨ cong (_* W) (trans chosen (m≤n⇒m⊔n≡n bound)) ⟩
  e * W ∎
... | no bound = subst (λ t → t * S ≤ e * W)
    (sym (+-cancelˡ-≡ H r j (trans chosen (m≥n⇒m⊔n≡m (≰⇒≥ bound))))) rank

-- For all dates, including dates before D, each due row has a charge.
-- A small gap is charged to its rank. A large gap that cannot be charged
-- to its rank has a covering raw interval.
light-charge : ∀ D p r g u S W B → D + p ≤ u + g →
  g * W ≤ B → r * S + B ≤ p * W →
  D * W + r * S ≤ u * W
light-charge D p r g u S W B due small slack = +-cancelʳ-≤ (g * W) _ _ (begin
  D * W + r * S + g * W ≡⟨ +-assoc (D * W) (r * S) (g * W) ⟩
  D * W + (r * S + g * W)
    ≤⟨ +-monoʳ-≤ (D * W) (≤-trans (+-monoʳ-≤ (r * S) small) slack) ⟩
  D * W + p * W ≡⟨ sym (*-distribʳ-+ W D p) ⟩
  (D + p) * W ≤⟨ *-monoˡ-≤ W due ⟩
  (u + g) * W ≡⟨ *-distribʳ-+ W u g ⟩
  u * W + g * W ∎)

heavy-charge : ∀ D p r e g u S W →
  e ≤ p → D + p ≤ u + g → r * S ≤ e * W →
  (active D u e g ≡ true) ⊎ (D * W + r * S ≤ u * W)
heavy-charge D p r e g u S W ep due rank with D + e ≤? u + g | u <? D + e
... | no bad | _ = ⊥-elim (bad (≤-trans (+-monoʳ-≤ D ep) due))
... | yes ok | yes before = inj₁ refl
... | yes ok | no after = inj₂ (begin
  D * W + r * S ≤⟨ +-monoʳ-≤ (D * W) rank ⟩
  D * W + e * W ≡⟨ sym (*-distribʳ-+ W D e) ⟩
  (D + e) * W ≤⟨ *-monoˡ-≤ W (≮⇒≥ after) ⟩
  u * W ∎)

open import TwoVisits.Heavy using (endpoint; endpoint-rank; Decreasing)

-- The finite permutation can choose any still eligible row for a small
-- gap. Only a large gap fixes a particular row. These two properties, plus
-- each row's rank, suffice to classify every due visit.
placement-charge : ∀ g → Decreasing g → ∀ (d p r : ℕ → ℕ) H m W q b →
  W ≤ suc q → m * suc q + suc b ≡ (H + m) * W →
  (∀ i → i < m → p i ≡ H + r i) →
  (∀ i → i < m → r i ≤ m) →
  (∀ i → i < m → d i + g i ≡ H + m) →
  (∀ i → i < m → g i * W ≤ suc b ⊎
    p i ≡ (H + suc i) ⊔ endpoint g (suc q) b i) →
  ∀ u i → i < m → p i + d i ≤ u →
    (active (H + m) u (endpoint g (suc q) b i) (g i) ≡ true) ⊎
    ((H + m) * W + r i * suc q ≤ u * W)
placement-charge g dec d p r H m W q b W≤S budget row rank-limit gap-eq choose u i limit due
  with g i * W ≤? suc b
... | yes small = inj₂ (light-charge D (p i) (r i) (g i) u S W B translated small slack)
  where
  D = H + m
  S = suc q
  B = suc b
  translation : D + p i ≡ (p i + d i) + g i
  translation = trans (+-comm D (p i))
    (trans (cong (p i +_) (sym (gap-eq i limit))) (sym (+-assoc (p i) (d i) (g i))))
  translated = subst (_≤ u + g i) (sym translation) (+-monoˡ-≤ (g i) due)
  slack = subst (r i * S + B ≤_) (cong (_* W) (sym (row i limit)))
    (rank-slack H m (r i) S W B (rank-limit i limit) W≤S budget)
... | no large with choose i limit
...   | inj₁ small = ⊥-elim (large small)
...   | inj₂ chosen = heavy-charge D (p i) (r i) e (g i) u S W ep translated share
  where
  D = H + m
  S = suc q
  B = suc b
  e = endpoint g S b i
  ep : e ≤ p i
  ep = subst (e ≤_) (sym chosen) (m≤n⊔m (H + suc i) e)
  translation = trans (+-comm D (p i))
    (trans (cong (p i +_) (sym (gap-eq i limit))) (sym (+-assoc (p i) (d i) (g i))))
  translated = subst (_≤ u + g i) (sym translation) (+-monoˡ-≤ (g i) due)
  share = shifted-rank H (r i) (suc i) e S W B (trans (sym (row i limit)) chosen)
    (endpoint-rank g S W b i (λ j le → ≤-trans (≰⇒≥ large) (*-monoˡ-≤ W (dec le))))
    (rank-slack H m (r i) S W B (rank-limit i limit) W≤S budget)
