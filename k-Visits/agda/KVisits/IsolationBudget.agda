{-# OPTIONS --safe --without-K #-}
module KVisits.IsolationBudget where

open import KVisits.Density
open import KVisits.Template
open import Data.Nat.Base using (ℕ; suc; zero; z≤n; s≤s)
import Data.Nat.Base as N
import Data.Nat.Properties as NP
import Data.Integer.Properties as ZP
open import Data.Integer.Base as Z using (+_; +≤+)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Unnormalised.Base as Q using (ℚᵘ; _≤_; _+_; _*_; _-_; -_; _≃_; *≤*; 0ℚᵘ)
import Data.Rational.Unnormalised.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst; subst₂; trans)

limit : ℚᵘ
limit = frac 5 6 + frac 1 188

append-density : ∀ ds ts → density (ds ++ ts) ≡ density ds + density ts
append-density [] ts = sym (QP.+-identityˡ-≡ _)
append-density (d ∷ ds) ts rewrite append-density ds ts = sym (QP.+-assoc-≡ (recip d) (density ds) (density ts))

density≥0 : ∀ ds → 0ℚᵘ ≤ density ds
density≥0 [] = QP.≤-refl
density≥0 (d ∷ ds) = QP.≤-respˡ-≃ (QP.+-identityˡ _) (QP.+-mono-≤ (QP.nonNegative⁻¹ (recip d)) (density≥0 ds))

-- Move the cost of the visible prefix to the other side of the budget.
remainder : ∀ c t B → c + t ≤ B → t ≤ B - c
remainder c t B fit = QP.≤-respˡ-≃ cancel (QP.+-monoˡ-≤ (- c) fit)
  where
  cancel : (c + t) + (- c) ≃ t
  cancel = QP.≃-trans (QP.+-congˡ (- c) (QP.+-comm c t))
         (QP.≃-trans (QP.+-assoc t c (- c))
         (QP.≃-trans (QP.+-congʳ t (QP.+-inverseʳ c)) (QP.+-identityʳ t)))

-- Cross multiplication transports the window-count inequality to reciprocal costs.
recip-mono : ∀ a b d h → 1 N.≤ d → 1 N.≤ h → d N.* suc b N.≤ h N.* a →
             recip h ≤ frac a (suc b) * recip d
recip-mono a b (suc d) (suc h) pd ph le = *≤* (subst₂ Z._≤_ (sym left) (sym right) (+≤+ le))
  where
  left : Q.↥ recip (suc h) Z.* Q.↧ (frac a (suc b) * recip (suc d)) ≡ + (suc d N.* suc b)
  left = trans (ZP.*-identityˡ _) (cong +_ (NP.*-comm (suc b) (suc d)))
  right : Q.↥ (frac a (suc b) * recip (suc d)) Z.* Q.↧ recip (suc h) ≡ + (suc h N.* a)
  right = trans (cong (Z._* (+ suc h)) (ZP.*-identityʳ (+ a)))
           (trans (sym (ZP.pos-* a (suc h))) (cong +_ (NP.*-comm a (suc h))))

weaken : ∀ {a b ds} → a N.≤ b → SortedFrom b ds → SortedFrom a ds
weaken le nil = nil
weaken le (cons h t) = cons (NP.≤-trans le h) t

includes : ∀ {lo ds} → SortedFrom lo ds → All (lo N.≤_) ds
includes nil = []
includes (cons le t) = le ∷ weakenAll le (includes t)
  where
  weakenAll : ∀ {a b ds} → a N.≤ b → All (b N.≤_) ds → All (a N.≤_) ds
  weakenAll le [] = []
  weakenAll le (h ∷ t) = NP.≤-trans le h ∷ weakenAll le t

compressed≤ : ∀ p lo a b ts → Coverage p lo a (suc b) → 1 N.≤ lo →
              1 N.≤ free p lo → SortedFrom lo ts →
              density (map (free p) ts) ≤ frac a (suc b) * density ts
compressed≤ p lo a b ts cov lp fp sort = go ts (includes sort)
  where
  R = frac a (suc b)
  go : ∀ xs → All (lo N.≤_) xs → density (map (free p) xs) ≤ R * density xs
  go [] [] = QP.≤-reflexive (QP.≃-sym (QP.*-zeroʳ R))
  go (e ∷ xs) (le ∷ es) =
    QP.≤-respʳ-≃ (QP.≃-sym (QP.*-distribˡ-+ R (recip e) (density xs)))
       (QP.+-mono-≤ (recip-mono a b e (free p e) (NP.≤-trans lp le)
        (NP.≤-trans fp (free-mono p le)) (allWidths p lo a (suc b) cov e le))
        (go xs es))
