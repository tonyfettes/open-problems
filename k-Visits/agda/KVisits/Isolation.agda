{-# OPTIONS --safe --without-K #-}
module KVisits.Isolation where

open import KVisits.Model
open import KVisits.Density
open import KVisits.IsolationRules
open KVisits.IsolationRules public using (Noncore)
open import KVisits.IsolationBudget using (limit; density≥0; append-density; includes; weaken)
open import KVisits.IsolationTable using (at2-from2; at3-from3)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n; suc; zero)
import Data.Nat.Properties as N
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Unnormalised.Base as Q using ()
import Data.Rational.Unnormalised.Properties as QP
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (refl)

isolation : Pinwheel → ∀ ds → SortedFrom 1 ds → Answer ds
isolation pw [] nil fit nc = (λ _ → 0) , λ ()
isolation pw (0 ∷ ts) (cons () _)
isolation pw (1 ∷ ts) s fit nc = ⊥-elim (QP.<⇒≱ (toWitness {a? = limit QP.<? recip 1} tt) (QP.≤-trans n fit))
  where n = QP.≤-respˡ-≃ (QP.+-identityʳ (recip 1)) (QP.+-monoʳ-≤ (recip 1) (density≥0 ts))
isolation pw (2 ∷ ts) (cons _ s) = at2-from2 pw ts s
isolation pw (3 ∷ ts) (cons _ s) = at3-from3 pw ts s
isolation pw (suc (suc (suc (suc e))) ∷ ts) (cons _ s) fit nc =
  Pinwheel.seventeen-twentieths pw _ (ge ∷ includes (weaken ge s))
    (QP.≤-trans fit (QP.≤ᵇ⇒≤ {p = limit} {q = frac 17 20} tt))
  where
  ge : 4 ≤ suc (suc (suc (suc e)))
  ge = s≤s (s≤s (s≤s (s≤s z≤n)))
