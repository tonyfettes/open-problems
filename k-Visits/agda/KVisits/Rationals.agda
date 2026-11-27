{-# OPTIONS --safe --without-K #-}
module KVisits.Rationals where

open import Data.Nat.Base as N using (ℕ; suc; zero; _*_; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
import Data.Integer.Base as Z
import Data.Integer.Properties as ZP
import Data.Rational.Unnormalised.Base as Q
import Data.Rational.Unnormalised.Properties as P
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Data.List.Base using (List; []; _∷_)
import Relation.Nullary.Decidable
open import Data.Empty using (⊥-elim)
open import KVisits.Density
open import KVisits.Model using (At; here; there)

pos* : ∀ {d e} → 0 < d → 0 < e → 0 < d * e
pos* {suc d} {suc e} _ _ = s≤s z≤n

q≤ : ∀ {a d b e} → 0 < d → 0 < e → a * e ≤ b * d → frac a d Q.≤ frac b e
q≤ {a} {suc d} {b} {suc e} _ _ p = Q.*≤* (subst₂ Z._≤_ (sym (ZP.+◃n≡+n _)) (sym (ZP.+◃n≡+n _)) (Z.+≤+ p))

q< : ∀ {a d b e} → 0 < d → 0 < e → a * e < b * d → frac a d Q.< frac b e
q< {a} {suc d} {b} {suc e} _ _ p = Q.*<* (subst₂ Z._<_ (sym (ZP.+◃n≡+n _)) (sym (ZP.+◃n≡+n _)) (Z.+<+ p))

q+ : ∀ a b {d e} → 0 < d → 0 < e → frac a d Q.+ frac b e ≡ frac (a * e + b * d) (d * e)
q+ a b {suc d} {suc e} _ _ rewrite ZP.+◃n≡+n (a * suc e) | ZP.+◃n≡+n (b * suc d) = refl

q* : ∀ a b {d e} → 0 < d → 0 < e → frac a d Q.* frac b e ≡ frac (a * b) (d * e)
q* a b {suc d} {suc e} _ _ rewrite ZP.+◃n≡+n (a * b) = refl

recip-mono : ∀ {d e} → 0 < d → d ≤ e → recip e Q.≤ recip d
recip-mono {d} {e} dp le = q≤ {1} {e} {1} {d} (NP.≤-trans dp le) dp (NP.*-monoʳ-≤ 1 le)

recip-positive : ∀ d → Q.0ℚᵘ Q.< recip d
recip-positive zero = Q.*<* (Z.+<+ (s≤s z≤n))
recip-positive (suc d) = Q.*<* (Z.+<+ (s≤s z≤n))

nonnegative : ∀ ds → Q.0ℚᵘ Q.≤ density ds
nonnegative [] = P.≤-refl
nonnegative (d ∷ ds) = P.≤-trans (P.≤-reflexive (P.≃-sym (P.+-identityˡ Q.0ℚᵘ)))
                                 (P.+-mono-≤ (P.<⇒≤ (recip-positive d)) (nonnegative ds))

member-cost : ∀ {ds i d} → At ds i d → recip d Q.≤ density ds
member-cost {d ∷ ds} here = P.≤-trans (P.≤-reflexive (P.≃-sym (P.+-identityʳ (recip d))))
                                          (P.+-monoʳ-≤ (recip d) (nonnegative ds))
member-cost {d ∷ ds} (there p) = P.≤-trans (member-cost p) (P.≤-trans
  (P.≤-reflexive (P.≃-sym (P.+-identityˡ (density ds))))
  (P.+-monoˡ-≤ (density ds) (P.<⇒≤ (recip-positive d))))

cancel : ∀ {x y z} → (x Q.+ y) Q.≤ (x Q.+ z) → y Q.≤ z
cancel {x} {y} {z} p with y P.≤? z
... | Relation.Nullary.Decidable.yes q = q
... | Relation.Nullary.Decidable.no q = ⊥-elim (P.<⇒≱ (P.+-monoʳ-< x (P.≰⇒> q)) p)
