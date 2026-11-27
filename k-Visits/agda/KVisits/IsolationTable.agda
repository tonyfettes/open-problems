{-# OPTIONS --safe --without-K #-}
module KVisits.IsolationTable where

open import KVisits.Model
open import KVisits.Density
open import KVisits.IsolationRules
open import KVisits.IsolationRange

open import KVisits.IsolationBudget using (limit; density≥0; append-density; includes; weaken)
open import KVisits.Template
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

-- In a pattern, 0 leaves a free day and suc i reserves the day for task i.
slots345 : Pattern
slots345 = cycle 1 (2 ∷ 0 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 1 ∷ 2 ∷ 3 ∷ [])

slots34 : Pattern
slots34 = cycle 1 (2 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ [])

slots347 : Pattern
slots347 = cycle 1 (2 ∷ 3 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 3 ∷ 1 ∷ 2 ∷ 0 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ [])

slots34710 : Pattern
slots34710 = cycle 1 (2 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 3 ∷ 1 ∷ 2 ∷ 4 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ [])

slots377 : Pattern
slots377 = cycle 1 (2 ∷ 0 ∷ 1 ∷ 3 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ 3 ∷ 1 ∷ 0 ∷ [])

slots35 : Pattern
slots35 = cycle 1 (2 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ [])

slots357 : Pattern
slots357 = cycle 1 (2 ∷ 3 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ 3 ∷ 1 ∷ 2 ∷ 0 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 0 ∷ 1 ∷ 2 ∷ 0 ∷ [])

slots3577 : Pattern
slots3577 = cycle 1 (2 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 4 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 0 ∷ 3 ∷ 1 ∷ 2 ∷ 4 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 4 ∷ 1 ∷ 2 ∷ 4 ∷ [])

slots3578 : Pattern
slots3578 = cycle 1 (2 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 0 ∷ 3 ∷ 1 ∷ 2 ∷ 4 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 0 ∷ 1 ∷ 2 ∷ 4 ∷ [])

slots35711 : Pattern
slots35711 = cycle 1 (2 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 4 ∷ 3 ∷ 1 ∷ 2 ∷ 0 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 4 ∷ 1 ∷ 2 ∷ 0 ∷ [])

slots2 : Pattern
slots2 = cycle 1 (0 ∷ [])

slots3 : Pattern
slots3 = cycle 1 (0 ∷ 0 ∷ [])


-- Split the next sorted deadline at the indicated integer. Each terminal
-- branch either exceeds the density cap, is a named exceptional core, or
-- supplies a period, reserved jobs, paid jobs and a window ratio.

at2-3-from3 : (pw : Pinwheel) → Branch (2 ∷ 3 ∷ []) 3
at2-3-from3 pw = λ ts _ _ nc → ⊥-elim (proj₁ nc ts refl)

at2-4-from4 : (pw : Pinwheel) → Branch (2 ∷ 4 ∷ []) 4
at2-4-from4 pw = leaf pw classic slots2 (2 ∷ []) (4 ∷ []) 4 5 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at2-5-from8 : (pw : Pinwheel) → Branch (2 ∷ 5 ∷ []) 8
at2-5-from8 pw = leaf pw classic slots2 (2 ∷ []) (5 ∷ []) 8 9 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at2-5-from5 : (pw : Pinwheel) → Branch (2 ∷ 5 ∷ []) 5
at2-5-from5 pw = skip (2 ∷ 5 ∷ []) 5 7 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (2 ∷ 5 ∷ []) Q.+ recip 7)} tt) (at2-5-from8 pw)

at2-from6 : (pw : Pinwheel) → Branch (2 ∷ []) 6
at2-from6 pw = leaf pw classic slots2 (2 ∷ []) [] 6 7 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at2-from5 : (pw : Pinwheel) → Branch (2 ∷ []) 5
at2-from5 pw = splitNext (2 ∷ []) 5 (at2-5-from5 pw) (at2-from6 pw)

at2-from4 : (pw : Pinwheel) → Branch (2 ∷ []) 4
at2-from4 pw = splitNext (2 ∷ []) 4 (at2-4-from4 pw) (at2-from5 pw)

at2-from3 : (pw : Pinwheel) → Branch (2 ∷ []) 3
at2-from3 pw = splitNext (2 ∷ []) 3 (at2-3-from3 pw) (at2-from4 pw)

at2-from2 : (pw : Pinwheel) → Branch (2 ∷ []) 2
at2-from2 pw = skip (2 ∷ []) 2 2 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (2 ∷ []) Q.+ recip 2)} tt) (at2-from3 pw)

at3-3-from6 : (pw : Pinwheel) → Branch (3 ∷ 3 ∷ []) 6
at3-3-from6 pw = leaf pw classic slots3 (3 ∷ []) (3 ∷ []) 6 7 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-3-from3 : (pw : Pinwheel) → Branch (3 ∷ 3 ∷ []) 3
at3-3-from3 pw = skip (3 ∷ 3 ∷ []) 3 5 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 3 ∷ []) Q.+ recip 5)} tt) (at3-3-from6 pw)

at3-4-4-from4 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 4 ∷ []) 4
at3-4-4-from4 pw = λ ts _ _ nc → ⊥-elim (proj₂ nc ts refl)

at3-4-5-from20 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 5 ∷ []) 20
at3-4-5-from20 pw = leaf pw classic slots345 (3 ∷ 4 ∷ 5 ∷ []) [] 20 29 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-5-from5 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 5 ∷ []) 5
at3-4-5-from5 pw = skip (3 ∷ 4 ∷ 5 ∷ []) 5 19 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 5 ∷ []) Q.+ recip 19)} tt) (at3-4-5-from20 pw)

at3-4-6-from6 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 6 ∷ []) 6
at3-4-6-from6 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (6 ∷ []) 6 7 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-10-from115 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) 115
at3-4-7-10-from115 pw = leaf pw classic slots34710 (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) [] 115 127 6
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) 10
at3-4-7-10-from10 pw = skip (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) 10 114 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) Q.+ recip 114)} tt) (at3-4-7-10-from115 pw)

at3-4-7-from11 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 11
at3-4-7-from11 pw = leaf pw classic slots347 (3 ∷ 4 ∷ 7 ∷ []) [] 11 15 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-from10 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 10
at3-4-7-from10 pw = splitNext (3 ∷ 4 ∷ 7 ∷ []) 10 (at3-4-7-10-from10 pw) (at3-4-7-from11 pw)

at3-4-7-from7 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 7
at3-4-7-from7 pw = skip (3 ∷ 4 ∷ 7 ∷ []) 7 9 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 7 ∷ []) Q.+ recip 9)} tt) (at3-4-7-from10 pw)

at3-4-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 8 ∷ []) 8
at3-4-8-from8 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (8 ∷ []) 8 10 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-9-from9 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 9 ∷ []) 9
at3-4-9-from9 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (9 ∷ []) 9 10 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-10-from20 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 10 ∷ []) 20
at3-4-10-10-from20 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (10 ∷ 10 ∷ []) 20 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 10 ∷ []) 10
at3-4-10-10-from10 pw = skip (3 ∷ 4 ∷ 10 ∷ 10 ∷ []) 10 19 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 10 ∷ 10 ∷ []) Q.+ recip 19)} tt) (at3-4-10-10-from20 pw)

at3-4-10-from11 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ []) 11
at3-4-10-from11 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (10 ∷ []) 11 13 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ []) 10
at3-4-10-from10 pw = splitNext (3 ∷ 4 ∷ 10 ∷ []) 10 (at3-4-10-10-from10 pw) (at3-4-10-from11 pw)

at3-4-from11 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ []) 11
at3-4-from11 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) [] 11 13 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-from10 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ []) 10
at3-4-from10 pw = splitNext (3 ∷ 4 ∷ []) 10 (at3-4-10-from10 pw) (at3-4-from11 pw)

at3-4-from9 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ []) 9
at3-4-from9 pw = splitNext (3 ∷ 4 ∷ []) 9 (at3-4-9-from9 pw) (at3-4-from10 pw)

at3-4-from8 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ []) 8
at3-4-from8 pw = splitNext (3 ∷ 4 ∷ []) 8 (at3-4-8-from8 pw) (at3-4-from9 pw)

at3-4-from7 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ []) 7
at3-4-from7 pw = splitNext (3 ∷ 4 ∷ []) 7 (at3-4-7-from7 pw) (at3-4-from8 pw)

at3-4-from6 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ []) 6
at3-4-from6 pw = splitNext (3 ∷ 4 ∷ []) 6 (at3-4-6-from6 pw) (at3-4-from7 pw)

at3-4-from5 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ []) 5
at3-4-from5 pw = splitNext (3 ∷ 4 ∷ []) 5 (at3-4-5-from5 pw) (at3-4-from6 pw)

at3-4-from4 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ []) 4
at3-4-from4 pw = splitNext (3 ∷ 4 ∷ []) 4 (at3-4-4-from4 pw) (at3-4-from5 pw)

at3-5-5-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 5 ∷ []) 10
at3-5-5-from10 pw = leaf pw classic slots35 (3 ∷ 5 ∷ []) (5 ∷ []) 10 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-5-from5 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 5 ∷ []) 5
at3-5-5-from5 pw = skip (3 ∷ 5 ∷ 5 ∷ []) 5 9 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 5 ∷ []) Q.+ recip 9)} tt) (at3-5-5-from10 pw)

at3-5-6-from6 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 6 ∷ []) 6
at3-5-6-from6 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 6 ∷ []) 6 7 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-7-from63 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) 63
at3-5-7-7-from63 pw = leaf pw classic slots3577 (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) [] 63 83 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-7-from7 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) 7
at3-5-7-7-from7 pw = skip (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) 7 62 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) Q.+ recip 62)} tt) (at3-5-7-7-from63 pw)

at3-5-7-8-from30 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) 30
at3-5-7-8-from30 pw = leaf pw classic slots3578 (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) [] 30 38 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) 8
at3-5-7-8-from8 pw = skip (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) 8 29 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) Q.+ recip 29)} tt) (at3-5-7-8-from30 pw)

at3-5-7-9-from9 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 9 ∷ []) 9
at3-5-7-9-from9 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (9 ∷ []) 9 6 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-10-from18 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 10 ∷ []) 18
at3-5-7-10-from18 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (10 ∷ []) 18 5 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 10 ∷ []) 10
at3-5-7-10-from10 pw = skip (3 ∷ 5 ∷ 7 ∷ 10 ∷ []) 10 17 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 10 ∷ []) Q.+ recip 17)} tt) (at3-5-7-10-from18 pw)

at3-5-7-11-15-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ 15 ∷ []) 15
at3-5-7-11-15-from15 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 7 ∷ 11 ∷ 15 ∷ []) 15 8 4
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-11-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 16
at3-5-7-11-from16 pw = leaf pw classic slots35711 (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) [] 16 11 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-11-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 15
at3-5-7-11-from15 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 15 (at3-5-7-11-15-from15 pw) (at3-5-7-11-from16 pw)

at3-5-7-11-from11 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 11
at3-5-7-11-from11 pw = skip (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 11 14 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) Q.+ recip 14)} tt) (at3-5-7-11-from15 pw)

at3-5-7-12-from12 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 12
at3-5-7-12-from12 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 7 ∷ 12 ∷ []) 12 13 7
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-13-from13 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 13 ∷ []) 13
at3-5-7-13-from13 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (13 ∷ []) 13 16 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-14-from14 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 14 ∷ []) 14
at3-5-7-14-from14 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (14 ∷ []) 14 16 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-15-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 15 ∷ []) 15
at3-5-7-15-from15 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (15 ∷ []) 15 16 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-16-16-from30 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 16 ∷ 16 ∷ []) 30
at3-5-7-16-16-from30 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (16 ∷ 16 ∷ []) 30 32 6
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-16-16-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 16 ∷ 16 ∷ []) 16
at3-5-7-16-16-from16 pw = skip (3 ∷ 5 ∷ 7 ∷ 16 ∷ 16 ∷ []) 16 29 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 16 ∷ 16 ∷ []) Q.+ recip 29)} tt) (at3-5-7-16-16-from30 pw)

at3-5-7-16-from17 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 16 ∷ []) 17
at3-5-7-16-from17 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (16 ∷ []) 17 5 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-16-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 16 ∷ []) 16
at3-5-7-16-from16 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 16 ∷ []) 16 (at3-5-7-16-16-from16 pw) (at3-5-7-16-from17 pw)

at3-5-7-from17 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 17
at3-5-7-from17 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) [] 17 5 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 16
at3-5-7-from16 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 16 (at3-5-7-16-from16 pw) (at3-5-7-from17 pw)

at3-5-7-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 15
at3-5-7-from15 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 15 (at3-5-7-15-from15 pw) (at3-5-7-from16 pw)

at3-5-7-from14 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 14
at3-5-7-from14 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 14 (at3-5-7-14-from14 pw) (at3-5-7-from15 pw)

at3-5-7-from13 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 13
at3-5-7-from13 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 13 (at3-5-7-13-from13 pw) (at3-5-7-from14 pw)

at3-5-7-from12 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 12
at3-5-7-from12 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 12 (at3-5-7-12-from12 pw) (at3-5-7-from13 pw)

at3-5-7-from11 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 11
at3-5-7-from11 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 11 (at3-5-7-11-from11 pw) (at3-5-7-from12 pw)

at3-5-7-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 10
at3-5-7-from10 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 10 (at3-5-7-10-from10 pw) (at3-5-7-from11 pw)

at3-5-7-from9 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 9
at3-5-7-from9 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 9 (at3-5-7-9-from9 pw) (at3-5-7-from10 pw)

at3-5-7-from8 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 8
at3-5-7-from8 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 8 (at3-5-7-8-from8 pw) (at3-5-7-from9 pw)

at3-5-7-from7 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ []) 7
at3-5-7-from7 pw = splitNext (3 ∷ 5 ∷ 7 ∷ []) 7 (at3-5-7-7-from7 pw) (at3-5-7-from8 pw)

at3-5-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 8 ∷ []) 8
at3-5-8-from8 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 8 ∷ []) 8 5 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-9-from9 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 9 ∷ []) 9
at3-5-9-from9 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 9 ∷ []) 9 5 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-10-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 10 ∷ 10 ∷ []) 10
at3-5-10-10-from10 pw = leaf pw classic slots35 (3 ∷ 5 ∷ []) (10 ∷ 10 ∷ []) 10 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-10-from11 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 10 ∷ []) 11
at3-5-10-from11 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 10 ∷ []) 11 13 7
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 10 ∷ []) 10
at3-5-10-from10 pw = splitNext (3 ∷ 5 ∷ 10 ∷ []) 10 (at3-5-10-10-from10 pw) (at3-5-10-from11 pw)

at3-5-from11 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ []) 11
at3-5-from11 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ []) 11 13 7
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ []) 10
at3-5-from10 pw = splitNext (3 ∷ 5 ∷ []) 10 (at3-5-10-from10 pw) (at3-5-from11 pw)

at3-5-from9 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ []) 9
at3-5-from9 pw = splitNext (3 ∷ 5 ∷ []) 9 (at3-5-9-from9 pw) (at3-5-from10 pw)

at3-5-from8 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ []) 8
at3-5-from8 pw = splitNext (3 ∷ 5 ∷ []) 8 (at3-5-8-from8 pw) (at3-5-from9 pw)

at3-5-from7 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ []) 7
at3-5-from7 pw = splitNext (3 ∷ 5 ∷ []) 7 (at3-5-7-from7 pw) (at3-5-from8 pw)

at3-5-from6 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ []) 6
at3-5-from6 pw = splitNext (3 ∷ 5 ∷ []) 6 (at3-5-6-from6 pw) (at3-5-from7 pw)

at3-5-from5 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ []) 5
at3-5-from5 pw = splitNext (3 ∷ 5 ∷ []) 5 (at3-5-5-from5 pw) (at3-5-from6 pw)

at3-6-from6 : (pw : Pinwheel) → Branch (3 ∷ 6 ∷ []) 6
at3-6-from6 pw = leaf pw minimumFour slots3 (3 ∷ []) (6 ∷ []) 6 7 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-7-7-from7 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ 7 ∷ []) 7
at3-7-7-7-from7 pw = leaf pw classic slots377 (3 ∷ 7 ∷ 7 ∷ []) (7 ∷ []) 7 4 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-7-8-from11 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) 11
at3-7-7-8-from11 pw = leaf pw classic slots377 (3 ∷ 7 ∷ 7 ∷ []) (8 ∷ []) 11 11 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-7-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) 8
at3-7-7-8-from8 pw = skip (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) 8 10 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) Q.+ recip 10)} tt) (at3-7-7-8-from11 pw)

at3-7-7-from9 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ []) 9
at3-7-7-from9 pw = leaf pw classic slots377 (3 ∷ 7 ∷ 7 ∷ []) [] 9 11 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-7-from8 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ []) 8
at3-7-7-from8 pw = splitNext (3 ∷ 7 ∷ 7 ∷ []) 8 (at3-7-7-8-from8 pw) (at3-7-7-from9 pw)

at3-7-7-from7 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ []) 7
at3-7-7-from7 pw = splitNext (3 ∷ 7 ∷ 7 ∷ []) 7 (at3-7-7-7-from7 pw) (at3-7-7-from8 pw)

at3-7-from8 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ []) 8
at3-7-from8 pw = leaf pw minimumFour slots3 (3 ∷ []) (7 ∷ []) 8 5 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-from7 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ []) 7
at3-7-from7 pw = splitNext (3 ∷ 7 ∷ []) 7 (at3-7-7-from7 pw) (at3-7-from8 pw)

at3-from8 : (pw : Pinwheel) → Branch (3 ∷ []) 8
at3-from8 pw = leaf pw minimumFour slots3 (3 ∷ []) [] 8 5 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-from7 : (pw : Pinwheel) → Branch (3 ∷ []) 7
at3-from7 pw = splitNext (3 ∷ []) 7 (at3-7-from7 pw) (at3-from8 pw)

at3-from6 : (pw : Pinwheel) → Branch (3 ∷ []) 6
at3-from6 pw = splitNext (3 ∷ []) 6 (at3-6-from6 pw) (at3-from7 pw)

at3-from5 : (pw : Pinwheel) → Branch (3 ∷ []) 5
at3-from5 pw = splitNext (3 ∷ []) 5 (at3-5-from5 pw) (at3-from6 pw)

at3-from4 : (pw : Pinwheel) → Branch (3 ∷ []) 4
at3-from4 pw = splitNext (3 ∷ []) 4 (at3-4-from4 pw) (at3-from5 pw)

at3-from3 : (pw : Pinwheel) → Branch (3 ∷ []) 3
at3-from3 pw = splitNext (3 ∷ []) 3 (at3-3-from3 pw) (at3-from4 pw)
