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

slots3578 : Pattern
slots3578 = cycle 1 (2 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 0 ∷ 3 ∷ 1 ∷ 2 ∷ 4 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 0 ∷ 1 ∷ 2 ∷ 4 ∷ [])

slots35711 : Pattern
slots35711 = cycle 1 (2 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 4 ∷ 3 ∷ 1 ∷ 2 ∷ 0 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 4 ∷ 1 ∷ 2 ∷ 0 ∷ [])

slots2 : Pattern
slots2 = cycle 1 (0 ∷ [])

slots3 : Pattern
slots3 = cycle 1 (0 ∷ 0 ∷ [])


-- Five shorter or newly required cyclic words at the 1/188 radius.
slots34519 : Pattern
slots34519 = cycle 0 (2 ∷ 1 ∷ 3 ∷ 1 ∷ 2 ∷ 4 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 2 ∷ 3 ∷ 1 ∷ [])

slots34101313 : Pattern
slots34101313 = cycle 0 (1 ∷ 2 ∷ 3 ∷ 1 ∷ 5 ∷ 2 ∷ 1 ∷ 4 ∷ 1 ∷ 2 ∷ 5 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 4 ∷ 1 ∷ 2 ∷ [])

slots377811 : Pattern
slots377811 = cycle 0 (3 ∷ 1 ∷ 4 ∷ 1 ∷ 2 ∷ 5 ∷ 1 ∷ 3 ∷ 5 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ [])

slots3577 : Pattern
slots3577 = cycle 0 (1 ∷ 2 ∷ 4 ∷ 1 ∷ 2 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 3 ∷ [])

slots3571616 : Pattern
slots3571616 = cycle 0 (1 ∷ 2 ∷ 3 ∷ 1 ∷ 2 ∷ 5 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 4 ∷ [])

-- The 28-day (3,5,7,11) pattern also reserves days 8, 20 and 28.
slots3571113 : Pattern
slots3571113 = cycle 1 (2 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ 5 ∷ 1 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 4 ∷ 3 ∷ 1 ∷ 2 ∷ 5 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 4 ∷ 1 ∷ 2 ∷ 5 ∷ [])

-- Split the next sorted deadline at the indicated integer. Each terminal
-- branch either excludes a named exceptional core or supplies a period,
-- reserved jobs, paid jobs and a window ratio.

at2-3-from3 : (pw : Pinwheel) → Branch (2 ∷ 3 ∷ []) 3
at2-3-from3 pw = λ ts _ _ nc → ⊥-elim (proj₁ nc ts refl)

at2-4-from4 : (pw : Pinwheel) → Branch (2 ∷ 4 ∷ []) 4
at2-4-from4 pw = leaf pw classic slots2 (2 ∷ []) (4 ∷ []) 4 5 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at2-5-from6 : (pw : Pinwheel) → Branch (2 ∷ 5 ∷ []) 6
at2-5-from6 pw = leaf pw classic slots2 (2 ∷ []) (5 ∷ []) 6 7 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at2-5-from5 : (pw : Pinwheel) → Branch (2 ∷ 5 ∷ []) 5
at2-5-from5 pw = skip (2 ∷ 5 ∷ []) 5 5 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (2 ∷ 5 ∷ []) Q.+ recip 5)} tt) (at2-5-from6 pw)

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

at3-3-from5 : (pw : Pinwheel) → Branch (3 ∷ 3 ∷ []) 5
at3-3-from5 pw = leaf pw classic slots3 (3 ∷ []) (3 ∷ []) 5 7 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-3-from3 : (pw : Pinwheel) → Branch (3 ∷ 3 ∷ []) 3
at3-3-from3 pw = skip (3 ∷ 3 ∷ []) 3 4 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 3 ∷ []) Q.+ recip 4)} tt) (at3-3-from5 pw)

at3-4-4-from4 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 4 ∷ []) 4
at3-4-4-from4 pw = λ ts _ _ nc → ⊥-elim (proj₁ (proj₂ nc) ts refl)

-- A 19 after (3,4,5) fits in the 14-day word.
at3-4-5-19-from19 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 5 ∷ 19 ∷ []) 19
at3-4-5-19-from19 pw = leaf pw classic slots34519 (3 ∷ 4 ∷ 5 ∷ 19 ∷ []) [] 19 27 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-5-from20 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 5 ∷ []) 20
at3-4-5-from20 pw = leaf pw classic slots345 (3 ∷ 4 ∷ 5 ∷ []) [] 20 29 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-5-from19 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 5 ∷ []) 19
at3-4-5-from19 pw = splitNext (3 ∷ 4 ∷ 5 ∷ []) 19 (at3-4-5-19-from19 pw) (at3-4-5-from20 pw)

at3-4-5-from5 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 5 ∷ []) 5
at3-4-5-from5 pw = skip (3 ∷ 4 ∷ 5 ∷ []) 5 18 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 5 ∷ []) Q.+ recip 18)} tt) (at3-4-5-from19 pw)

at3-4-6-from6 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 6 ∷ []) 6
at3-4-6-from6 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (6 ∷ []) 6 7 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

-- The third exceptional prefix is discharged by the finite construction.
at3-4-7-9-from9 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 9 ∷ []) 9
at3-4-7-9-from9 pw = λ ts _ _ nc → ⊥-elim (proj₂ (proj₂ nc) ts refl)

at3-4-7-10-from16 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) 16
at3-4-7-10-from16 pw = leaf pw classic slots34710 (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) [] 16 31 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) 10
at3-4-7-10-from10 pw = skip (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) 10 15 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 7 ∷ 10 ∷ []) Q.+ recip 15)} tt) (at3-4-7-10-from16 pw)

at3-4-7-11-from11 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 11 ∷ []) 11
at3-4-7-11-from11 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (7 ∷ 11 ∷ []) 11 13 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-12-from12 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 12 ∷ []) 12
at3-4-7-12-from12 pw = leaf pw classic slots347 (3 ∷ 4 ∷ 7 ∷ []) (12 ∷ []) 12 15 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-13-from13 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 13 ∷ []) 13
at3-4-7-13-from13 pw = leaf pw classic slots347 (3 ∷ 4 ∷ 7 ∷ []) (13 ∷ []) 13 15 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-14-from14 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 14 ∷ []) 14
at3-4-7-14-from14 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (7 ∷ 14 ∷ []) 14 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-15-from16 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 15 ∷ []) 16
at3-4-7-15-from16 pw = leaf pw classic slots347 (3 ∷ 4 ∷ 7 ∷ []) (15 ∷ []) 16 7 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-15-from15 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ 15 ∷ []) 15
at3-4-7-15-from15 pw = skip (3 ∷ 4 ∷ 7 ∷ 15 ∷ []) 15 15 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 7 ∷ 15 ∷ []) Q.+ recip 15)} tt) (at3-4-7-15-from16 pw)

at3-4-7-from16 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 16
at3-4-7-from16 pw = leaf pw classic slots347 (3 ∷ 4 ∷ 7 ∷ []) [] 16 7 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-7-from15 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 15
at3-4-7-from15 pw = splitNext (3 ∷ 4 ∷ 7 ∷ []) 15 (at3-4-7-15-from15 pw) (at3-4-7-from16 pw)

at3-4-7-from14 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 14
at3-4-7-from14 pw = splitNext (3 ∷ 4 ∷ 7 ∷ []) 14 (at3-4-7-14-from14 pw) (at3-4-7-from15 pw)

at3-4-7-from13 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 13
at3-4-7-from13 pw = splitNext (3 ∷ 4 ∷ 7 ∷ []) 13 (at3-4-7-13-from13 pw) (at3-4-7-from14 pw)

at3-4-7-from12 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 12
at3-4-7-from12 pw = splitNext (3 ∷ 4 ∷ 7 ∷ []) 12 (at3-4-7-12-from12 pw) (at3-4-7-from13 pw)

at3-4-7-from11 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 11
at3-4-7-from11 pw = splitNext (3 ∷ 4 ∷ 7 ∷ []) 11 (at3-4-7-11-from11 pw) (at3-4-7-from12 pw)

at3-4-7-from10 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 10
at3-4-7-from10 pw = splitNext (3 ∷ 4 ∷ 7 ∷ []) 10 (at3-4-7-10-from10 pw) (at3-4-7-from11 pw)

at3-4-7-from9 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 9
at3-4-7-from9 pw = splitNext (3 ∷ 4 ∷ 7 ∷ []) 9 (at3-4-7-9-from9 pw) (at3-4-7-from10 pw)

at3-4-7-from7 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 7 ∷ []) 7
at3-4-7-from7 pw = skip (3 ∷ 4 ∷ 7 ∷ []) 7 8 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 7 ∷ []) Q.+ recip 8)} tt) (at3-4-7-from9 pw)

at3-4-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 8 ∷ []) 8
at3-4-8-from8 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (8 ∷ []) 8 10 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-9-from9 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 9 ∷ []) 9
at3-4-9-from9 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (9 ∷ []) 9 10 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-10-from14 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 10 ∷ []) 14
at3-4-10-10-from14 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (10 ∷ 10 ∷ []) 14 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 10 ∷ []) 10
at3-4-10-10-from10 pw = skip (3 ∷ 4 ∷ 10 ∷ 10 ∷ []) 10 13 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 10 ∷ 10 ∷ []) Q.+ recip 13)} tt) (at3-4-10-10-from14 pw)

at3-4-10-11-from11 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 11 ∷ []) 11
at3-4-10-11-from11 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (10 ∷ 11 ∷ []) 11 13 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-12-from12 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 12 ∷ []) 12
at3-4-10-12-from12 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (10 ∷ 12 ∷ []) 12 13 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-13-13-from19 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 13 ∷ 13 ∷ []) 19
at3-4-10-13-13-from19 pw = leaf pw classic slots34101313 (3 ∷ 4 ∷ 10 ∷ 13 ∷ 13 ∷ []) [] 19 37 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-13-13-from13 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 13 ∷ 13 ∷ []) 13
at3-4-10-13-13-from13 pw = skip (3 ∷ 4 ∷ 10 ∷ 13 ∷ 13 ∷ []) 13 18 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 4 ∷ 10 ∷ 13 ∷ 13 ∷ []) Q.+ recip 18)} tt) (at3-4-10-13-13-from19 pw)

at3-4-10-13-from14 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 13 ∷ []) 14
at3-4-10-13-from14 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (10 ∷ 13 ∷ []) 14 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-13-from13 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ 13 ∷ []) 13
at3-4-10-13-from13 pw = splitNext (3 ∷ 4 ∷ 10 ∷ 13 ∷ []) 13 (at3-4-10-13-13-from13 pw) (at3-4-10-13-from14 pw)

at3-4-10-from14 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ []) 14
at3-4-10-from14 pw = leaf pw classic slots34 (3 ∷ 4 ∷ []) (10 ∷ []) 14 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-4-10-from13 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ []) 13
at3-4-10-from13 pw = splitNext (3 ∷ 4 ∷ 10 ∷ []) 13 (at3-4-10-13-from13 pw) (at3-4-10-from14 pw)

at3-4-10-from12 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ []) 12
at3-4-10-from12 pw = splitNext (3 ∷ 4 ∷ 10 ∷ []) 12 (at3-4-10-12-from12 pw) (at3-4-10-from13 pw)

at3-4-10-from11 : (pw : Pinwheel) → Branch (3 ∷ 4 ∷ 10 ∷ []) 11
at3-4-10-from11 pw = splitNext (3 ∷ 4 ∷ 10 ∷ []) 11 (at3-4-10-11-from11 pw) (at3-4-10-from12 pw)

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

at3-5-5-from8 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 5 ∷ []) 8
at3-5-5-from8 pw = leaf pw classic slots35 (3 ∷ 5 ∷ []) (5 ∷ []) 8 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-5-from5 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 5 ∷ []) 5
at3-5-5-from5 pw = skip (3 ∷ 5 ∷ 5 ∷ []) 5 7 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 5 ∷ []) Q.+ recip 7)} tt) (at3-5-5-from8 pw)

at3-5-6-from6 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 6 ∷ []) 6
at3-5-6-from6 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 6 ∷ []) 6 7 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

-- With fourth deadline 7 the 12-day word leaves one free day per period.
at3-5-7-7-from12 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) 12
at3-5-7-7-from12 pw = leaf pw classic slots3577 (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) [] 12 23 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-7-from7 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) 7
at3-5-7-7-from7 pw = skip (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) 7 11 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 7 ∷ []) Q.+ recip 11)} tt) (at3-5-7-7-from12 pw)

at3-5-7-8-from11 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) 11
at3-5-7-8-from11 pw = leaf pw classic slots3578 (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) [] 11 19 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) 8
at3-5-7-8-from8 pw = skip (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) 8 10 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 8 ∷ []) Q.+ recip 10)} tt) (at3-5-7-8-from11 pw)

at3-5-7-9-from9 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 9 ∷ []) 9
at3-5-7-9-from9 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (9 ∷ []) 9 6 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-10-from13 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 10 ∷ []) 13
at3-5-7-10-from13 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (10 ∷ []) 13 16 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 10 ∷ []) 10
at3-5-7-10-from10 pw = skip (3 ∷ 5 ∷ 7 ∷ 10 ∷ []) 10 12 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 10 ∷ []) Q.+ recip 12)} tt) (at3-5-7-10-from13 pw)

at3-5-7-11-14-from28 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ 14 ∷ []) 28
at3-5-7-11-14-from28 pw = leaf pw classic slots3571113 (3 ∷ 5 ∷ 7 ∷ 11 ∷ 14 ∷ []) [] 28 55 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-11-14-from14 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ 14 ∷ []) 14
at3-5-7-11-14-from14 pw = skip (3 ∷ 5 ∷ 7 ∷ 11 ∷ 14 ∷ []) 14 27 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 11 ∷ 14 ∷ []) Q.+ recip 27)} tt) (at3-5-7-11-14-from28 pw)

at3-5-7-11-15-from28 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ 15 ∷ []) 28
at3-5-7-11-15-from28 pw = leaf pw classic slots3571113 (3 ∷ 5 ∷ 7 ∷ 11 ∷ 15 ∷ []) [] 28 55 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-11-15-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ 15 ∷ []) 15
at3-5-7-11-15-from15 pw = skip (3 ∷ 5 ∷ 7 ∷ 11 ∷ 15 ∷ []) 15 27 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 11 ∷ 15 ∷ []) Q.+ recip 27)} tt) (at3-5-7-11-15-from28 pw)

at3-5-7-11-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 16
at3-5-7-11-from16 pw = leaf pw classic slots35711 (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) [] 16 11 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-11-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 15
at3-5-7-11-from15 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 15 (at3-5-7-11-15-from15 pw) (at3-5-7-11-from16 pw)

at3-5-7-11-from14 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 14
at3-5-7-11-from14 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 14 (at3-5-7-11-14-from14 pw) (at3-5-7-11-from15 pw)

at3-5-7-11-from11 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 11
at3-5-7-11-from11 pw = skip (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) 11 13 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 11 ∷ []) Q.+ recip 13)} tt) (at3-5-7-11-from14 pw)

at3-5-7-12-13-from13 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ 13 ∷ []) 13
at3-5-7-12-13-from13 pw = leaf pw classic slots3571616 (3 ∷ 5 ∷ 7 ∷ 12 ∷ 13 ∷ []) [] 13 23 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-12-14-from14 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ 14 ∷ []) 14
at3-5-7-12-14-from14 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 7 ∷ 12 ∷ 14 ∷ []) 14 8 4
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-12-15-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ 15 ∷ []) 15
at3-5-7-12-15-from15 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 7 ∷ 12 ∷ 15 ∷ []) 15 8 4
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-12-16-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ 16 ∷ []) 16
at3-5-7-12-16-from16 pw = leaf pw classic slots3571616 (3 ∷ 5 ∷ 7 ∷ 12 ∷ 16 ∷ []) [] 16 23 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-12-17-from17 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ 17 ∷ []) 17
at3-5-7-12-17-from17 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 7 ∷ 12 ∷ 17 ∷ []) 17 19 11
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-12-18-from18 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ 18 ∷ []) 18
at3-5-7-12-18-from18 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 7 ∷ 12 ∷ 18 ∷ []) 18 19 11
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-12-19-from19 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ 19 ∷ []) 19
at3-5-7-12-19-from19 pw = leaf pw classic slots3571616 (3 ∷ 5 ∷ 7 ∷ 12 ∷ 19 ∷ []) [] 19 23 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-12-from20 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 20
at3-5-7-12-from20 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 7 ∷ 12 ∷ []) 20 11 6
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-12-from19 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 19
at3-5-7-12-from19 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 19 (at3-5-7-12-19-from19 pw) (at3-5-7-12-from20 pw)

at3-5-7-12-from18 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 18
at3-5-7-12-from18 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 18 (at3-5-7-12-18-from18 pw) (at3-5-7-12-from19 pw)

at3-5-7-12-from17 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 17
at3-5-7-12-from17 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 17 (at3-5-7-12-17-from17 pw) (at3-5-7-12-from18 pw)

at3-5-7-12-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 16
at3-5-7-12-from16 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 16 (at3-5-7-12-16-from16 pw) (at3-5-7-12-from17 pw)

at3-5-7-12-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 15
at3-5-7-12-from15 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 15 (at3-5-7-12-15-from15 pw) (at3-5-7-12-from16 pw)

at3-5-7-12-from14 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 14
at3-5-7-12-from14 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 14 (at3-5-7-12-14-from14 pw) (at3-5-7-12-from15 pw)

at3-5-7-12-from13 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 13
at3-5-7-12-from13 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 13 (at3-5-7-12-13-from13 pw) (at3-5-7-12-from14 pw)

at3-5-7-12-from12 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 12
at3-5-7-12-from12 pw = skip (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) 12 12 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 12 ∷ []) Q.+ recip 12)} tt) (at3-5-7-12-from13 pw)

at3-5-7-13-from13 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 13 ∷ []) 13
at3-5-7-13-from13 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (13 ∷ []) 13 16 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-14-from14 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 14 ∷ []) 14
at3-5-7-14-from14 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (14 ∷ []) 14 16 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-15-15-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 15 ∷ 15 ∷ []) 15
at3-5-7-15-15-from15 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 7 ∷ 15 ∷ 15 ∷ []) 15 8 4
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-15-16-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 15 ∷ 16 ∷ []) 16
at3-5-7-15-16-from16 pw = leaf pw classic slots3571616 (3 ∷ 5 ∷ 7 ∷ 15 ∷ 16 ∷ []) [] 16 23 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-15-from17 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 15 ∷ []) 17
at3-5-7-15-from17 pw = leaf pw classic slots357 (3 ∷ 5 ∷ 7 ∷ []) (15 ∷ []) 17 5 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-15-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 15 ∷ []) 16
at3-5-7-15-from16 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 15 ∷ []) 16 (at3-5-7-15-16-from16 pw) (at3-5-7-15-from17 pw)

at3-5-7-15-from15 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 15 ∷ []) 15
at3-5-7-15-from15 pw = splitNext (3 ∷ 5 ∷ 7 ∷ 15 ∷ []) 15 (at3-5-7-15-15-from15 pw) (at3-5-7-15-from16 pw)

at3-5-7-16-16-from24 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 16 ∷ 16 ∷ []) 24
at3-5-7-16-16-from24 pw = leaf pw classic slots3571616 (3 ∷ 5 ∷ 7 ∷ 16 ∷ 16 ∷ []) [] 24 35 1
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-7-16-16-from16 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 7 ∷ 16 ∷ 16 ∷ []) 16
at3-5-7-16-16-from16 pw = skip (3 ∷ 5 ∷ 7 ∷ 16 ∷ 16 ∷ []) 16 23 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 5 ∷ 7 ∷ 16 ∷ 16 ∷ []) Q.+ recip 23)} tt) (at3-5-7-16-16-from24 pw)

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

at3-5-8-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 8 ∷ 8 ∷ []) 8
at3-5-8-8-from8 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 8 ∷ 8 ∷ []) 8 5 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-8-9-from9 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 8 ∷ 9 ∷ []) 9
at3-5-8-9-from9 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 8 ∷ 9 ∷ []) 9 5 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-8-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 8 ∷ 10 ∷ []) 10
at3-5-8-10-from10 pw = leaf pw classic slots35 (3 ∷ 5 ∷ []) (8 ∷ 10 ∷ []) 10 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-8-from11 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 8 ∷ []) 11
at3-5-8-from11 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 8 ∷ []) 11 13 7
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-8-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 8 ∷ []) 10
at3-5-8-from10 pw = splitNext (3 ∷ 5 ∷ 8 ∷ []) 10 (at3-5-8-10-from10 pw) (at3-5-8-from11 pw)

at3-5-8-from9 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 8 ∷ []) 9
at3-5-8-from9 pw = splitNext (3 ∷ 5 ∷ 8 ∷ []) 9 (at3-5-8-9-from9 pw) (at3-5-8-from10 pw)

at3-5-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 8 ∷ []) 8
at3-5-8-from8 pw = splitNext (3 ∷ 5 ∷ 8 ∷ []) 8 (at3-5-8-8-from8 pw) (at3-5-8-from9 pw)

at3-5-9-from9 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 9 ∷ []) 9
at3-5-9-from9 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 9 ∷ []) 9 5 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-10-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 10 ∷ 10 ∷ []) 10
at3-5-10-10-from10 pw = leaf pw classic slots35 (3 ∷ 5 ∷ []) (10 ∷ 10 ∷ []) 10 3 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-10-11-from11 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 10 ∷ 11 ∷ []) 11
at3-5-10-11-from11 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 10 ∷ 11 ∷ []) 11 13 7
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-10-12-from12 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 10 ∷ 12 ∷ []) 12
at3-5-10-12-from12 pw = leaf pw classic slots3 (3 ∷ []) (5 ∷ 10 ∷ 12 ∷ []) 12 13 7
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-10-from13 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 10 ∷ []) 13
at3-5-10-from13 pw = leaf pw classic slots35 (3 ∷ 5 ∷ []) (10 ∷ []) 13 8 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-5-10-from12 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 10 ∷ []) 12
at3-5-10-from12 pw = splitNext (3 ∷ 5 ∷ 10 ∷ []) 12 (at3-5-10-12-from12 pw) (at3-5-10-from13 pw)

at3-5-10-from11 : (pw : Pinwheel) → Branch (3 ∷ 5 ∷ 10 ∷ []) 11
at3-5-10-from11 pw = splitNext (3 ∷ 5 ∷ 10 ∷ []) 11 (at3-5-10-11-from11 pw) (at3-5-10-from12 pw)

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

at3-7-7-8-11-from14 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ 8 ∷ 11 ∷ []) 14
at3-7-7-8-11-from14 pw = leaf pw classic slots377811 (3 ∷ 7 ∷ 7 ∷ 8 ∷ 11 ∷ []) [] 14 27 0
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-7-8-11-from11 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ 8 ∷ 11 ∷ []) 11
at3-7-7-8-11-from11 pw = skip (3 ∷ 7 ∷ 7 ∷ 8 ∷ 11 ∷ []) 11 13 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 7 ∷ 7 ∷ 8 ∷ 11 ∷ []) Q.+ recip 13)} tt) (at3-7-7-8-11-from14 pw)

at3-7-7-8-from12 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) 12
at3-7-7-8-from12 pw = leaf pw classic slots377 (3 ∷ 7 ∷ 7 ∷ []) (8 ∷ []) 12 13 3
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-7-8-from11 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) 11
at3-7-7-8-from11 pw = splitNext (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) 11 (at3-7-7-8-11-from11 pw) (at3-7-7-8-from12 pw)

at3-7-7-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) 8
at3-7-7-8-from8 pw = skip (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) 8 10 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 7 ∷ 7 ∷ 8 ∷ []) Q.+ recip 10)} tt) (at3-7-7-8-from11 pw)

at3-7-7-from9 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ []) 9
at3-7-7-from9 pw = leaf pw classic slots377 (3 ∷ 7 ∷ 7 ∷ []) [] 9 11 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-7-from8 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ []) 8
at3-7-7-from8 pw = splitNext (3 ∷ 7 ∷ 7 ∷ []) 8 (at3-7-7-8-from8 pw) (at3-7-7-from9 pw)

at3-7-7-from7 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 7 ∷ []) 7
at3-7-7-from7 pw = splitNext (3 ∷ 7 ∷ 7 ∷ []) 7 (at3-7-7-7-from7 pw) (at3-7-7-from8 pw)

at3-7-8-from8 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 8 ∷ []) 8
at3-7-8-from8 pw = leaf pw minimumFour slots3 (3 ∷ []) (7 ∷ 8 ∷ []) 8 5 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-9-from9 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 9 ∷ []) 9
at3-7-9-from9 pw = leaf pw minimumFour slots3 (3 ∷ []) (7 ∷ 9 ∷ []) 9 5 2
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-10-10-10-from14 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 10 ∷ 10 ∷ 10 ∷ []) 14
at3-7-10-10-10-from14 pw = leaf pw minimumFour slots3 (3 ∷ []) (7 ∷ 10 ∷ 10 ∷ 10 ∷ []) 14 8 4
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-10-10-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 10 ∷ 10 ∷ 10 ∷ []) 10
at3-7-10-10-10-from10 pw = skip (3 ∷ 7 ∷ 10 ∷ 10 ∷ 10 ∷ []) 10 13 (s≤s z≤n) (toWitness {a? = limit QP.<? (density (3 ∷ 7 ∷ 10 ∷ 10 ∷ 10 ∷ []) Q.+ recip 13)} tt) (at3-7-10-10-10-from14 pw)

at3-7-10-10-from11 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 10 ∷ 10 ∷ []) 11
at3-7-10-10-from11 pw = leaf pw minimumFour slots3 (3 ∷ []) (7 ∷ 10 ∷ 10 ∷ []) 11 13 7
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-10-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 10 ∷ 10 ∷ []) 10
at3-7-10-10-from10 pw = splitNext (3 ∷ 7 ∷ 10 ∷ 10 ∷ []) 10 (at3-7-10-10-10-from10 pw) (at3-7-10-10-from11 pw)

at3-7-10-from11 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 10 ∷ []) 11
at3-7-10-from11 pw = leaf pw minimumFour slots3 (3 ∷ []) (7 ∷ 10 ∷ []) 11 13 7
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-10-from10 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ 10 ∷ []) 10
at3-7-10-from10 pw = splitNext (3 ∷ 7 ∷ 10 ∷ []) 10 (at3-7-10-10-from10 pw) (at3-7-10-from11 pw)

at3-7-from11 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ []) 11
at3-7-from11 pw = leaf pw minimumFour slots3 (3 ∷ []) (7 ∷ []) 11 13 7
        (checked tt (s≤s z≤n) (N.≤ᵇ⇒≤ _ _ tt) tt (N.≤ᵇ⇒≤ _ _ tt) tt (QP.≤ᵇ⇒≤ tt))

at3-7-from10 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ []) 10
at3-7-from10 pw = splitNext (3 ∷ 7 ∷ []) 10 (at3-7-10-from10 pw) (at3-7-from11 pw)

at3-7-from9 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ []) 9
at3-7-from9 pw = splitNext (3 ∷ 7 ∷ []) 9 (at3-7-9-from9 pw) (at3-7-from10 pw)

at3-7-from8 : (pw : Pinwheel) → Branch (3 ∷ 7 ∷ []) 8
at3-7-from8 pw = splitNext (3 ∷ 7 ∷ []) 8 (at3-7-8-from8 pw) (at3-7-from9 pw)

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
