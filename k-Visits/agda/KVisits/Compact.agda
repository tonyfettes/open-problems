{-# OPTIONS --safe --without-K #-}
module KVisits.Compact where

open import Data.Nat.Base using (ℕ; suc; zero; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties as N using (_≟_; _<?_; ≤-trans)
open import Data.List.Base using (List; []; _∷_; length; sum)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import KVisits.Model
open import KVisits.CoreWords using (Visits; retired; served; later; live; relax; skip; recount; reage; stream)
open import KVisits.CompactTrace using (prefix; full-trace)

tally : ℕ → List ℕ → ℕ
tally i [] = 0
tally i (j ∷ xs) = hit i j + tally i xs

record Exact (k : ℕ) (ds : List ℕ) : Set where
  field
    word : List ℕ
    labels : All (_< length ds) word
    size : length word ≡ k * length ds
    quota : ∀ {i d} → At ds i d → tally i word ≡ k
    -- Each served step bounds the gap from the preceding visit or day zero.
    gaps : ∀ {i d} → At ds i d → Visits i d k 0 word

expand : ∀ {k ds} → Exact k ds → Feasible k ds
expand ex = stream (Exact.word ex) , λ p → live (Exact.gaps ex p)

hit-same : ∀ i → hit i i ≡ 1
hit-same zero = refl
hit-same (suc i) = hit-same i

hit-diff : ∀ {i j} → i ≢ j → hit i j ≡ 0
hit-diff {zero} {zero} ne = ⊥-elim (ne refl)
hit-diff {zero} {suc j} ne = refl
hit-diff {suc i} {zero} ne = refl
hit-diff {suc i} {suc j} ne = hit-diff (λ eq → ne (cong suc eq))

present : ∀ {ds i d} → At ds i d → i < length ds
present here = s≤s z≤n
present (there p) = s≤s (present p)

lookup : ∀ ds i → i < length ds → Σ ℕ (At ds i)
lookup (d ∷ ds) zero le = d , here
lookup (d ∷ ds) (suc i) (s≤s le) with lookup ds i le
... | e , p = e , there p

on-hit : ∀ {i d n a j xs} → hit i j ≡ 1 → Visits i d (suc n) a (j ∷ xs) →
         (suc a ≤ d) × Visits i d n 0 xs
on-hit eq (served _ due rest) = due , rest
on-hit eq (later bad _) with trans (sym eq) bad
... | ()

on-miss : ∀ {i d n a j xs} → hit i j ≡ 0 → Visits i d n a (j ∷ xs) →
          Visits i d n (suc a) xs
on-miss eq retired = retired
on-miss eq (later _ rest) = rest
on-miss eq (served bad _ _) with trans (sym eq) bad
... | ()

empty-trace : ∀ {i d n a} → Visits i d n a [] → n ≡ 0
empty-trace retired = refl

set : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
set f j value i with i ≟ j
... | yes _ = value
... | no _ = f i

set-same : ∀ f j v → set f j v j ≡ v
set-same f j v with j ≟ j
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

set-other : ∀ f j v i → i ≢ j → set f j v i ≡ f i
set-other f j v i ne with i ≟ j
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

mass : ℕ → (ℕ → ℕ) → ℕ
mass zero f = zero
mass (suc n) f = f zero + mass n (λ i → f (suc i))

mass-cong : ∀ n f g → (∀ i → i < n → f i ≡ g i) → mass n f ≡ mass n g
mass-cong zero f g eq = refl
mass-cong (suc n) f g eq = cong₂ _+_ (eq zero (s≤s z≤n))
         (mass-cong n (λ i → f (suc i)) (λ i → g (suc i)) (λ i lt → eq (suc i) (s≤s lt)))

mass-constant : ∀ n k → mass n (λ _ → k) ≡ n * k
mass-constant zero k = refl
mass-constant (suc n) k = cong (k +_) (mass-constant n k)

-- Decreasing one in-range quota accounts for precisely one retained day.
mass-step : ∀ n f j v → j < n → f j ≡ suc v → mass n f ≡ suc (mass n (set f j v))
mass-step (suc n) f zero v lt eq rewrite eq = refl
mass-step (suc n) f (suc j) v (s≤s lt) eq =
  trans (cong (f 0 +_) (mass-step n (λ i → f (suc i)) j v lt eq)) (trans (N.+-suc (f 0) _)
    (cong (λ x → suc (f 0 + x)) (mass-cong n _ _ shift)))
  where
  shift : ∀ i → i < n → set (λ i → f (suc i)) j v i ≡ set f (suc j) v (suc i)
  shift i _ with i ≟ j
  ... | yes refl = sym (set-same f (suc i) v)
  ... | no ne = sym (set-other f (suc j) v (suc i) (λ { refl → ne refl }))

record Packed (ds : List ℕ) (q age : ℕ → ℕ) : Set where
  field
    xs : List ℕ
    valid : All (_< length ds) xs
    total : length xs ≡ mass (length ds) q
    counts : ∀ {i d} → At ds i d → tally i xs ≡ q i
    traces : ∀ {i d} → At ds i d → Visits i d (q i) (age i) xs
open Packed

pack : ∀ source ds q age → (∀ {i d} → At ds i d → Visits i d (q i) (age i) source) →
       Packed ds q age
pack [] ds q age src = record
  { xs = []; valid = []; total = sym all-zero
  ; counts = λ p → sym (empty-trace (src p)); traces = src }
  where
  all-zero : mass (length ds) q ≡ 0
  all-zero = trans (mass-cong (length ds) q (λ _ → 0)
                           (λ i lt → empty-trace (src (proj₂ (lookup ds i lt)))))
                   (trans (mass-constant (length ds) 0) (N.*-zeroʳ (length ds)))
pack (j ∷ ys) ds q age src with j <? length ds | q j in quota-j
... | no outside | _ = pack ys ds q age rest
  where
  rest : ∀ {i d} → At ds i d → Visits i d (q i) (age i) ys
  rest {i} p = relax (N.n≤1+n (age i)) (on-miss (hit-diff {i} {j} (λ { refl → outside (present p) })) (src p))
... | yes inside | zero = pack ys ds q age rest
  where
  rest : ∀ {i d} → At ds i d → Visits i d (q i) (age i) ys
  rest {i} p with i ≟ j
  ... | yes refl = recount retired (sym quota-j)
  ... | no ne = relax (N.n≤1+n (age i)) (on-miss (hit-diff ne) (src p))
... | yes inside | suc v = result
  where
  q′ = set q j v
  age′ = set (λ i → suc (age i)) j 0

  selected : ∀ {d} → At ds j d → (suc (age j) ≤ d) × Visits j d v 0 ys
  selected p = on-hit (hit-same j) (recount (src p) quota-j)

  rest : ∀ {i d} → At ds i d → Visits i d (q′ i) (age′ i) ys
  rest {i} p with i ≟ j
  ... | yes refl = proj₂ (selected p)
  ... | no ne = on-miss (hit-diff ne) (src p)

  child = pack ys ds q′ age′ rest

  finish : ∀ {i d} → At ds i d → Visits i d (q i) (age i) (j ∷ xs child)
  finish {i} p with i ≟ j
  ... | yes refl = recount
    (served (hit-same j) (proj₁ (selected p))
       (reage (recount (traces child p) (set-same q j v)) (set-same (λ i → suc (age i)) j 0)))
    (sym quota-j)
  ... | no ne = skip (hit-diff ne)
    (reage (recount (traces child p) (set-other q j v i ne)) (set-other (λ i → suc (age i)) j 0 i ne))

  quantity : ∀ {i d} → At ds i d → tally i (j ∷ xs child) ≡ q i
  quantity {i} p with i ≟ j
  ... | yes refl rewrite hit-same j = trans (cong suc (trans (counts child p) (set-same q j v))) (sym quota-j)
  ... | no ne rewrite hit-diff ne = trans (counts child p) (set-other q j v i ne)

  result : Packed ds q age
  result = record { xs = j ∷ xs child; valid = inside ∷ valid child
                  ; total = trans (cong suc (total child)) (sym (mass-step (length ds) q j v inside quota-j))
                  ; counts = quantity; traces = finish }

compact : ∀ {k ds} → Feasible k ds → Exact k ds
compact {k} {ds} (w , legal) = record
  { word = xs built; labels = valid built
  ; size = trans (total built) (trans (mass-constant (length ds) k) (N.*-comm (length ds) k))
  ; quota = counts built; gaps = traces built }
  where
  built = pack (prefix (k * sum ds) w) ds (λ _ → k) (λ _ → 0) (full-trace w legal)
