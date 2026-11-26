{-# OPTIONS --safe --without-K #-}
module TwoVisits.HeavySelect where

open import Data.Nat
open import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length; take; drop; _++_)
open import Data.List.Properties using (take++drop≡id)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.AllPairs as Pairs using (AllPairs)
open import Data.List.Relation.Binary.Pointwise.Base as PW using (Pointwise)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)
open import TwoVisits.HeavyInput
open import TwoVisits.Heavy using (prefix; endpoint; endpoint-strict; eligible-from-weights)
open import TwoVisits.Residual using (complete-assignment)
open import TwoVisits.Thin using (rowsFrom)
open import TwoVisits.Density using (Weights)

private
  -- Sampling from index zero makes structural induction on the prefix length direct.
  tab : (ℕ → ℕ) → ℕ → List ℕ
  tab f zero = []
  tab f (suc k) = f 0 ∷ tab (λ j → f (suc j)) k

  tab-at : ∀ pad f k us i → i < k → at pad (tab f k ++ us) i ≡ f i
  tab-at pad f (suc k) us zero in-range = refl
  tab-at pad f (suc k) us (suc i) (s≤s in-range) = tab-at pad (λ j → f (suc j)) k us i in-range

  tab-all : ∀ {P : ℕ → Set} f k → (∀ i → i < k → P (f i)) → All P (tab f k)
  tab-all f zero p = All.[]
  tab-all f (suc k) p = p 0 (s≤s z≤n) All.∷ tab-all (λ i → f (suc i)) k (λ i lt → p (suc i) (s≤s lt))

  tab-distinct : ∀ f k → (∀ i j → i < j → j < k → f i < f j) → AllPairs _≢_ (tab f k)
  tab-distinct f zero lt = Pairs.[]
  tab-distinct f (suc k) lt = tab-all (λ j → f (suc j)) k (λ i fit → <⇒≢ (lt 0 (suc i) (s≤s z≤n) (s≤s fit)))
    Pairs.∷ tab-distinct (λ j → f (suc j)) k (λ i j ij fit → lt (suc i) (suc j) (s≤s ij) (s≤s fit))

  strict-on : ∀ (f : ℕ → ℕ) k → (∀ i → suc i < k → f i < f (suc i)) →
    ∀ i j → i < j → j < k → f i < f j
  strict-on f k step i (suc j) i<sj fit with i <? j
  ... | yes i<j = <-trans (strict-on f k step i j i<j (<⇒≤ fit)) (step j fit)
  ... | no ni rewrite ≤∧≮⇒≡ (≤-pred i<sj) ni = step j fit

  rows-fit : ∀ h ds pad → Pointwise _≤_ (rowsFrom h (length ds)) ds →
    ∀ i → i < length ds → h + suc i ≤ at pad ds i
  rows-fit h (d ∷ ds) pad (e PW.∷ es) zero lt rewrite +-comm h 1 = e
  rows-fit h (d ∷ ds) pad (e PW.∷ es) (suc i) (s≤s lt) rewrite +-suc h (suc i) =
    rows-fit (suc h) ds pad es i lt

  tab-take : ∀ f ds k pad → k ≤ length ds →
    (∀ i → i < k → f i ≤ at pad ds i) → Pointwise _≤_ (tab f k) (take k ds)
  tab-take f ds zero pad fit le = PW.[]
  tab-take f (d ∷ ds) (suc k) pad (s≤s fit) le =
    le 0 (s≤s z≤n) PW.∷ tab-take (λ j → f (suc j)) ds k pad fit (λ i lt → le (suc i) (s≤s lt))

  append-eligible : ∀ {xs ys us vs} → Pointwise _≤_ xs ys → Pointwise _≤_ us vs →
    Pointwise _≤_ (xs ++ us) (ys ++ vs)
  append-eligible PW.[] right = right
  append-eligible (x PW.∷ xs) right = x PW.∷ append-eligible xs right

record Selected (h : ℕ) (ds : List ℕ) (W S b : ℕ) : Set where
  private
    m = length ds
    D = h + m
    g = gap D ds
  field
    ps : List ℕ
    row-perm : rowsFrom h m ↭ ps
    legal : Pointwise _≤_ ps ds
    class-law : ∀ i → i < m → (g i * W ≤ suc b) ⊎
      (at 0 ps i ≡ (h + suc i) ⊔ endpoint g S b i)

select-heavy : ∀ {S W} h ds b → (wt : Weights S ds W) → W ≤ S →
  AllPairs _≤_ ds → All (_≤ h + length ds) ds →
  Pointwise _≤_ (rowsFrom h (length ds)) ds →
  budget (h + length ds) wt ≡ suc b → Selected h ds W S b
select-heavy {S} {W} h ds b wt ws ascending bounded eligible B-eq = selected
  where
  m = length ds
  D = h + m
  g = gap D ds
  d = at D ds
  w = weightAt wt
  e = endpoint g S b
  pos = λ i → (h + suc i) ⊔ e i
  boundary = classify g (gaps-decrease bounded ascending) W (suc b) m
  open Split boundary

  e-legal : ∀ i → i < k → e i ≤ d i
  e-legal i fit = eligible-from-weights g w d S b i
    (λ j ji → increasing bounded ascending j i ji)
    (λ j ji → weight-at-exact D wt j (≤-<-trans ji (<-≤-trans fit in-range)))
    (subst (prefix (λ j → g j * w j) (suc i) ≤_) B-eq
      (prefix-mono (λ j → g j * w j) (≤-trans fit in-range)))

  pos-legal : ∀ i → i < k → pos i ≤ d i
  pos-legal i fit = ⊔-lub (rows-fit h ds D eligible i (≤-trans fit in-range)) (e-legal i fit)

  step : ∀ i → suc i < k → pos i < pos (suc i)
  step i fit = ⊔-mono-< (+-monoʳ-< h ≤-refl) (endpoint-strict g S b i
    (≤-trans (<⇒≤ (heavy (suc i) fit)) (*-monoʳ-≤ (g (suc i)) ws)))

  bigs = tab pos k
  big-ds = take k ds
  lights = drop k ds
  split-ds = take++drop≡id k ds
  big-fit = tab-take pos ds k D in-range pos-legal
  bounds : All (λ p → h < p × p ≤ D) bigs
  bounds = tab-all pos k (λ i fit →
      ≤-trans (subst (suc h ≤_) (sym (+-suc h i)) (s≤s (m≤m+n h i))) (m≤m⊔n _ _)
    , ≤-trans (pos-legal i fit) (upper-at bounded i))

  finish : ∀ us → rowsFrom h m ↭ bigs ++ us → Pointwise _≤_ us lights → Selected h ds W S b
  finish us same small-fit = record
    { ps = bigs ++ us
    ; row-perm = same
    ; legal = subst (Pointwise _≤_ (bigs ++ us)) split-ds (append-eligible big-fit small-fit)
    ; class-law = classify-row
    }
    where
    classify-row : ∀ i → i < m → (g i * W ≤ suc b) ⊎ (at 0 (bigs ++ us) i ≡ pos i)
    classify-row i fit with i <? k
    ... | yes big = inj₂ (tab-at 0 pos k us i big)
    ... | no small = inj₁ (light i (≮⇒≥ small) fit)

  selected : Selected h ds W S b
  selected with complete-assignment h m bigs big-ds lights (tab-distinct pos k (strict-on pos k step)) bounds big-fit
                  (subst (Pointwise _≤_ (rowsFrom h m)) (sym split-ds) eligible)
  ... | us , same , small-fit = finish us same small-fit
