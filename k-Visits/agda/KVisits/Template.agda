{-# OPTIONS --safe --without-K #-}
module KVisits.Template where

open import KVisits.Model
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s; _≤ᵇ_; _⊓_; _∸_; _≡ᵇ_)
import Data.Nat.Properties as N
import Data.Nat.DivMod as D
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.Bool.Base using (Bool; true; false; _∧_; T)
open import Data.Bool.Properties using (T-∧)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Sum.Base
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

allBelow : ℕ → (ℕ → Bool) → Bool
allBelow zero f = true
allBelow (suc n) f = f n ∧ allBelow n f

parts : ∀ a b → T (a ∧ b) → T a × T b
parts true b t = tt , t

lookupBelow : ∀ n f → T (allBelow n f) → ∀ i → i < n → T (f i)
lookupBelow (suc n) f cert i i<n with N.m≤n⇒m<n∨m≡n (N.≤-pred i<n)
... | Data.Sum.Base.inj₁ p = lookupBelow n f (proj₂ (parts (f n) (allBelow n f) cert)) i p
... | Data.Sum.Base.inj₂ refl = proj₁ (parts (f n) (allBelow n f) cert)

atDay : List ℕ → ℕ → ℕ
atDay [] _ = 0
atDay (x ∷ xs) zero = x
atDay (x ∷ xs) (suc i) = atDay xs i

record Pattern : Set where
  constructor cycle
  field first : ℕ
        rest : List ℕ
  period = suc (length rest)
  slots = first ∷ rest
  word : Word
  word s = atDay slots (s D.% period)
open Pattern public

shift : ∀ p i s d q → count (word p) i (s + q * period p) d ≡ count (word p) i s d
shift p i s zero q = refl
shift p i s (suc d) q =
  cong₂ _+_ (cong (λ r → hit i (atDay (slots p) r)) (D.[m+kn]%n≡m%n s q (period p)))
             (shift p i (suc s) d q)

phase : ∀ p i s d → count (word p) i s d ≡ count (word p) i (s D.% period p) d
phase p i s d = trans (cong (λ v → count (word p) i v d) (D.m≡m%n+[m/n]*n s (period p)))
                      (shift p i (s D.% period p) d (s D./ period p))

allPhases : ∀ p i d bound →
  T (allBelow (period p) (λ s → bound ≤ᵇ count (word p) i s d)) →
  ∀ s → bound ≤ count (word p) i s d
allPhases p i d bound cert s = subst (bound ≤_) (sym (phase p i s d))
  (N.≤ᵇ⇒≤ bound _ (lookupBelow (period p) _ cert (s D.% period p) (D.m%n<n s (period p))))

-- The final phase is included explicitly, so the minimum of an empty table
-- is never needed.
minBelow : ℕ → (ℕ → ℕ) → ℕ
minBelow zero f = f 0
minBelow (suc n) f = f (suc n) ⊓ minBelow n f

min≤ : ∀ n f i → i ≤ n → minBelow n f ≤ f i
min≤ zero f zero z≤n = N.≤-refl
min≤ (suc n) f i i≤n with N.m≤n⇒m<n∨m≡n i≤n
... | Data.Sum.Base.inj₁ p = N.≤-trans (N.m⊓n≤n _ _) (min≤ n f i (N.≤-pred p))
... | Data.Sum.Base.inj₂ refl = N.m⊓n≤m _ _

min≥ : ∀ n f {b} → (∀ i → i ≤ n → b ≤ f i) → b ≤ minBelow n f
min≥ zero f all = all 0 z≤n
min≥ (suc n) f all = N.⊓-glb (all (suc n) N.≤-refl)
                                   (min≥ n f (λ i le → all i (N.m≤n⇒m≤1+n le)))

free : Pattern → ℕ → ℕ
free p d = minBelow (length (rest p)) (λ s → count (word p) 0 s d)

free≤ : ∀ p d s → free p d ≤ count (word p) 0 s d
free≤ p d s = subst (free p d ≤_) (sym (phase p 0 s d))
  (min≤ (length (rest p)) _ (s D.% period p) (N.≤-pred (D.m%n<n s (period p))))

split : ∀ w i s n d → count w i s (n + d) ≡ count w i s n + count w i (n + s) d
split w i s zero d = refl
split w i s (suc n) d rewrite split w i (suc s) n d | N.+-suc n s =
  sym (N.+-assoc (hit i (w s)) (count w i (suc s) n) _)

free-plus : ∀ p n m → free p n + free p m ≤ free p (n + m)
free-plus p n m = min≥ (length (rest p)) (λ s → count (word p) 0 s (n + m)) (λ i _ → subst ((free p n + free p m) ≤_) (sym (split (word p) 0 i n m))
                                  (N.+-mono-≤ (free≤ p n i) (free≤ p m (n + i))))

extend : ∀ p a b n m → n * b ≤ free p n * a → m * b ≤ free p m * a →
                       (n + m) * b ≤ free p (n + m) * a
extend p a b n m left right rewrite N.*-distribʳ-+ b n m =
  N.≤-trans (N.+-mono-≤ left right)
   (subst (_≤ free p (n + m) * a) (N.*-distribʳ-+ a (free p n) (free p m)) (N.*-monoˡ-≤ a (free-plus p n m)))

periods : ∀ p a b q → period p * b ≤ free p (period p) * a →
                       (q * period p) * b ≤ free p (q * period p) * a
periods p a b zero per = z≤n
periods p a b (suc q) per = extend p a b (period p) (q * period p) per (periods p a b q per)

Coverage : Pattern → ℕ → ℕ → ℕ → Set
Coverage p lo a b = period p * b ≤ free p (period p) * a ×
  T (allBelow (period p) (λ j → (lo + j) * b ≤ᵇ free p (lo + j) * a))

-- Every width lo+j+qP is covered, including every j below one full period.
allWidths : ∀ p lo a b → Coverage p lo a b → ∀ d → lo ≤ d → d * b ≤ free p d * a
allWidths p lo a b (per , base) d lo≤d = subst (λ n → n * b ≤ free p n * a) (sym eq) bound
  where
  n = d ∸ lo
  j = n D.% period p
  q = n D./ period p
  eq : d ≡ (lo + j) + q * period p
  eq = trans (sym (N.m+[n∸m]≡n lo≤d))
       (trans (cong (lo +_) (D.m≡m%n+[m/n]*n n (period p))) (sym (N.+-assoc lo j _)))
  start : (lo + j) * b ≤ free p (lo + j) * a
  start = N.≤ᵇ⇒≤ _ _ (lookupBelow (period p) (λ v → (lo + v) * b ≤ᵇ free p (lo + v) * a)
                               base j (D.m%n<n n (period p)))
  bound = extend p a b (lo + j) (q * period p) start (periods p a b q per)

count-mono : ∀ w i s {a b} → a ≤ b → count w i s a ≤ count w i s b
count-mono w i s z≤n = z≤n
count-mono w i s (s≤s le) = N.+-monoʳ-≤ (hit i (w s)) (count-mono w i (suc s) le)

free-mono : ∀ p {a b} → a ≤ b → free p a ≤ free p b
free-mono p {a} {b} le = min≥ (length (rest p)) (λ s → count (word p) 0 s b)
  (λ s _ → N.≤-trans (free≤ p a s) (count-mono (word p) 0 s le))
