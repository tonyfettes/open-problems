{-# OPTIONS --safe --without-K #-}
module KVisits.CoreWords where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤n⇒m≤1+n; +-suc; m≤m+n; m≤n+m)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong; trans; sym)
open import KVisits.Model using (Word; hit; count; Live)

stream : List ℕ → Word
stream [] _ = 0
stream (x ∷ xs) zero = x
stream (x ∷ xs) (suc n) = stream xs n

-- A segment checks every occurrence of a chosen task. Its indices record
-- the incoming age, the number of visits and the outgoing age.
data Segment (i d : ℕ) : ℕ → List ℕ → ℕ → ℕ → Set where
  end : ∀ {a} → Segment i d a [] 0 a
  take : ∀ {a j xs c z} → hit i j ≡ 1 → suc a ≤ d →
         Segment i d 0 xs c z → Segment i d a (j ∷ xs) (suc c) z
  pass : ∀ {a j xs c z} → hit i j ≡ 0 →
         Segment i d (suc a) xs c z → Segment i d a (j ∷ xs) c z

-- The checker stops at retirement. This permits any suffix after visit k.
data Visits (i d : ℕ) : (n a : ℕ) → List ℕ → Set where
  retired : ∀ {a xs} → Visits i d 0 a xs
  served : ∀ {a j xs n} → hit i j ≡ 1 → suc a ≤ d →
           Visits i d n 0 xs → Visits i d (suc n) a (j ∷ xs)
  later : ∀ {a j xs n} → hit i j ≡ 0 →
          Visits i d (suc n) (suc a) xs → Visits i d (suc n) a (j ∷ xs)

join : ∀ {i d a xs c z n ys} → Segment i d a xs c z →
       Visits i d n z ys → Visits i d (c + n) a (xs ++ ys)
join end rest = rest
join (take eq bd seg) rest = served eq bd (join seg rest)
join {n = n} (pass {c = c} eq seg) rest with c + n | join seg rest
... | zero | _ = retired
... | suc _ | r = later eq r

relax : ∀ {i d n a b xs} → a ≤ b → Visits i d n b xs → Visits i d n a xs
relax le retired = retired
relax le (served eq bd s) = served eq (≤-trans (s≤s le) bd) s
relax le (later eq s) = later eq (relax (s≤s le) s)

-- This right fold avoids identifying left- and right-associated appends.
copies : ℕ → List ℕ → List ℕ → List ℕ
copies zero block tail = tail
copies (suc n) block tail = block ++ copies n block tail

loop : ∀ {i d a xs c n ys} (m : ℕ) → Segment i d a xs c a →
       Visits i d n a ys → Visits i d (m * c + n) a (copies m xs ys)
loop zero block rest = rest
loop {i} {d} {a} {xs} {c} {n} {ys} (suc m) block rest =
  subst (λ t → Visits i d t a (xs ++ copies m xs ys)) (sym (+-assoc c (m * c) n))
        (join block (loop m block rest))
  where open import Data.Nat.Properties using (+-assoc)

-- A step in the stream of a nonempty list shifts every subsequent window.
shift : ∀ j xs i s d → count (stream (j ∷ xs)) i (suc s) d ≡ count (stream xs) i s d
shift j xs i s zero = refl
shift j xs i s (suc d) = cong (hit i (stream xs s) +_) (shift j xs i (suc s) d)

-- If some visits remain, the first one occurs within d minus the current age.
next : ∀ {i d n a xs} (room : ℕ) → d ≤ a + room → Visits i d (suc n) a xs →
       1 ≤ count (stream xs) i 0 room
next {a = a} zero bound (served eq due rest) =
  impossible (≤-trans due (subst (_ ≤_) (+-identityʳ a) bound))
  where
  open import Data.Nat.Properties using (+-identityʳ; 1+n≰n)
  open import Data.Empty using (⊥-elim)
  impossible = λ h → ⊥-elim (1+n≰n h)
next {i} {d} {n} {a} zero bound (later {j = j} eq rest) =
  next 0 (m≤n⇒m≤1+n bound) rest
next {i} {d} {n} {a} (suc room) bound (served eq due rest) rewrite eq = s≤s z≤n
next {i} {d} {n} {a} (suc room) bound (later {j = j} {xs} eq rest) rewrite eq =
  subst (1 ≤_) (sym (shift j xs i 0 room))
        (next room (subst (d ≤_) (+-suc a room) bound) rest)

live : ∀ {i d n a xs} → Visits i d n a xs → Live n (stream xs) i d
live retired s = inj₁ z≤n
live {d = d} {a = a} p@(served eq due rest) zero = inj₂ (next d (m≤n+m d a) p)
live {d = d} {a = a} p@(later eq rest) zero = inj₂ (next d (m≤n+m d a) p)
live {i} {d} (served {j = j} {xs} eq due rest) (suc s) with live rest s
... | inj₁ enough rewrite eq = inj₁ (s≤s (subst (_ ≤_) (sym (shift j xs i 0 s)) enough))
... | inj₂ found = inj₂ (subst (1 ≤_) (sym (shift j xs i s d)) found)
live {i} {d} (later {j = j} {xs} eq rest) (suc s) with live rest s
... | inj₁ enough rewrite eq = inj₁ (subst (_ ≤_) (sym (shift j xs i 0 s)) enough)
... | inj₂ found = inj₂ (subst (1 ≤_) (sym (shift j xs i s d)) found)

finished : ∀ {i d n a xs} → Visits i d n a xs → n ≤ count (stream xs) i 0 (length xs)
finished retired = z≤n
finished {i} (served {j = j} {xs} eq bd rest) rewrite eq =
  s≤s (subst (_ ≤_) (sym (shift j xs i 0 (length xs))) (finished rest))
finished {i} (later {j = j} {xs} eq rest) rewrite eq =
  subst (_ ≤_) (sym (shift j xs i 0 (length xs))) (finished rest)

recount : ∀ {i d n a xs n′} → Visits i d n a xs → n ≡ n′ → Visits i d n′ a xs
recount p refl = p

reage : ∀ {i d n a xs a′} → Visits i d n a xs → a ≡ a′ → Visits i d n a′ xs
reage p refl = p

open import Data.List.Relation.Unary.All using (All; []; _∷_)

idle : ∀ {i d a xs} → All (λ j → hit i j ≡ 0) xs → Segment i d a xs 0 (length xs + a)
idle [] = end
idle {i} {d} {a} (eq ∷ more) = pass eq
  (subst (Segment i d (suc a) _ 0) (+-suc _ a) (idle more))

wait : ∀ {i d n xs ys} (m a : ℕ) → All (λ j → hit i j ≡ 0) xs →
       Visits i d n (m * length xs + a) ys → Visits i d n a (copies m xs ys)
wait zero a blank rest = rest
wait {i} {d} {n} {xs} {ys} (suc m) a blank rest =
  join (idle blank) (wait m (length xs + a) blank (reage rest swap))
  where
  open import Data.Nat.Solver using (module +-*-Solver)
  open +-*-Solver
  swap : length xs + m * length xs + a ≡ m * length xs + (length xs + a)
  swap = solve 3 (λ x y z → x :+ y :+ z := y :+ (x :+ z)) refl (length xs) (m * length xs) a

open import Data.List.Properties using (length-++)
length-copies : ∀ m block tail → length (copies m block tail) ≡ m * length block + length tail
length-copies zero block tail = refl
length-copies (suc m) block tail
  rewrite length-++ block {copies m block tail} | length-copies m block tail =
    sym (+-assoc (length block) (m * length block) (length tail))
  where
  open import Data.Nat.Properties using (+-assoc)

skip : ∀ {i d n a j xs} → hit i j ≡ 0 → Visits i d n (suc a) xs → Visits i d n a (j ∷ xs)
skip {n = zero} eq rest = retired
skip {n = suc n} eq rest = later eq rest
