{-# OPTIONS --safe --without-K #-}
module TwoVisits.Assembly where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; z≤n; s≤s; _≤?_)
open import Data.Nat.Properties
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
open import Data.List.Base using (List; []; _∷_; length; zipWith; _++_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.AllPairs as AP using (AllPairs)
open import Data.List.Relation.Binary.Pointwise.Base as PW using (Pointwise)
open import Data.List.Relation.Binary.Permutation.Propositional as P using (_↭_; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺; ++⁺ʳ; ↭-length)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import TwoVisits.Model
open import TwoVisits.Canonical using (place; partition; slots; anchors)
open import TwoVisits.Segments using (Groups; empty; block; Grouping; grouped; segment)
open import TwoVisits.Blocks as B using (Bounds; calendar-capacity)
open import TwoVisits.Density using (Weights; exact; bounded-count; weights-perm; split; positive-product)
open import TwoVisits.Thin using (thin-bound; rowsFrom)
open import TwoVisits.Hall using (count≤)
open import TwoVisits.Calendar using (calendar-schedule)
open import TwoVisits.Reduction using (CoreTheorem; reduce-to-core; schedule-perm)
open import TwoVisits.Local using (occupancy; LargeBlockTheorem)

join-eligible : ∀ {rs ds ts es} → Pointwise _≤_ rs ds → Pointwise _≤_ ts es →
                Pointwise _≤_ (rs ++ ts) (ds ++ es)
join-eligible PW.[] rest = rest
join-eligible (x PW.∷ xs) rest = x PW.∷ join-eligible xs rest

count-++ : ∀ u xs ys → count≤ u (xs ++ ys) ≡ count≤ u xs + count≤ u ys
count-++ u [] ys = refl
count-++ u (x ∷ xs) ys with x ≤? u
... | no _  = count-++ u xs ys
... | yes _ = cong suc (count-++ u xs ys)

zip-++ : ∀ {rs ds} ts es → Pointwise _≤_ rs ds →
         zipWith _+_ (rs ++ ts) (ds ++ es) ≡ zipWith _+_ rs ds ++ zipWith _+_ ts es
zip-++ ts es PW.[] = refl
zip-++ ts es (_ PW.∷ rest) = cong (_ ∷_) (zip-++ ts es rest)

join-count : ∀ u {rs ds} ts es → Pointwise _≤_ rs ds →
   occupancy u (rs ++ ts) (ds ++ es) ≡ occupancy u rs ds + occupancy u ts es
join-count u {rs} {ds} ts es ok rewrite zip-++ ts es ok | count-++ u rs ts
  | count-++ u (zipWith _+_ rs ds) (zipWith _+_ ts es) =
    solve 4 (λ a b c d → ((a :+ c) :+ (b :+ d)) := ((a :+ b) :+ (c :+ d)))
      refl (count≤ u rs) (count≤ u (zipWith _+_ rs ds))
           (count≤ u ts) (count≤ u (zipWith _+_ ts es))

-- A block with m>h (equivalently 2m>h+m) consumes more than half the capacity.
over-half : ∀ {q w h m} → h < m → m * suc q ≤ (h + m) * w → suc q < w + w
over-half {q} {w} {h} {m} hm = B.large-weight {h + m} {m} {q} {w} (+-monoˡ-< m hm)

record Assigned (s w : ℕ) (ds original : List ℕ) : Set where
  constructor assigned
  field
    rows : List ℕ
    permutes : rows ↭ original
    eligible : Pointwise _≤_ rows ds
    bounded : ∀ u → Bounds s u w (occupancy u rows ds)

assign : LargeBlockTheorem → ∀ {q w ds ps} → Groups ds ps → Weights (suc q) ds w → w ≤ suc q →
         Assigned (suc q) w ds ps
assign heavy empty TwoVisits.Density.empty fits = assigned [] P.refl PW.[] (λ _ → B.empty)
assign heavy {q} (block h local {ds} {ps} sorted cap legal rest) weights fits
  with split local weights
... | wl , wr , left , right , refl with assign heavy rest right (≤-trans (m≤n+m wr wl) fits)
... | assigned rs same ok bounds with length local ≤? h
...   | yes thin = assigned (orig ++ rs) (++⁺ P.refl same) (join-eligible legal ok)
      (λ u → subst (Bounds (suc q) u (wl + wr)) (sym (join-count u rs ds legal))
        (B.down {w = wl} {c = occupancy u orig local} (thin-bound h local left cap legal thin u) (bounds u)))
  where orig = rowsFrom h (length local)
...   | no thick with heavy h local left (≤-trans (m≤m+n wl wr) fits) sorted cap legal (≰⇒> thick)
...     | ls , perm , elig , up = assigned (ls ++ rs) (++⁺ perm same) (join-eligible elig ok)
    (λ u → subst (Bounds (suc q) u (wl + wr)) (sym (join-count u rs ds elig))
      (B.up {w = wl} {c = occupancy u ls local} (over-half {q} {wl} {h} {length local} (≰⇒> thick) (bounded-count left cap))
            (up u) (bounds u)))

core : LargeBlockTheorem → CoreTheorem
core heavy ds desc limit (positive , fits) with denominator ds in den | exact ds | positive-product positive
... | suc q | weights | nz with place (length ds + length ds) weights fits desc (m≤m+n _ _)
... | layout with segment layout limit desc
... | grouped {jobs} chunks jp rp with assign heavy chunks (weights-perm (↭-sym jp) weights) fits
... | assigned rs perm ok bound = schedule-perm jp (calendar-schedule jobs rs (slots layout) ok
    (subst (λ n → rs ++ slots layout ↭ days (n + n)) (sym (↭-length jp))
      (P.trans (++⁺ʳ (slots layout) (P.trans perm rp)) (partition layout)))
    (λ u _ → calendar-capacity (bound u) fits))

assemble : LargeBlockTheorem → DensityTheorem
assemble heavy = reduce-to-core (core heavy)
