import Pinwheel.ThreeVisits.MixedPaths.Paths
import Pinwheel.ThreeVisits.OuterPressure.Calendar

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Path realization helpers (`mixed_paths.md`, Section 6, Part 1)

1. Reassigns promoted guard sources so special paths come first, then ordinary paths,
   then unused promoted guards.
2. Proves `skipCross` covers all non-crossing offsets up to any `skipCross r`.
3. Constructs `initUsed`, the consecutive prefix end `L`, the `q + H` forbidden offsets
   `forbList`, and `T = countLe initUsed T + (q + H)`.
4. Defines `leastFree` and single-path ordinary realization with its telescoping upper bound.
-/

namespace MixedInput

/-- General `findFirstTrue` helper on `Nat → Bool`. -/
def findFirstNat (p : Nat → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc => if p acc then acc else findFirstNat p fuel (acc + 1)

theorem findFirstNat_spec (p : Nat → Bool) :
    ∀ fuel acc, (∃ k, acc ≤ k ∧ k ≤ fuel + acc ∧ p k = true) →
      let res := findFirstNat p fuel acc
      acc ≤ res ∧ res ≤ fuel + acc ∧ p res = true ∧ ∀ j, acc ≤ j → j < res → p j = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc ⟨k, hk1, hk2, hpk⟩
    have : k = acc := by omega
    subst this; unfold findFirstNat
    exact ⟨Nat.le_refl _, by omega, hpk, fun _ hj1 hj2 => by omega⟩
  | succ f ih =>
    intro acc ⟨k, hk1, hk2, hpk⟩
    unfold findFirstNat
    cases hp : p acc with
    | true =>
      simp only [↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, hp, fun _ hj1 hj2 => by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : k ≠ acc := fun heq => by subst heq; rw [hp] at hpk; cases hpk
      have hrec := ih (acc + 1) ⟨k, by omega, by omega, hpk⟩
      refine ⟨by omega, by omega, hrec.2.2.1, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = acc
      · subst hj; exact hp
      · exact hrec.2.2.2 j (by omega) hj2

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne] at hnd ⊢
  rw [List.pairwise_map]
  exact hnd.imp (fun hne heq => hne (hinj _ _ heq))

private theorem contains_eq_false_of_not_mem {l : List Nat} {x : Nat} (h : x ∉ l) :
    l.contains x = false :=
  Bool.eq_false_iff.mpr (fun ht => h (List.contains_iff_mem.mp ht))

private theorem sumA_zero_eq (I : MixedInput) (ha : I.a < 2 * I.t) (start : Nat) :
    I.sumA ha start start = 0 := by
  unfold sumA; simp

private theorem sumA_succ_eq (I : MixedInput) (ha : I.a < 2 * I.t) {start stop : Nat}
    (hle : start ≤ stop) (hlt : stop < I.P) :
    I.sumA ha start (stop + 1) = I.sumA ha start stop + I.A ha ⟨stop, hlt⟩ := by
  unfold sumA
  have heq : stop + 1 - start = (stop - start) + 1 := by omega
  rw [heq, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hidx : start + (stop - start) = stop := by omega
  simp only [hidx, hlt, ↓reduceDIte]

/-! ### Part 1: `skipCross` coverage -/

theorem skipCrossAux_cover (I : MixedInput) (ha : I.a < 2 * I.t) :
    ∀ (j : Nat) (x y : Nat), 1 ≤ y → y ≤ I.skipCrossAux ha j x →
      (∃ i : Fin I.H, i.val < j ∧ y = I.crossX ha i) ∨
      (∃ x' : Nat, 1 ≤ x' ∧ x' ≤ x ∧ y = I.skipCrossAux ha j x') := by
  intro j
  induction j with
  | zero =>
    intro x y hy1 hy2
    right; exact ⟨y, hy1, hy2, rfl⟩
  | succ j ih =>
    intro x y hy1 hy2
    unfold skipCrossAux at hy2
    by_cases hj : j < I.H
    · simp only [hj, ↓reduceDIte] at hy2
      by_cases hcx : I.crossX ha ⟨j, hj⟩ ≤ I.skipCrossAux ha j x
      · simp only [hcx, ↓reduceIte] at hy2
        by_cases hy_eq : y = I.crossX ha ⟨j, hj⟩
        · left; exact ⟨⟨j, hj⟩, by dsimp only; omega, hy_eq⟩
        · by_cases hy_lt : y < I.crossX ha ⟨j, hj⟩
          · rcases ih x y hy1 (by omega) with ⟨i, hi, heq⟩ | ⟨x', hx1, hx2, heq⟩
            · left; exact ⟨i, by omega, heq⟩
            · right
              refine ⟨x', hx1, hx2, ?_⟩
              unfold skipCrossAux
              simp only [hj, ↓reduceDIte]
              have hnot : ¬ I.crossX ha ⟨j, hj⟩ ≤ I.skipCrossAux ha j x' := by omega
              simp only [hnot, ↓reduceIte]; exact heq
          · -- `crossX j < y ≤ skipCrossAux j x + 1`, so `y - 1 ≤ skipCrossAux j x`
            have hy_gt : I.crossX ha ⟨j, hj⟩ < y := by omega
            have hcr_pos : 1 ≤ I.crossX ha ⟨j, hj⟩ := by unfold crossX; omega
            rcases ih x (y - 1) (by omega) (by omega) with ⟨i, hi, heq⟩ | ⟨x', hx1, hx2, heq⟩
            · -- Impossible: `crossX i < crossX j ≤ y - 1 = crossX i`
              have hlt := I.crossX_strict ha i ⟨j, hj⟩ (by dsimp only; omega)
              omega
            · right
              refine ⟨x', hx1, hx2, ?_⟩
              unfold skipCrossAux
              simp only [hj, ↓reduceDIte]
              have hge : I.crossX ha ⟨j, hj⟩ ≤ I.skipCrossAux ha j x' := by omega
              simp only [hge, ↓reduceIte]; omega
      · simp only [hcx, ↓reduceIte] at hy2
        rcases ih x y hy1 hy2 with ⟨i, hi, heq⟩ | ⟨x', hx1, hx2, heq⟩
        · left; exact ⟨i, by omega, heq⟩
        · right
          refine ⟨x', hx1, hx2, ?_⟩
          unfold skipCrossAux
          simp only [hj, ↓reduceDIte]
          have hnot : ¬ I.crossX ha ⟨j, hj⟩ ≤ I.skipCrossAux ha j x' := by
            have := I.skipCrossAux_strict ha j
            by_cases hlt : x' < x
            · have := this x' x hlt; omega
            · have : x' = x := by omega
              subst this; exact hcx
          simp only [hnot, ↓reduceIte]; exact heq
    · simp only [hj, ↓reduceDIte] at hy2
      rcases ih x y hy1 hy2 with ⟨i, hi, heq⟩ | ⟨x', hx1, hx2, heq⟩
      · left; exact ⟨i, by omega, heq⟩
      · right
        refine ⟨x', hx1, hx2, ?_⟩
        unfold skipCrossAux; simp only [hj, ↓reduceDIte]; exact heq

theorem skipCross_cover (I : MixedInput) (ha : I.a < 2 * I.t) (r y : Nat)
    (hy1 : 1 ≤ y) (hy2 : y ≤ I.skipCross ha r) :
    (∃ i : Fin I.H, y = I.crossX ha i) ∨ (∃ r' : Nat, r' ≤ r ∧ y = I.skipCross ha r') := by
  rcases I.skipCrossAux_cover ha I.H (r + 1) y hy1 hy2 with ⟨i, _, heq⟩ | ⟨x', hx1, hx2, heq⟩
  · left; exact ⟨i, heq⟩
  · right; exact ⟨x' - 1, by omega, by unfold skipCross; rw [Nat.sub_add_cancel hx1]; exact heq⟩

/-! ### Part 2: Reassigning promoted guard sources -/

/-- Indices of special paths in `plan.paths`, in increasing order. -/
def specPos (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  (List.range plan.paths.length).filter (fun idx =>
    if h : idx < plan.paths.length then plan.paths[idx].2.2 else false)

/-- Indices of ordinary paths in `plan.paths`, in increasing order. -/
def ordPos (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  (List.range plan.paths.length).filter (fun idx =>
    if h : idx < plan.paths.length then !plan.paths[idx].2.2 else false)

theorem specPos_pairwise_lt (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.specPos ha plan).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem ordPos_pairwise_lt (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.ordPos ha plan).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem specPos_nodup (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.specPos ha plan).Nodup :=
  (I.specPos_pairwise_lt ha plan).imp (fun h => Nat.ne_of_lt h)

theorem ordPos_nodup (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.ordPos ha plan).Nodup :=
  (I.ordPos_pairwise_lt ha plan).imp (fun h => Nat.ne_of_lt h)

theorem mem_specPos_iff (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (idx : Nat) :
    idx ∈ I.specPos ha plan ↔ ∃ h : idx < plan.paths.length, plan.paths[idx].2.2 = true := by
  unfold specPos
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hlt, h⟩; rw [dite_eq_left hlt] at h; exact ⟨hlt, h⟩
  · rintro ⟨hlt, h⟩; exact ⟨hlt, by rw [dite_eq_left hlt]; exact h⟩

theorem mem_ordPos_iff (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (idx : Nat) :
    idx ∈ I.ordPos ha plan ↔ ∃ h : idx < plan.paths.length, plan.paths[idx].2.2 = false := by
  unfold ordPos
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hlt, h⟩; rw [dite_eq_left hlt] at h; simp at h; exact ⟨hlt, h⟩
  · rintro ⟨hlt, h⟩; exact ⟨hlt, by rw [dite_eq_left hlt, h]; rfl⟩

theorem specPos_add_ordPos_len (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.specPos ha plan).length + (I.ordPos ha plan).length = plan.paths.length := by
  unfold specPos ordPos
  have hgen : ∀ (l : List Nat) (p : Nat → Bool),
      (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
    intro l p
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons]
      cases p a <;> simp <;> omega
  have h := hgen (List.range plan.paths.length)
    (fun idx => if h : idx < plan.paths.length then plan.paths[idx].2.2 else false)
  have hcongr : (List.range plan.paths.length).filter (fun idx =>
      !(if h : idx < plan.paths.length then plan.paths[idx].2.2 else false)) =
      (List.range plan.paths.length).filter (fun idx =>
        if h : idx < plan.paths.length then !plan.paths[idx].2.2 else false) := by
    apply List.filter_congr; intro x hx
    rw [List.mem_range] at hx
    rw [dite_eq_left hx, dite_eq_left hx]
  rw [hcongr, List.length_range] at h
  exact h

/-- Bijection on `0 .. min P M - 1` placing special paths first, then ordinary paths, then unused. -/
def promSlot (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (idx : Nat) : Nat :=
  if h : idx < plan.paths.length then
    if plan.paths[idx].2.2 then (I.specPos ha plan).idxOf idx
    else (I.specPos ha plan).length + (I.ordPos ha plan).idxOf idx
  else idx

theorem idxOf_lt_of_mem {α : Type} [DecidableEq α] {l : List α} {a : α} (h : a ∈ l) :
    l.idxOf a < l.length :=
  List.idxOf_lt_length_iff.mpr h

theorem getElem_idxOf_of_mem {α : Type} [DecidableEq α] {l : List α} {a : α} (h : a ∈ l) :
    l[l.idxOf a]'(idxOf_lt_of_mem h) = a :=
  List.getElem_idxOf (idxOf_lt_of_mem h)

theorem promSlot_lt (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {idx : Nat} (hidx : idx < min I.P (I.M ha)) :
    I.promSlot ha plan idx < min I.P (I.M ha) := by
  have hlen := plan.length_le
  have hsum := I.specPos_add_ordPos_len ha plan
  unfold promSlot
  by_cases h : idx < plan.paths.length
  · rw [dite_eq_left h]
    cases hsp : plan.paths[idx].2.2 with
    | true =>
      simp only [↓reduceIte]
      have hmem : idx ∈ I.specPos ha plan := (I.mem_specPos_iff ha plan idx).mpr ⟨h, hsp⟩
      have hlt := idxOf_lt_of_mem hmem; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmem : idx ∈ I.ordPos ha plan := (I.mem_ordPos_iff ha plan idx).mpr ⟨h, hsp⟩
      have hlt := idxOf_lt_of_mem hmem; omega
  · rw [dite_eq_right h]; exact hidx

theorem promSlot_inj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {i j : Nat} (heq : I.promSlot ha plan i = I.promSlot ha plan j) : i = j := by
  have hsum := I.specPos_add_ordPos_len ha plan
  unfold promSlot at heq
  by_cases hi : i < plan.paths.length <;> by_cases hj : j < plan.paths.length
  · rw [dite_eq_left hi, dite_eq_left hj] at heq
    cases hsi : plan.paths[i].2.2 <;> cases hsj : plan.paths[j].2.2
    · rw [hsi, hsj] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have hmi : i ∈ I.ordPos ha plan := (I.mem_ordPos_iff ha plan i).mpr ⟨hi, hsi⟩
      have hmj : j ∈ I.ordPos ha plan := (I.mem_ordPos_iff ha plan j).mpr ⟨hj, hsj⟩
      have hidx : (I.ordPos ha plan).idxOf i = (I.ordPos ha plan).idxOf j := by omega
      have h1 := getElem_idxOf_of_mem hmi
      have h2 := getElem_idxOf_of_mem hmj
      rw [← h1, ← h2]; congr 1
    · rw [hsi, hsj] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have hmj : j ∈ I.specPos ha plan := (I.mem_specPos_iff ha plan j).mpr ⟨hj, hsj⟩
      have hlt := idxOf_lt_of_mem hmj; omega
    · rw [hsi, hsj] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have hmi : i ∈ I.specPos ha plan := (I.mem_specPos_iff ha plan i).mpr ⟨hi, hsi⟩
      have hlt := idxOf_lt_of_mem hmi; omega
    · rw [hsi, hsj] at heq; simp only [↓reduceIte] at heq
      have hmi : i ∈ I.specPos ha plan := (I.mem_specPos_iff ha plan i).mpr ⟨hi, hsi⟩
      have hmj : j ∈ I.specPos ha plan := (I.mem_specPos_iff ha plan j).mpr ⟨hj, hsj⟩
      have h1 := getElem_idxOf_of_mem hmi
      have h2 := getElem_idxOf_of_mem hmj
      rw [← h1, ← h2]; congr 1
  · rw [dite_eq_left hi, dite_eq_right hj] at heq
    cases hsi : plan.paths[i].2.2
    · rw [hsi] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have hmi : i ∈ I.ordPos ha plan := (I.mem_ordPos_iff ha plan i).mpr ⟨hi, hsi⟩
      have hlt := idxOf_lt_of_mem hmi; omega
    · rw [hsi] at heq; simp only [↓reduceIte] at heq
      have hmi : i ∈ I.specPos ha plan := (I.mem_specPos_iff ha plan i).mpr ⟨hi, hsi⟩
      have hlt := idxOf_lt_of_mem hmi; omega
  · rw [dite_eq_right hi, dite_eq_left hj] at heq
    cases hsj : plan.paths[j].2.2
    · rw [hsj] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have hmj : j ∈ I.ordPos ha plan := (I.mem_ordPos_iff ha plan j).mpr ⟨hj, hsj⟩
      have hlt := idxOf_lt_of_mem hmj; omega
    · rw [hsj] at heq; simp only [↓reduceIte] at heq
      have hmj : j ∈ I.specPos ha plan := (I.mem_specPos_iff ha plan j).mpr ⟨hj, hsj⟩
      have hlt := idxOf_lt_of_mem hmj; omega
  · rw [dite_eq_right hi, dite_eq_right hj] at heq; exact heq

theorem promSlot_surj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {s : Nat} (hs : s < min I.P (I.M ha)) :
    ∃ idx < min I.P (I.M ha), I.promSlot ha plan idx = s := by
  have hlen := plan.length_le
  have hsum := I.specPos_add_ordPos_len ha plan
  by_cases h1 : s < (I.specPos ha plan).length
  · let idx := (I.specPos ha plan)[s]
    have hmem : idx ∈ I.specPos ha plan := List.getElem_mem h1
    rcases (I.mem_specPos_iff ha plan idx).mp hmem with ⟨hlt, hsp⟩
    refine ⟨idx, by omega, ?_⟩
    unfold promSlot; rw [dite_eq_left hlt]; simp only [hsp, ↓reduceIte]
    exact getElem_indexOf_eq (I.specPos_nodup ha plan) h1
  · by_cases h2 : s < plan.paths.length
    · let j := s - (I.specPos ha plan).length
      have hj : j < (I.ordPos ha plan).length := by omega
      let idx := (I.ordPos ha plan)[j]
      have hmem : idx ∈ I.ordPos ha plan := List.getElem_mem hj
      rcases (I.mem_ordPos_iff ha plan idx).mp hmem with ⟨hlt, hord⟩
      refine ⟨idx, by omega, ?_⟩
      unfold promSlot; rw [dite_eq_left hlt]; simp only [hord, Bool.false_eq_true, ↓reduceIte]
      rw [getElem_indexOf_eq (I.ordPos_nodup ha plan) hj]; omega
    · refine ⟨s, hs, ?_⟩
      unfold promSlot; rw [dite_eq_right h2]

/-- Reassigned guard `skipCross` rank (`0 .. G + g - 1`) for guard `k : Fin G`. -/
def guardReRank (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (k : Fin I.G) : Nat :=
  if I.G - I.M ha ≤ k.val ∧ k.val < I.G - I.M ha + min I.P (I.M ha) then
    I.U + I.promSlot ha plan (k.val - (I.G - I.M ha))
  else
    I.guardInitRank ha k

/-- Reassigned guard source offset for guard `k : Fin G`. -/
def guardSrc (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (k : Fin I.G) : Nat :=
  I.skipCross ha (I.guardReRank ha plan k)

theorem guardReRank_lt (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (k : Fin I.G) :
    I.guardReRank ha plan k < I.G + I.g := by
  have huM := I.u_le_G_sub_M ha
  have hM := I.M_le_G ha
  have hz := I.z_le_g
  unfold guardReRank
  split
  · rename_i h
    have hlt := I.promSlot_lt ha plan (idx := k.val - (I.G - I.M ha)) (by omega)
    unfold U; omega
  · exact I.guardInitRank_lt ha k

theorem guardReRank_eq_guardInitRank_perm (I : MixedInput) (ha : I.a < 2 * I.t)
    (plan : I.PathPlan ha) (k : Fin I.G) :
    ∃ k' : Fin I.G, I.guardReRank ha plan k = I.guardInitRank ha k' := by
  have huM := I.u_le_G_sub_M ha
  have hM := I.M_le_G ha
  unfold guardReRank
  split
  · rename_i h
    let s := I.promSlot ha plan (k.val - (I.G - I.M ha))
    have hs : s < min I.P (I.M ha) := I.promSlot_lt ha plan (by omega)
    refine ⟨⟨I.G - I.M ha + s, by omega⟩, ?_⟩
    unfold guardInitRank
    have h1 : ¬ I.G - I.M ha + s < I.u := by omega
    have h2 : I.G - I.M ha ≤ I.G - I.M ha + s ∧ I.G - I.M ha + s < I.G - I.M ha + min I.P (I.M ha) := by omega
    simp only [h1, h2, and_self, ↓reduceIte]
    omega
  · exact ⟨k, rfl⟩

theorem guardInitRank_mem_guardReRank (I : MixedInput) (ha : I.a < 2 * I.t)
    (plan : I.PathPlan ha) (k' : Fin I.G) :
    ∃ k : Fin I.G, I.guardReRank ha plan k = I.guardInitRank ha k' := by
  have huM := I.u_le_G_sub_M ha
  have hM := I.M_le_G ha
  by_cases h : I.G - I.M ha ≤ k'.val ∧ k'.val < I.G - I.M ha + min I.P (I.M ha)
  · rcases I.promSlot_surj ha plan (s := k'.val - (I.G - I.M ha)) (by omega) with ⟨idx, hidx, hslot⟩
    refine ⟨⟨I.G - I.M ha + idx, by omega⟩, ?_⟩
    unfold guardReRank guardInitRank
    have h1 : I.G - I.M ha ≤ I.G - I.M ha + idx ∧ I.G - I.M ha + idx < I.G - I.M ha + min I.P (I.M ha) := by omega
    have h2 : ¬ k'.val < I.u := by omega
    simp only [h1, h2, h, and_self, ↓reduceIte]
    have hsub : I.G - I.M ha + idx - (I.G - I.M ha) = idx := by omega
    rw [hsub, hslot]
  · refine ⟨k', ?_⟩
    unfold guardReRank; simp only [h, ↓reduceIte]

theorem guardReRank_inj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {k1 k2 : Fin I.G} (heq : I.guardReRank ha plan k1 = I.guardReRank ha plan k2) : k1 = k2 := by
  have huM := I.u_le_G_sub_M ha
  have hM := I.M_le_G ha
  have hz := I.z_le_g
  unfold guardReRank at heq
  split at heq <;> split at heq
  · rename_i h1 h2
    have hp : I.promSlot ha plan (k1.val - (I.G - I.M ha)) =
        I.promSlot ha plan (k2.val - (I.G - I.M ha)) := by omega
    have := I.promSlot_inj ha plan hp
    exact Fin.ext (by omega)
  · rename_i h1 h2
    have hlt := I.promSlot_lt ha plan (idx := k1.val - (I.G - I.M ha)) (by omega)
    unfold guardInitRank U at heq
    by_cases ha1 : k2.val < I.u
    · simp only [ha1, ↓reduceIte] at heq; omega
    · simp only [ha1, h2, ↓reduceIte] at heq
      by_cases ha2 : k2.val < I.G - I.M ha <;> simp only [ha2, ↓reduceIte] at heq <;> omega
  · rename_i h1 h2
    have hlt := I.promSlot_lt ha plan (idx := k2.val - (I.G - I.M ha)) (by omega)
    unfold guardInitRank U at heq
    by_cases ha1 : k1.val < I.u
    · simp only [ha1, ↓reduceIte] at heq; omega
    · simp only [ha1, h1, ↓reduceIte] at heq
      by_cases ha2 : k1.val < I.G - I.M ha <;> simp only [ha2, ↓reduceIte] at heq <;> omega
  · exact (I.initRanks_disjoint ha).2.1 k1 k2 heq

theorem guardSrc_inj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {k1 k2 : Fin I.G} (h : I.guardSrc ha plan k1 = I.guardSrc ha plan k2) : k1 = k2 :=
  I.guardReRank_inj ha plan (I.skipCross_injective ha h)

theorem guardSrc_ne_outer (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (k : Fin I.G) (i : Fin I.g) : I.guardSrc ha plan k ≠ I.outerInitOff ha i := by
  intro heq
  have hr := I.skipCross_injective ha heq
  rcases I.guardReRank_eq_guardInitRank_perm ha plan k with ⟨k', hk'⟩
  rw [hk'] at hr
  exact (I.initRanks_disjoint ha).2.2 i k' hr.symm

theorem guardSrc_ne_cross (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (k : Fin I.G) (j : Fin I.H) : I.guardSrc ha plan k ≠ I.crossX ha j :=
  I.skipCross_ne_crossX ha _ j

theorem guardSrc_urgent (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (k : Fin I.G) (hk : k.val < I.u) : I.guardSrc ha plan k = k.val + 1 := by
  have huM := I.u_le_G_sub_M ha
  unfold guardSrc guardReRank
  have hnot : ¬ (I.G - I.M ha ≤ k.val ∧ k.val < I.G - I.M ha + min I.P (I.M ha)) := by omega
  simp only [hnot, ↓reduceIte]
  exact I.guardInitOff_eq_of_lt_u ha k hk

theorem guardSrc_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (k : Fin I.G) :
    1 ≤ I.guardSrc ha plan k ∧ I.guardSrc ha plan k ≤ I.G + I.g + I.H ∧ I.guardSrc ha plan k ≤ 2 * I.a := by
  have hlt := I.guardReRank_lt ha plan k
  have hbd := I.skipCross_bounds ha (I.guardReRank ha plan k)
  have h2a := I.G_add_g_add_H_le_two_a ha
  unfold guardSrc; omega

theorem guardSrc_spec (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (l : Nat) (hl : l < (I.specPos ha plan).length) :
    let idx := (I.specPos ha plan)[l]
    have hidx : idx < plan.paths.length := ((I.mem_specPos_iff ha plan idx).mp (List.getElem_mem hl)).1
    let g : Fin I.G := ⟨I.G - I.M ha + idx, by have := plan.length_le; have := I.M_le_G ha; omega⟩
    I.guardSrc ha plan g = I.skipCross ha (I.U + l) := by
  intro idx hidx g
  have hsp : plan.paths[idx].2.2 = true := ((I.mem_specPos_iff ha plan idx).mp (List.getElem_mem hl)).2
  have hlen := plan.length_le
  unfold guardSrc guardReRank
  have h1 : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + min I.P (I.M ha) := by dsimp only [g]; omega
  simp only [h1, and_self, ↓reduceIte]
  congr 1; congr 1
  have hsub : g.val - (I.G - I.M ha) = idx := by dsimp only [g]; omega
  rw [hsub]
  unfold promSlot; rw [dite_eq_left hidx]; simp only [hsp, ↓reduceIte]
  exact getElem_indexOf_eq (I.specPos_nodup ha plan) hl

/-- For any `idx < plan.paths.length`, `idx ≤ plan.paths[idx].1` since all paths are non-empty. -/
theorem path_start_ge_idx (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    ∀ idx : Nat, (h : idx < plan.paths.length) → idx ≤ plan.paths[idx].1 := by
  intro idx
  induction idx with
  | zero => intro _; exact Nat.zero_le _
  | succ idx ih =>
    intro h
    have hprev := ih (by omega)
    have hch := plan.chain (idx + 1) h
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hch
    have hmem := plan.nonempty_mem _ (List.getElem_mem (by omega : idx < plan.paths.length))
    omega

/-! ### Part 3: Initial occupied set, prefix `L`, forbidden offsets `forbList`, and threshold `T` -/

/-- Special path column for special path number `l < nSpec`: `⌊(D + U) / 2⌋ + (l + 1)`. -/
def specCol (I : MixedInput) (l : Nat) : Nat := (I.D + I.U) / 2 + (l + 1)

theorem specCol_gt_init (I : MixedInput) (ha : I.a < 2 * I.t) (l : Nat) :
    I.G + I.g + I.H < I.specCol l := by
  have h2a := I.G_add_g_add_H_le_two_a ha
  have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
  unfold specCol; omega

theorem specCol_gt_cross (I : MixedInput) (ha : I.a < 2 * I.t) (l : Nat) (j : Fin I.H) :
    I.crossX ha j < I.specCol l := by
  have hcb := (I.crossX_bounds ha j).1
  unfold specCol; omega

theorem specCol_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (l : Nat) (hl : l < (I.specPos ha plan).length) :
    let idx := (I.specPos ha plan)[l]
    have hidx : idx < plan.paths.length := ((I.mem_specPos_iff ha plan idx).mp (List.getElem_mem hl)).1
    let i : Fin I.P := ⟨plan.paths[idx].1, by
      have hm := plan.nonempty_mem _ (List.getElem_mem hidx)
      have := I.Ppos_le_P ha; omega⟩
    let x := I.skipCross ha (I.U + l)
    let g : Fin (I.a + I.C) := ⟨I.G - I.M ha + idx, by have := plan.length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩
    x + I.A ha i ≤ I.specCol l ∧
    I.specCol l + I.B ha i ≤ I.D ∧
    I.specCol l - x ≤ I.S g ha ∧
    I.q + I.H + (I.u + l + 1) + I.B ha i ≤ I.specCol l := by
  intro idx hidx i x g
  have hl_le_idx : 0 + l ≤ idx :=
    strict_getElem_ge (I.specPos_pairwise_lt ha plan) (fun _ _ => Nat.zero_le _) hl
  have hidx_le_i : idx ≤ i.val := I.path_start_ge_idx ha plan idx hidx
  have hpm := I.pair_margin ha i
  have hBA := I.B_le_A ha i
  have hx := I.skipCross_bounds ha (I.U + l)
  have huU : I.u ≤ I.U := by unfold U; omega
  have hav : I.D ≤ 2 * I.S g ha := by
    have h := (I.availGuard_iff ha ⟨I.G - I.M ha + idx, by have := plan.length_le; have := I.M_le_G ha; omega⟩).mpr
      (by dsimp only; omega)
    unfold availGuard at h; rw [decide_eq_true_iff] at h; exact h
  dsimp only [x, specCol] at hx ⊢
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- List of all `G + g + H + nSpec` initially occupied offsets (before ordinary and zero paths). -/
def initUsedList (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  ((List.range (I.G + I.g)).map (I.skipCross ha)) ++
  ((List.finRange I.H).map (I.crossX ha)) ++
  ((List.range (I.specPos ha plan).length).map I.specCol)

theorem initUsedList_length (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.initUsedList ha plan).length = I.G + I.g + I.H + (I.specPos ha plan).length := by
  unfold initUsedList; simp; omega

theorem initUsedList_mem_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    ∀ x ∈ I.initUsedList ha plan, 1 ≤ x ∧ x ≤ I.D := by
  intro x hx
  unfold initUsedList at hx
  rcases List.mem_append.mp hx with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨r, hr, rfl⟩
      rw [List.mem_range] at hr
      have hbd := I.skipCross_bounds ha r
      have h2a := I.G_add_g_add_H_le_two_a ha
      have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
      omega
    · rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
      have hcb := (I.crossX_bounds ha j).2
      have hpos : 1 ≤ I.crossX ha j := by unfold crossX; omega
      omega
  · rcases List.mem_map.mp h3 with ⟨l, hl, rfl⟩
    rw [List.mem_range] at hl
    have hsb := I.specCol_bounds ha plan l hl
    have hpos : 1 ≤ I.specCol l := by unfold specCol; omega
    omega

theorem initUsedList_nodup (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.initUsedList ha plan).Nodup := by
  unfold initUsedList
  have hnd1 : ((List.range (I.G + I.g)).map (I.skipCross ha)).Nodup :=
    nodup_map_of_inj List.nodup_range (fun _ _ heq => I.skipCross_injective ha heq)
  have hnd2 : ((List.finRange I.H).map (I.crossX ha)).Nodup :=
    nodup_map_of_inj (List.nodup_finRange I.H) (fun i j heq => by
      by_cases hlt : i.val < j.val
      · have := I.crossX_strict ha i j hlt; omega
      · by_cases hgt : j.val < i.val
        · have := I.crossX_strict ha j i hgt; omega
        · exact Fin.ext (by omega))
  have hnd3 : ((List.range (I.specPos ha plan).length).map I.specCol).Nodup :=
    nodup_map_of_inj List.nodup_range (fun _ _ heq => by unfold specCol at heq; omega)
  have hd12 : ∀ x ∈ (List.range (I.G + I.g)).map (I.skipCross ha),
      x ∉ (List.finRange I.H).map (I.crossX ha) := by
    intro x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨r, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨j, _, heq⟩
    exact I.skipCross_ne_crossX ha r j heq.symm
  have hd13 : ∀ x ∈ (List.range (I.G + I.g)).map (I.skipCross ha),
      x ∉ (List.range (I.specPos ha plan).length).map I.specCol := by
    intro x hx1 hx3
    rcases List.mem_map.mp hx1 with ⟨r, hr, rfl⟩
    rw [List.mem_range] at hr
    rcases List.mem_map.mp hx3 with ⟨l, _, heq⟩
    have hbd := (I.skipCross_bounds ha r).2
    have hgt := I.specCol_gt_init ha l
    omega
  have hd23 : ∀ x ∈ (List.finRange I.H).map (I.crossX ha),
      x ∉ (List.range (I.specPos ha plan).length).map I.specCol := by
    intro x hx2 hx3
    rcases List.mem_map.mp hx2 with ⟨j, _, rfl⟩
    rcases List.mem_map.mp hx3 with ⟨l, _, heq⟩
    have hgt := I.specCol_gt_cross ha l j
    omega
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hnd1, hnd2, fun x hx1 y hy2 heq => hd12 x hx1 (heq ▸ hy2)⟩, hnd3, ?_⟩
  intro x hx12 y hy3 heq
  rcases List.mem_append.mp hx12 with hx1 | hx2
  · exact hd13 x hx1 (heq ▸ hy3)
  · exact hd23 x hx2 (heq ▸ hy3)

/-- Predicate for membership in `initUsedList`. -/
def initUsed (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (x : Nat) : Bool :=
  (I.initUsedList ha plan).contains x

/-- Pure helper: for any `Nodup` list `u` with all elements in `[1, D]`,
`(rangeClosed 1 D).filter (u.contains ·)` has length `u.length`. -/
theorem filter_rangeClosed_contains_length {D : Nat} {u : List Nat}
    (hnd : u.Nodup) (hbd : ∀ x ∈ u, 1 ≤ x ∧ x ≤ D) :
    ((rangeClosed 1 D).filter (fun x => u.contains x)).length = u.length := by
  -- Both lists are `Nodup` and have the exact same elements, so they are permutations!
  have hnd1 : ((rangeClosed 1 D).filter (fun x => u.contains x)).Nodup :=
    ((rangeClosed_pairwise_lt 1 D).filter _).imp (fun h => Nat.ne_of_lt h)
  have hiff : ∀ x, x ∈ (rangeClosed 1 D).filter (fun x => u.contains x) ↔ x ∈ u := by
    intro x
    rw [List.mem_filter, mem_rangeClosed, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hbd x h, h⟩⟩
  exact List.Perm.length_eq ((List.perm_ext_iff_of_nodup hnd1 hnd).mpr hiff)

/-- End `L` of the longest consecutive prefix of `initUsed` starting at `1`. -/
def prefixEndL (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : Nat :=
  findFirstNat (fun x => !I.initUsed ha plan (x + 1)) I.D 0

theorem prefixEndL_spec (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    I.prefixEndL ha plan ≤ I.D ∧
    I.initUsed ha plan (I.prefixEndL ha plan + 1) = false ∧
    (∀ y, 1 ≤ y → y ≤ I.prefixEndL ha plan → I.initUsed ha plan y = true) := by
  have hex : ∃ k, 0 ≤ k ∧ k ≤ I.D ∧ (!I.initUsed ha plan (k + 1)) = true := by
    refine ⟨I.D, Nat.zero_le _, Nat.le_refl _, ?_⟩
    unfold initUsed
    rw [Bool.not_eq_true']
    exact contains_eq_false_of_not_mem (fun hmem => by
      have := I.initUsedList_mem_bounds ha plan (I.D + 1) hmem; omega)
  have h := findFirstNat_spec (fun x => !I.initUsed ha plan (x + 1)) I.D 0 hex
  dsimp only [prefixEndL]
  refine ⟨by omega, ?_, ?_⟩
  · have ht := h.2.2.1; rw [Bool.not_eq_true'] at ht; exact ht
  · intro y hy1 hy2
    have hf := h.2.2.2 (y - 1) (Nat.zero_le _) (by omega)
    rw [Nat.sub_add_cancel hy1] at hf
    cases hc : I.initUsed ha plan y with
    | true => rfl
    | false => rw [hc] at hf; cases hf

theorem guardSrc_le_prefixEndL (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (k : Fin I.G) : I.guardSrc ha plan k ≤ I.prefixEndL ha plan := by
  have hL := I.prefixEndL_spec ha plan
  by_cases hle : I.guardSrc ha plan k ≤ I.prefixEndL ha plan
  · exact hle
  · exfalso
    have hlt : I.prefixEndL ha plan + 1 ≤ I.guardSrc ha plan k := by omega
    have hcov := I.skipCross_cover ha (I.guardReRank ha plan k) (I.prefixEndL ha plan + 1) (by omega) hlt
    have hmem : I.prefixEndL ha plan + 1 ∈ I.initUsedList ha plan := by
      unfold initUsedList
      rcases hcov with ⟨j, hj⟩ | ⟨r', hr', heq⟩
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, hj.symm⟩))
      · have hlt_r := I.guardReRank_lt ha plan k
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨r', List.mem_range.mpr (by omega), heq.symm⟩))
    have ht : I.initUsed ha plan (I.prefixEndL ha plan + 1) = true := by
      unfold initUsed; exact List.contains_iff_mem.mpr hmem
    rw [hL.2.1] at ht; cases ht

theorem G_add_g_le_prefixEndL (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    I.G + I.g ≤ I.prefixEndL ha plan := by
  by_cases h0 : I.G + I.g = 0
  · omega
  · have hL := I.prefixEndL_spec ha plan
    have hbd := (I.skipCross_bounds ha (I.G + I.g - 1)).1
    by_cases hle : I.skipCross ha (I.G + I.g - 1) ≤ I.prefixEndL ha plan
    · omega
    · exfalso
      have hcov := I.skipCross_cover ha (I.G + I.g - 1) (I.prefixEndL ha plan + 1) (by omega) (by omega)
      have hmem : I.prefixEndL ha plan + 1 ∈ I.initUsedList ha plan := by
        unfold initUsedList
        rcases hcov with ⟨j, hj⟩ | ⟨r', hr', heq⟩
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, hj.symm⟩))
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨r', List.mem_range.mpr (by omega), heq.symm⟩))
      have ht : I.initUsed ha plan (I.prefixEndL ha plan + 1) = true := by
        unfold initUsed; exact List.contains_iff_mem.mpr hmem
      rw [hL.2.1] at ht; cases ht

/-- The `q + H` forbidden offsets (the first `q + H` unused offsets in `[1, D]`). -/
def forbList (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  ((rangeClosed 1 I.D).filter (fun x => !I.initUsed ha plan x)).take (I.q + I.H)

/-- Virtual start `T` for ordinary paths: last forbidden offset, or `L` if `q + H = 0`. -/
def ordT (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : Nat :=
  if h : 0 < (I.forbList ha plan).length then
    (I.forbList ha plan)[(I.forbList ha plan).length - 1]
  else
    I.prefixEndL ha plan

theorem specPos_le_P (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.specPos ha plan).length ≤ I.P := by
  have h1 := I.specPos_add_ordPos_len ha plan
  have h2 := plan.length_le; omega

theorem forbList_length (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.forbList ha plan).length = I.q + I.H := by
  unfold forbList
  rw [List.length_take]
  have hcomp := length_filter_complement (rangeClosed 1 I.D) (I.initUsed ha plan)
  have hrc : (rangeClosed 1 I.D).length = I.D := by rw [rangeClosed_length]; omega
  have hused : ((rangeClosed 1 I.D).filter (I.initUsed ha plan)).length =
      I.G + I.g + I.H + (I.specPos ha plan).length := by
    rw [← I.initUsedList_length ha plan]
    exact filter_rangeClosed_contains_length (I.initUsedList_nodup ha plan) (I.initUsedList_mem_bounds ha plan)
  have hsp := I.specPos_le_P ha plan
  have hR2a : I.R ≤ 2 * I.a := by have := (I.count_identities ha).2.2.2.2.2.2.2.1; omega
  have har : I.a ≤ I.r := by have := I.dOff_add_a; omega
  have hDr := I.hDr
  have hqH2 : I.q + I.H ≤ 2 * I.r := by
    have htq := I.t_add_q_lt_two_r
    have hHle : I.H ≤ I.t := by unfold H; omega
    by_cases hPH : 0 < I.P + I.H
    · have := (I.q_add_H_bounds ha hPH).1; omega
    · omega
  unfold R at hR2a; omega

theorem forbList_props (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.forbList ha plan).Pairwise (· < ·) ∧
    (∀ x ∈ I.forbList ha plan, I.prefixEndL ha plan < x ∧ x ≤ I.ordT ha plan ∧
      I.ordT ha plan ≤ I.D ∧ I.initUsed ha plan x = false) ∧
    I.ordT ha plan = countLe ((rangeClosed 1 I.D).filter (I.initUsed ha plan)) (I.ordT ha plan) + (I.q + I.H) ∧
    I.prefixEndL ha plan + (I.q + I.H) ≤ I.ordT ha plan ∧
    I.ordT ha plan ≤ I.R + (I.q + I.H) := by
  have hfl := I.forbList_length ha plan
  have hL := I.prefixEndL_spec ha plan
  let free := (rangeClosed 1 I.D).filter (fun x => !I.initUsed ha plan x)
  have hfree_pw : free.Pairwise (· < ·) := filter_pairwise_lt (rangeClosed_pairwise_lt 1 I.D) _
  have hforb_pw : (I.forbList ha plan).Pairwise (· < ·) := hfree_pw.take
  have hfree_len : I.q + I.H ≤ free.length := by
    have h := I.forbList_length ha plan
    unfold forbList at h; rw [List.length_take] at h; dsimp only [free]; omega
  have hfree_mem : ∀ x ∈ free, I.prefixEndL ha plan < x ∧ x ≤ I.D ∧ I.initUsed ha plan x = false := by
    intro x hx
    rw [List.mem_filter, mem_rangeClosed, Bool.not_eq_true'] at hx
    refine ⟨?_, hx.1.2, hx.2⟩
    by_cases hle : x ≤ I.prefixEndL ha plan
    · have := hL.2.2 x hx.1.1 hle; rw [hx.2] at this; cases this
    · omega
  -- Helper: `countLe (rangeClosed 1 D) M = M` for `M ≤ D`
  have hrc_count : ∀ M, M ≤ I.D → countLe (rangeClosed 1 I.D) M = M := by
    intro M hMD
    unfold countLe rangeClosed
    rw [List.countP_map]
    have hgen : ∀ (n m : Nat), m ≤ n →
        ((List.range n).countP (fun k => decide (1 + k ≤ m))) = m := by
      intro n
      induction n with
      | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0; rfl
      | succ n ih =>
        intro m hm
        rw [List.range_succ, List.countP_append, List.countP_singleton]
        by_cases hlt : m ≤ n
        · have hnot : ¬ (1 + n ≤ m) := by omega
          simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih m hlt
        · have heq : m = n + 1 := by omega
          subst heq
          have hle1 : 1 + n ≤ n + 1 := by omega
          simp only [hle1, decide_true, ↓reduceIte]
          have hall : (List.range n).countP (fun k => decide (1 + k ≤ n + 1)) = n := by
            have h : (List.range n).countP (fun k => decide (1 + k ≤ n + 1)) = (List.range n).length :=
              List.countP_eq_length.mpr (fun k hk => by rw [List.mem_range] at hk; exact decide_eq_true (by omega))
            rw [List.length_range] at h; exact h
          omega
    have hD1 : I.D + 1 - 1 = I.D := by omega
    rw [hD1]
    exact hgen I.D M hMD
  -- Compute `countLe free T = q + H` and `T ≤ D`
  have hT_le_D : I.ordT ha plan ≤ I.D := by
    unfold ordT
    by_cases hpos : 0 < (I.forbList ha plan).length
    · rw [dite_eq_left hpos]
      have hmem : (I.forbList ha plan)[(I.forbList ha plan).length - 1] ∈ free :=
        List.mem_of_mem_take (List.getElem_mem (l := I.forbList ha plan) (by omega))
      exact (hfree_mem _ hmem).2.1
    · rw [dite_eq_right hpos]; exact hL.1
  have hcnt_free : countLe free (I.ordT ha plan) = I.q + I.H := by
    by_cases hpos : 0 < (I.forbList ha plan).length
    · have hTeq : I.ordT ha plan = free[I.q + I.H - 1]'(by omega) := by
        unfold ordT; rw [dite_eq_left hpos]
        have hget : (I.forbList ha plan)[(I.forbList ha plan).length - 1]'(by omega) =
            free[(I.forbList ha plan).length - 1]'(by omega) := List.getElem_take
        rw [hget]; congr 1; omega
      have hge := countLe_ge_of_getElem_le hfree_pw (k := I.q + I.H - 1) (M := I.ordT ha plan)
        (by omega) (by rw [hTeq]; exact Nat.le_refl _)
      have hle : countLe free (I.ordT ha plan) ≤ I.q + I.H := by
        by_cases hmore : I.q + I.H < free.length
        · have hlt := pairwise_lt_getElem hfree_pw (by omega : I.q + I.H - 1 < free.length) hmore (by omega)
          rw [← hTeq] at hlt
          exact countLe_le_of_lt_getElem hfree_pw hmore hlt
        · have hcl : countLe free (I.ordT ha plan) ≤ free.length := List.countP_le_length
          omega
      omega
    · have hqH0 : I.q + I.H = 0 := by omega
      have hTeq : I.ordT ha plan = I.prefixEndL ha plan := by unfold ordT; rw [dite_eq_right hpos]
      rw [hTeq, hqH0]
      unfold countLe; rw [List.countP_eq_zero]
      intro x hx; have := (hfree_mem x hx).1; simp; omega
  have hT_eq : I.ordT ha plan =
      countLe ((rangeClosed 1 I.D).filter (I.initUsed ha plan)) (I.ordT ha plan) + (I.q + I.H) := by
    have hcomp := countLe_filter_complement (I.initUsed ha plan) I.D (I.ordT ha plan)
    rw [hrc_count (I.ordT ha plan) hT_le_D] at hcomp
    have hfree_eq : countLe ((rangeClosed 1 I.D).filter (fun x => !I.initUsed ha plan x)) (I.ordT ha plan) =
        I.q + I.H := hcnt_free
    omega
  -- `L ≤ countLe used T` since `1 .. L` are all in `used` and `L ≤ T`
  have hL_le_T : I.prefixEndL ha plan ≤ I.ordT ha plan := by
    unfold ordT
    by_cases hpos : 0 < (I.forbList ha plan).length
    · rw [dite_eq_left hpos]
      have hmem : (I.forbList ha plan)[(I.forbList ha plan).length - 1] ∈ free :=
        List.mem_of_mem_take (List.getElem_mem (l := I.forbList ha plan) (by omega))
      exact Nat.le_of_lt (hfree_mem _ hmem).1
    · rw [dite_eq_right hpos]; exact Nat.le_refl _
  have hL_le_cnt : I.prefixEndL ha plan ≤
      countLe ((rangeClosed 1 I.D).filter (I.initUsed ha plan)) (I.ordT ha plan) := by
    have hcomp := countLe_filter_complement (I.initUsed ha plan) I.D (I.prefixEndL ha plan)
    rw [hrc_count (I.prefixEndL ha plan) hL.1] at hcomp
    have h0 : countLe ((rangeClosed 1 I.D).filter (fun x => !I.initUsed ha plan x)) (I.prefixEndL ha plan) = 0 := by
      unfold countLe; rw [List.countP_eq_zero]
      intro x hx; have := (hfree_mem x hx).1; simp; omega
    have hmono : countLe ((rangeClosed 1 I.D).filter (I.initUsed ha plan)) (I.prefixEndL ha plan) ≤
        countLe ((rangeClosed 1 I.D).filter (I.initUsed ha plan)) (I.ordT ha plan) := by
      unfold countLe
      apply List.countP_mono_left
      intro x _ hx; simp only [decide_eq_true_eq] at hx ⊢; omega
    omega
  have hT_le_R : I.ordT ha plan ≤ I.R + (I.q + I.H) := by
    have h1 : countLe ((rangeClosed 1 I.D).filter (I.initUsed ha plan)) (I.ordT ha plan) ≤
        ((rangeClosed 1 I.D).filter (I.initUsed ha plan)).length := List.countP_le_length
    have h2 : ((rangeClosed 1 I.D).filter (I.initUsed ha plan)).length =
        I.G + I.g + I.H + (I.specPos ha plan).length := by
      rw [← I.initUsedList_length ha plan]
      exact filter_rangeClosed_contains_length (I.initUsedList_nodup ha plan) (I.initUsedList_mem_bounds ha plan)
    have hsp := I.specPos_le_P ha plan
    unfold R; omega
  refine ⟨hforb_pw, ?_, hT_eq, by omega, hT_le_R⟩
  intro x hx
  have hmem_free : x ∈ free := List.mem_of_mem_take hx
  have hm := hfree_mem x hmem_free
  refine ⟨hm.1, ?_, hT_le_D, hm.2.2⟩
  have hpos : 0 < (I.forbList ha plan).length := List.length_pos_of_mem hx
  unfold ordT; rw [dite_eq_left hpos]
  rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
  exact pairwise_lt_le_of_le hforb_pw hk (by omega) (by omega)

/-! ### Part 4: `leastFree` and single ordinary path realization -/

/-- Least integer `p ≥ lo` not in `used`. -/
def leastFree (used : List Nat) (lo : Nat) : Nat :=
  lo + findFirstNat (fun k => !used.contains (lo + k)) used.length 0

private theorem exists_free_within (used : List Nat) (lo : Nat) :
    ∃ k, 0 ≤ k ∧ k ≤ used.length ∧ (!used.contains (lo + k)) = true := by
  by_cases hex : ∃ k, k ≤ used.length ∧ !used.contains (lo + k) = true
  · rcases hex with ⟨k, hk1, hk2⟩; exact ⟨k, Nat.zero_le _, hk1, hk2⟩
  · exfalso
    have hall : ∀ k < used.length + 1, lo + k ∈ used := by
      intro k hk
      by_cases hmem : lo + k ∈ used
      · exact hmem
      · exfalso; apply hex; refine ⟨k, by omega, ?_⟩
        rw [Bool.not_eq_true']; exact contains_eq_false_of_not_mem hmem
    let seg := (List.range (used.length + 1)).map (fun k => lo + k)
    have hnd : seg.Nodup := nodup_map_of_inj List.nodup_range (fun _ _ h => by omega)
    have hsub : ∀ x ∈ seg, x ∈ used := by
      intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk; exact hall k hk
    have hle : seg.length ≤ used.length := by
      have hgen : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
        intro a
        induction a with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons x xs ih =>
          intro b hnd_a hsub_a
          rw [List.nodup_cons] at hnd_a
          have hxb : x ∈ b := hsub_a x (List.mem_cons_self ..)
          have hperm := List.perm_cons_erase hxb
          have hsub' : ∀ y ∈ xs, y ∈ b.erase x := by
            intro y hy
            have hyb : y ∈ b := hsub_a y (List.mem_cons_of_mem x hy)
            have hne : y ≠ x := fun heq => hnd_a.1 (heq ▸ hy)
            exact (List.mem_erase_of_ne hne).mpr hyb
          have hlen := ih (b.erase x) hnd_a.2 hsub'
          have hbe : (b.erase x).length + 1 = b.length := by
            have := hperm.length_eq; simp at this; omega
          simp; omega
      exact hgen seg used hnd hsub
    have hseg_len : seg.length = used.length + 1 := by simp [seg]
    omega

theorem leastFree_spec (used : List Nat) (lo : Nat) :
    lo ≤ leastFree used lo ∧
    leastFree used lo ∉ used ∧
    (∀ w, lo ≤ w → w < leastFree used lo → w ∈ used) := by
  have h := findFirstNat_spec (fun k => !used.contains (lo + k)) used.length 0 (exists_free_within used lo)
  unfold leastFree
  refine ⟨by omega, ?_, ?_⟩
  · have ht := h.2.2.1; rw [Bool.not_eq_true'] at ht
    intro hmem; have := List.contains_iff_mem.mpr hmem; rw [ht] at this; cases this
  · intro w hw1 hw2
    have hf := h.2.2.2 (w - lo) (Nat.zero_le _) (by omega)
    rw [Nat.add_sub_of_le hw1] at hf
    cases hc : used.contains w with
    | true => exact List.contains_iff_mem.mp hc
    | false => rw [hc] at hf; cases hf

/-- Count of elements of `used` in `(a, b]`. -/
def countInRange (used : List Nat) (a b : Nat) : Nat :=
  (used.filter (fun w => decide (a < w ∧ w ≤ b))).length

theorem countInRange_add (used : List Nat) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    countInRange used a b + countInRange used b c = countInRange used a c := by
  unfold countInRange
  induction used with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : a < x ∧ x ≤ b
    · have h2 : ¬ (b < x ∧ x ≤ c) := by omega
      have h3 : a < x ∧ x ≤ c := by omega
      rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · by_cases h2 : b < x ∧ x ≤ c
      · have h3 : a < x ∧ x ≤ c := by omega
        rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · have h3 : ¬ (a < x ∧ x ≤ c) := by omega
        rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact ih

theorem leastFree_step_bound (used : List Nat) (v d : Nat) (hd : 0 < d) :
    leastFree used (v + d) ≤ v + d + countInRange used v (leastFree used (v + d)) := by
  have hsp := leastFree_spec used (v + d)
  let p := leastFree used (v + d)
  let seg := (List.range (p - (v + d))).map (fun k => v + d + k)
  have hnd : seg.Nodup := nodup_map_of_inj List.nodup_range (fun _ _ h => by omega)
  have hsub : ∀ w ∈ seg, w ∈ used.filter (fun w => decide (v < w ∧ w ≤ p)) := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨hsp.2.2 (v + d + k) (by omega) (by omega), by omega, by omega⟩
  have hgen : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hnd_a hsub_a
      rw [List.nodup_cons] at hnd_a
      have hxb : x ∈ b := hsub_a x (List.mem_cons_self ..)
      have hperm := List.perm_cons_erase hxb
      have hsub' : ∀ y ∈ xs, y ∈ b.erase x := by
        intro y hy
        exact (List.mem_erase_of_ne (fun (heq : y = x) => hnd_a.1 (heq ▸ hy))).mpr (hsub_a y (List.mem_cons_of_mem x hy))
      have hlen := ih (b.erase x) hnd_a.2 hsub'
      have hbe : (b.erase x).length + 1 = b.length := by have := hperm.length_eq; simp at this; omega
      simp; omega
  have hle := hgen seg (used.filter (fun w => decide (v < w ∧ w ≤ p))) hnd hsub
  have hseglen : seg.length = p - (v + d) := by simp [seg]
  dsimp only [p] at hle hseglen
  unfold countInRange; omega

/-- Realize one ordinary path `[start, stop)` sequentially starting from virtual predecessor `v0`
against fixed `usedBefore`. Returns `(lastP, cols)` where `cols` has length `stop - start`. -/
def realizeOneOrdAux (I : MixedInput) (ha : I.a < 2 * I.t) (usedBefore : List Nat)
    (start : Nat) (v0 : Nat) : Nat → Nat × List Nat
  | 0 => (v0, [])
  | len + 1 =>
      let (vPrev, cols) := I.realizeOneOrdAux ha usedBefore start v0 len
      let aVal := if h : start + len < I.P then I.A ha ⟨start + len, h⟩ else 0
      let p := leastFree usedBefore (vPrev + aVal)
      (p, cols ++ [p])

theorem realizeOneOrdAux_length (I : MixedInput) (ha : I.a < 2 * I.t) (usedBefore : List Nat)
    (start v0 : Nat) : ∀ len : Nat, (I.realizeOneOrdAux ha usedBefore start v0 len).2.length = len := by
  intro len
  induction len with
  | zero => rfl
  | succ len ih =>
    unfold realizeOneOrdAux; simp [ih]

theorem realizeOneOrdAux_spec (I : MixedInput) (ha : I.a < 2 * I.t) (usedBefore : List Nat)
    (start v0 : Nat) :
    ∀ (len : Nat) (hle : start + len ≤ I.Ppos ha),
      let res := I.realizeOneOrdAux ha usedBefore start v0 len
      v0 ≤ res.1 ∧
      res.1 ≤ v0 + I.sumA ha start (start + len) + countInRange usedBefore v0 res.1 ∧
      (∀ c ∈ res.2, c ∉ usedBefore ∧ v0 < c ∧ c ≤ res.1) ∧
      res.2.Pairwise (· < ·) ∧
      (∀ k : Nat, (hk : k < len) →
        let prev := if _ : k = 0 then v0 else res.2[k - 1]'(by rw [I.realizeOneOrdAux_length]; omega)
        let ai := I.A ha ⟨start + k, by have := I.Ppos_le_P ha; omega⟩
        prev + ai ≤ res.2[k]'(by rw [I.realizeOneOrdAux_length]; omega)) ∧
      (len = 0 ∧ res.1 = v0 ∨ ∃ h : 0 < len, res.2[len - 1]'(by rw [I.realizeOneOrdAux_length]; omega) = res.1) := by
  intro len
  induction len with
  | zero =>
    intro _
    dsimp only [realizeOneOrdAux]
    rw [Nat.add_zero, I.sumA_zero_eq ha]
    refine ⟨Nat.le_refl _, Nat.le_add_right _ _, (fun _ h => by cases h), List.Pairwise.nil,
      (fun _ h => by omega), Or.inl ⟨rfl, rfl⟩⟩
  | succ len ih =>
    intro hle
    rcases ih (by omega) with ⟨hv0, hup, hmem, hpw, hstep, hlast⟩
    have hlen := I.realizeOneOrdAux_length ha usedBefore start v0 len
    have hPpos := I.Ppos_le_P ha
    have hltP : start + len < I.P := by omega
    have hApos : 0 < I.A ha ⟨start + len, hltP⟩ := (I.A_pos_iff ha ⟨start + len, hltP⟩).mpr (by dsimp only; omega)
    let vPrev := (I.realizeOneOrdAux ha usedBefore start v0 len).1
    let cols := (I.realizeOneOrdAux ha usedBefore start v0 len).2
    have hcl : cols.length = len := hlen
    let p := leastFree usedBefore (vPrev + I.A ha ⟨start + len, hltP⟩)
    have hlf := leastFree_spec usedBefore (vPrev + I.A ha ⟨start + len, hltP⟩)
    have hsb := leastFree_step_bound usedBefore vPrev (I.A ha ⟨start + len, hltP⟩) hApos
    have hsum_eq : I.sumA ha start (start + (len + 1)) =
        I.sumA ha start (start + len) + I.A ha ⟨start + len, hltP⟩ := by
      rw [← Nat.add_assoc, I.sumA_succ_eq ha (by omega) hltP]
    have hcnt_add := countInRange_add usedBefore hv0 (by dsimp only [vPrev, p] at hlf ⊢; omega : vPrev ≤ p)
    have hres_eq : I.realizeOneOrdAux ha usedBefore start v0 (len + 1) = (p, cols ++ [p]) := by
      unfold realizeOneOrdAux; rw [dite_eq_left hltP]
    have hfst : (I.realizeOneOrdAux ha usedBefore start v0 (len + 1)).1 = p := congrArg Prod.fst hres_eq
    have hsnd : (I.realizeOneOrdAux ha usedBefore start v0 (len + 1)).2 = cols ++ [p] := congrArg Prod.snd hres_eq
    have hget_eq : ∀ (idx : Nat) (h1 : idx < (I.realizeOneOrdAux ha usedBefore start v0 (len + 1)).2.length)
        (h2 : idx < (cols ++ [p]).length),
        (I.realizeOneOrdAux ha usedBefore start v0 (len + 1)).2[idx]'h1 = (cols ++ [p])[idx]'h2 := by
      intro idx h1 h2
      have h := hsnd
      revert h1; rw [h]; intro h1; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfst]; dsimp only [vPrev, p] at hv0 hlf ⊢; omega
    · rw [hfst, hsum_eq]; dsimp only [vPrev, p] at hup hsb hcnt_add ⊢; omega
    · rw [hfst, hsnd]; intro c hc
      have hlt_p : vPrev < p := by dsimp only [vPrev, p] at hlf ⊢; omega
      rcases List.mem_append.mp hc with hc | hc
      · have := hmem c hc; dsimp only [vPrev] at hlt_p
        exact ⟨this.1, this.2.1, Nat.le_trans this.2.2 (Nat.le_of_lt hlt_p)⟩
      · simp only [List.mem_singleton] at hc; subst hc
        exact ⟨hlf.2.1, by dsimp only [vPrev] at hlt_p; omega, Nat.le_refl _⟩
    · rw [hsnd, List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      have := (hmem x hx).2.2; dsimp only [vPrev, p] at hlf ⊢; omega
    · intro k hk
      dsimp only
      rw [hget_eq k (by rw [I.realizeOneOrdAux_length]; omega) (by simp [hcl]; omega)]
      have hprev_l : (if h0 : k = 0 then v0 else (I.realizeOneOrdAux ha usedBefore start v0 (len + 1)).2[k - 1]'(by rw [I.realizeOneOrdAux_length]; omega)) =
          (if h0 : k = 0 then v0 else (cols ++ [p])[k - 1]'(by simp [hcl]; omega)) := by
        by_cases h0 : k = 0
        · simp only [h0, ↓reduceDIte]
        · simp only [h0, ↓reduceDIte]; exact hget_eq (k - 1) _ _
      rw [hprev_l]
      by_cases hlt : k < len
      · have hprev_eq : (if h0 : k = 0 then v0 else (cols ++ [p])[k - 1]'(by simp [hcl]; omega)) =
            (if h0 : k = 0 then v0 else cols[k - 1]'(by omega)) := by
          by_cases h0 : k = 0
          · simp only [h0, ↓reduceDIte]
          · simp only [h0, ↓reduceDIte]; rw [List.getElem_append_left (by omega)]
        rw [hprev_eq, List.getElem_append_left (by omega)]
        exact hstep k hlt
      · have heqk : k = len := by omega
        subst heqk
        have hget : (cols ++ [p])[k]'(by simp [hcl]) = p := by
          rw [List.getElem_append_right (by omega)]; simp [hcl]
        rw [hget]
        have hprev_eq : (if h0 : k = 0 then v0 else (cols ++ [p])[k - 1]'(by simp [hcl]; omega)) = vPrev := by
          by_cases h0 : k = 0
          · subst h0; simp only [↓reduceDIte]
            rcases hlast with ⟨_, hv⟩ | ⟨hpos, _⟩
            · exact hv.symm
            · omega
          · simp only [h0, ↓reduceDIte]
            rw [List.getElem_append_left (by omega)]
            rcases hlast with ⟨hk0, _⟩ | ⟨_, hlast_eq⟩
            · omega
            · exact hlast_eq
        rw [hprev_eq]; exact hlf.1
    · right; refine ⟨by omega, ?_⟩
      rw [hfst, hget_eq (len + 1 - 1) (by rw [I.realizeOneOrdAux_length]; omega) (by simp [hcl])]
      rw [List.getElem_append_right (by omega)]; simp [hcl]

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
