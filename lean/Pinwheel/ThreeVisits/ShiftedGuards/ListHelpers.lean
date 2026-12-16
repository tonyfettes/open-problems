import Pinwheel.ThreeVisits.OuterPressure.Calendar

/-!
# Pure `List Nat` Combinatorics Helpers for Shifted Guards

Reusable pure-`List Nat` utilities for:
1. `countLe` properties on `Nodup` and strictly increasing (`Pairwise (· < ·)`) lists.
2. `findFirstNat` and `leastFree` (least unblocked natural number `≥ start`).
3. `freeRange D blocked` (strictly increasing list of unblocked indices in `{1, ..., D}`).
4. `largestFree D blocked k` (largest `k` unblocked indices in `{1, ..., D}`).
5. `sortNat` (insertion sort turning any `Nodup` list into a `Pairwise (· < ·)` list).
-/

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure

/-! ## Private list-cardinality & range helpers -/

theorem pairwise_lt_nodup {l : List Nat} (hp : l.Pairwise (· < ·)) : l.Nodup :=
  hp.imp (fun h => Nat.ne_of_lt h)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha_in : a ∈ l₂ := hsub a (by simp)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hrec := ih hnd.2 hsub'
    have hlen : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha_in
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha_in
    simp only [List.length_cons]
    omega

private theorem posRange_pairwise_lt (n : Nat) :
    ((List.range n).map (· + 1)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun {a b} h => by omega)

private theorem mem_posRange {n x : Nat} :
    x ∈ (List.range n).map (· + 1) ↔ 1 ≤ x ∧ x ≤ n := by
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · intro ⟨h1, h2⟩
    exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩

private theorem countLe_eq_length_filter (l : List Nat) (M : Nat) :
    countLe l M = (l.filter (fun x => decide (x ≤ M))).length := by
  unfold countLe
  rw [List.countP_eq_length_filter]

private theorem countLe_filter_complement_list (l : List Nat) (p : Nat → Bool) (M : Nat) :
    countLe (l.filter (fun x => !p x)) M + countLe (l.filter p) M = countLe l M := by
  unfold countLe
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> simp [hpa, List.countP_cons] <;> omega

private theorem pairwise_drop {α : Type} {r : α → α → Prop} {l : List α}
    (hp : l.Pairwise r) (n : Nat) :
    (l.drop n).Pairwise r := by
  induction n generalizing l with
  | zero => simpa using hp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      cases hp with
      | cons _ hpas =>
        simpa using ih hpas

/-! ## 1. `countLe` helpers for `Nodup` and strictly increasing lists -/

theorem countLe_append (l₁ l₂ : List Nat) (M : Nat) :
    countLe (l₁ ++ l₂) M = countLe l₁ M + countLe l₂ M := by
  unfold countLe
  exact List.countP_append

theorem countLe_le_length (l : List Nat) (M : Nat) :
    countLe l M ≤ l.length := by
  unfold countLe
  exact List.countP_le_length

theorem countLe_mono_M (l : List Nat) {M₁ M₂ : Nat} (h : M₁ ≤ M₂) :
    countLe l M₁ ≤ countLe l M₂ := by
  unfold countLe
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.countP_cons, List.countP_cons]
    by_cases h1 : a ≤ M₁
    · have h2 : a ≤ M₂ := Nat.le_trans h1 h
      simp [h1, h2]
      exact ih
    · by_cases h2 : a ≤ M₂
      · simp [h1, h2]; omega
      · simp [h1, h2]; exact ih

theorem countLe_le_self_of_pos_nodup {l : List Nat} (hnd : l.Nodup)
    (hpos : ∀ x ∈ l, 1 ≤ x) (M : Nat) :
    countLe l M ≤ M := by
  rw [countLe_eq_length_filter]
  have hndf : (l.filter (fun x => decide (x ≤ M))).Nodup := hnd.filter _
  have hsub : ∀ x ∈ l.filter (fun x => decide (x ≤ M)), x ∈ (List.range M).map (· + 1) := by
    intro x hx
    rw [List.mem_filter, decide_eq_true_eq] at hx
    exact mem_posRange.mpr ⟨hpos x hx.1, hx.2⟩
  have hle := nodup_length_le_of_subset hndf hsub
  simp only [List.length_map, List.length_range] at hle
  exact hle

theorem countLe_getElem_eq_succ {l : List Nat} (hp : l.Pairwise (· < ·))
    {i : Nat} (hi : i < l.length) :
    countLe l l[i] = i + 1 := by
  have hge : i + 1 ≤ countLe l l[i] := countLe_ge_of_getElem_le hp hi (Nat.le_refl _)
  have hle : countLe l l[i] ≤ i + 1 := by
    by_cases hnext : i + 1 < l.length
    · have hlt : l[i] < l[i + 1] := pairwise_lt_getElem hp hi hnext (by omega)
      exact countLe_le_of_lt_getElem hp hnext hlt
    · have hlen := countLe_le_length l l[i]
      omega
  omega

theorem countLe_pred_getElem_eq {l : List Nat} (hp : l.Pairwise (· < ·))
    {i : Nat} (hi : i < l.length) (hpos : 0 < l[i]) :
    countLe l (l[i] - 1) = i := by
  have hle : countLe l (l[i] - 1) ≤ i :=
    countLe_le_of_lt_getElem hp hi (by omega)
  cases i with
  | zero => omega
  | succ i' =>
    have hi' : i' < l.length := by omega
    have hlt : l[i'] < l[i' + 1] := pairwise_lt_getElem hp hi' hi (by omega)
    have hge : i' + 1 ≤ countLe l (l[i' + 1] - 1) :=
      countLe_ge_of_getElem_le hp hi' (by omega)
    omega

theorem countLe_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) (M : Nat) :
    countLe l₁ M = countLe l₂ M := by
  unfold countLe
  exact hp.countP_eq _

theorem countLe_sublist {l₁ l₂ : List Nat} (hnd : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) (M : Nat) :
    countLe l₁ M ≤ countLe l₂ M := by
  rw [countLe_eq_length_filter, countLe_eq_length_filter]
  have hndf : (l₁.filter (fun x => decide (x ≤ M))).Nodup := hnd.filter _
  have hsubf : ∀ x ∈ l₁.filter (fun x => decide (x ≤ M)),
      x ∈ l₂.filter (fun x => decide (x ≤ M)) := by
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hsub x hx.1, hx.2⟩
  exact nodup_length_le_of_subset hndf hsubf

theorem countLe_add_of_disjoint_sub {l₁ l₂ : List Nat}
    (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂)
    (hpos1 : ∀ x ∈ l₁, 1 ≤ x) (hpos2 : ∀ x ∈ l₂, 1 ≤ x) (M : Nat) :
    countLe l₁ M + countLe l₂ M ≤ M := by
  rw [← countLe_append]
  have hnd : (l₁ ++ l₂).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, by
    intro a ha b hb heq
    exact hdisj a ha (heq ▸ hb)⟩
  have hpos : ∀ x ∈ l₁ ++ l₂, 1 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hpos1 x h1
    · exact hpos2 x h2
  exact countLe_le_self_of_pos_nodup hnd hpos M

/-! ## 2. `findFirstNat` & `leastFree` -/

/-- Search `start, start + 1, ..., start + fuel - 1` for the smallest `x` with `p x = true`;
returns `start + fuel` if none satisfy `p`. -/
def findFirstNat (p : Nat → Bool) : Nat → Nat → Nat
  | 0, start => start
  | fuel + 1, start => if p start then start else findFirstNat p fuel (start + 1)

theorem findFirstNat_spec (p : Nat → Bool) (fuel start : Nat) :
    start ≤ findFirstNat p fuel start ∧
    findFirstNat p fuel start ≤ start + fuel ∧
    (∀ j, start ≤ j → j < findFirstNat p fuel start → p j = false) ∧
    (findFirstNat p fuel start < start + fuel → p (findFirstNat p fuel start) = true) := by
  induction fuel generalizing start with
  | zero =>
    refine ⟨Nat.le_refl _, by simp [findFirstNat], ?_, ?_⟩
    · intro j h1 h2; simp [findFirstNat] at h2; omega
    · intro h; simp [findFirstNat] at h
  | succ fuel ih =>
    unfold findFirstNat
    cases hp : p start
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (start + 1) with ⟨hge, hle, hmin, hsat⟩
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro j h1 h2
        by_cases hEq : j = start
        · subst hEq; exact hp
        · exact hmin j (by omega) h2
      · intro hlt
        exact hsat (by omega)
    · simp only [↓reduceIte]
      refine ⟨Nat.le_refl _, by omega, ?_, ?_⟩
      · intro j h1 h2; omega
      · intro _; exact hp

/-- Least natural number `≥ start` not contained in `blocked`. -/
def leastFree (blocked : List Nat) (start : Nat) : Nat :=
  findFirstNat (fun x => !blocked.contains x) blocked.length start

theorem leastFree_ge (blocked : List Nat) (start : Nat) :
    start ≤ leastFree blocked start :=
  (findFirstNat_spec (fun x => !blocked.contains x) blocked.length start).1

theorem leastFree_le_add_len (blocked : List Nat) (start : Nat) :
    leastFree blocked start ≤ start + blocked.length :=
  (findFirstNat_spec (fun x => !blocked.contains x) blocked.length start).2.1

theorem leastFree_minimal (blocked : List Nat) (start j : Nat)
    (h1 : start ≤ j) (h2 : j < leastFree blocked start) :
    j ∈ blocked := by
  have hf := (findFirstNat_spec (fun x => !blocked.contains x) blocked.length start).2.2.1 j h1 h2
  simpa using hf

theorem leastFree_not_mem (blocked : List Nat) (start : Nat) :
    leastFree blocked start ∉ blocked := by
  have hspec := findFirstNat_spec (fun x => !blocked.contains x) blocked.length start
  by_cases hlt : leastFree blocked start < start + blocked.length
  · have ht := hspec.2.2.2 hlt
    exact (by simpa [leastFree] using ht)
  · intro hmem
    have hle := leastFree_le_add_len blocked start
    have heq : leastFree blocked start = start + blocked.length := by omega
    let span := (List.range (blocked.length + 1)).map (fun k => start + k)
    have hnd : span.Nodup := by
      have hp : span.Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp (fun {a b} h => by omega)
      exact pairwise_lt_nodup hp
    have hsub : ∀ x ∈ span, x ∈ blocked := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      by_cases hklt : k < blocked.length
      · exact leastFree_minimal blocked start (start + k) (by omega) (by omega)
      · have hkEq : k = blocked.length := by omega
        subst hkEq
        rw [← heq]
        exact hmem
    have hlen := nodup_length_le_of_subset hnd hsub
    simp only [span, List.length_map, List.length_range] at hlen
    omega

theorem leastFree_le_add_count (blocked : List Nat) (start : Nat) :
    leastFree blocked start ≤
      start + (blocked.filter (fun x => decide (start ≤ x ∧ x < leastFree blocked start))).length := by
  have hge := leastFree_ge blocked start
  let span := (List.range (leastFree blocked start - start)).map (fun k => start + k)
  have hnd : span.Nodup := by
    have hp : span.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun {a b} h => by omega)
    exact pairwise_lt_nodup hp
  have hsub : ∀ x ∈ span,
      x ∈ blocked.filter (fun y => decide (start ≤ y ∧ y < leastFree blocked start)) := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨leastFree_minimal blocked start (start + k) (by omega) (by omega), by omega, by omega⟩
  have hlen := nodup_length_le_of_subset hnd hsub
  simp only [span, List.length_map, List.length_range] at hlen
  omega

private theorem filter_interval_add_countLe (blocked : List Nat) (start hi : Nat)
    (hpos : 0 < start) (hle : start ≤ hi) :
    countLe blocked (start - 1) +
      (blocked.filter (fun x => decide (start ≤ x ∧ x < hi))).length ≤
      countLe blocked hi := by
  unfold countLe
  induction blocked with
  | nil => simp
  | cons a as ih =>
    rw [List.countP_cons, List.countP_cons, List.filter_cons]
    by_cases h1 : a ≤ start - 1
    · have h2 : ¬(start ≤ a ∧ a < hi) := by omega
      have h3 : a ≤ hi := by omega
      simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3,
        Bool.false_eq_true, ↓reduceIte]
      omega
    · by_cases h2 : start ≤ a ∧ a < hi
      · have h3 : a ≤ hi := by omega
        simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · by_cases h3 : a ≤ hi
        · simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3,
            Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
            Bool.false_eq_true, ↓reduceIte]
          omega

theorem leastFree_le_add_countLe (blocked : List Nat) {start : Nat} (hpos : 0 < start) :
    leastFree blocked start ≤
      start + countLe blocked (leastFree blocked start) - countLe blocked (start - 1) := by
  have h1 := leastFree_le_add_count blocked start
  have h2 := filter_interval_add_countLe blocked start (leastFree blocked start) hpos
    (leastFree_ge blocked start)
  omega

theorem leastFree_mono_blocked {blocked₁ blocked₂ : List Nat}
    (hsub : ∀ x ∈ blocked₁, x ∈ blocked₂) (start : Nat) :
    leastFree blocked₁ start ≤ leastFree blocked₂ start := by
  apply Classical.byContradiction
  intro hlt
  have hmem1 : leastFree blocked₂ start ∈ blocked₁ :=
    leastFree_minimal blocked₁ start (leastFree blocked₂ start)
      (leastFree_ge blocked₂ start) (by omega)
  exact leastFree_not_mem blocked₂ start (hsub _ hmem1)

/-! ## 3. Filtered positive range `freeRange D blocked` -/

/-- Strictly increasing list of unblocked indices in `{1, ..., D}`. -/
def freeRange (D : Nat) (blocked : List Nat) : List Nat :=
  ((List.range D).map (· + 1)).filter (fun x => !blocked.contains x)

theorem freeRange_pairwise_lt (D : Nat) (blocked : List Nat) :
    (freeRange D blocked).Pairwise (· < ·) :=
  (posRange_pairwise_lt D).filter _

theorem freeRange_mem_iff (D : Nat) (blocked : List Nat) (x : Nat) :
    x ∈ freeRange D blocked ↔ 1 ≤ x ∧ x ≤ D ∧ x ∉ blocked := by
  unfold freeRange
  rw [List.mem_filter, mem_posRange]
  simp [and_assoc]

theorem freeRange_length_ge (D : Nat) (blocked : List Nat) :
    D - blocked.length ≤ (freeRange D blocked).length := by
  have hcomp := length_filter_complement ((List.range D).map (· + 1)) (fun x => blocked.contains x)
  simp only [List.length_map, List.length_range] at hcomp
  have hnd : (((List.range D).map (· + 1)).filter (fun x => blocked.contains x)).Nodup :=
    (pairwise_lt_nodup (posRange_pairwise_lt D)).filter _
  have hsub : ∀ x ∈ ((List.range D).map (· + 1)).filter (fun x => blocked.contains x), x ∈ blocked := by
    intro x hx
    rw [List.mem_filter] at hx
    exact List.contains_iff_mem.mp hx.2
  have hle := nodup_length_le_of_subset hnd hsub
  unfold freeRange
  omega

theorem freeRange_length_eq (D : Nat) (blocked : List Nat)
    (hnd : blocked.Nodup) (hsub : ∀ x ∈ blocked, 1 ≤ x ∧ x ≤ D) :
    (freeRange D blocked).length = D - blocked.length := by
  have hcomp := length_filter_complement ((List.range D).map (· + 1)) (fun x => blocked.contains x)
  simp only [List.length_map, List.length_range] at hcomp
  let inter := ((List.range D).map (· + 1)).filter (fun x => blocked.contains x)
  have hnd_inter : inter.Nodup := (pairwise_lt_nodup (posRange_pairwise_lt D)).filter _
  have hsub1 : ∀ x ∈ inter, x ∈ blocked := by
    intro x hx
    rw [List.mem_filter] at hx
    exact List.contains_iff_mem.mp hx.2
  have hsub2 : ∀ x ∈ blocked, x ∈ inter := by
    intro x hx
    rw [List.mem_filter, mem_posRange]
    exact ⟨hsub x hx, List.contains_iff_mem.mpr hx⟩
  have hle1 := nodup_length_le_of_subset hnd_inter hsub1
  have hle2 := nodup_length_le_of_subset hnd hsub2
  dsimp only [inter] at hle1 hle2
  unfold freeRange
  omega

private theorem countLe_posRange (D M : Nat) :
    countLe ((List.range D).map (· + 1)) M = min D M := by
  induction D with
  | zero => simp [countLe]
  | succ D ih =>
    rw [List.range_succ, List.map_append, countLe_append, ih]
    simp only [List.map_cons, List.map_nil]
    unfold countLe
    rw [List.countP_cons, List.countP_nil]
    by_cases hle : D + 1 ≤ M
    · simp [hle]; omega
    · simp [hle]; omega

theorem freeRange_countLe (D : Nat) (blocked : List Nat)
    (hnd : blocked.Nodup) (hsub : ∀ x ∈ blocked, 1 ≤ x ∧ x ≤ D)
    (M : Nat) (hM : M ≤ D) :
    countLe (freeRange D blocked) M + countLe blocked M = M := by
  have hcomp := countLe_filter_complement_list
    ((List.range D).map (· + 1)) (fun x => blocked.contains x) M
  rw [countLe_posRange] at hcomp
  let inter := ((List.range D).map (· + 1)).filter (fun x => blocked.contains x)
  have hnd_inter : inter.Nodup := (pairwise_lt_nodup (posRange_pairwise_lt D)).filter _
  have hsub1 : ∀ x ∈ inter, x ∈ blocked := by
    intro x hx
    rw [List.mem_filter] at hx
    exact List.contains_iff_mem.mp hx.2
  have hsub2 : ∀ x ∈ blocked, x ∈ inter := by
    intro x hx
    rw [List.mem_filter, mem_posRange]
    exact ⟨hsub x hx, List.contains_iff_mem.mpr hx⟩
  have hc1 := countLe_sublist hnd_inter hsub1 M
  have hc2 := countLe_sublist hnd hsub2 M
  dsimp only [inter] at hc1 hc2
  unfold freeRange
  omega

theorem freeRange_getElem_eq_succ_of_lt (D : Nat) (blocked : List Nat)
    (i : Nat) (hi : i < (freeRange D blocked).length)
    (hall : ∀ x ∈ blocked, i + 1 < x) :
    (freeRange D blocked)[i] = i + 1 := by
  have hp := freeRange_pairwise_lt D blocked
  have hge1 : ∀ x ∈ freeRange D blocked, 1 ≤ x := fun x hx => (freeRange_mem_iff D blocked x).mp hx |>.1
  have hge : 1 + i ≤ (freeRange D blocked)[i] := strict_getElem_ge hp hge1 hi
  have hmem_i := (freeRange_mem_iff D blocked (freeRange D blocked)[i]).mp (List.getElem_mem hi)
  have hiD : i + 1 ≤ D := by omega
  have hsub : ∀ x ∈ (List.range (i + 1)).map (· + 1), x ∈ freeRange D blocked := by
    intro x hx
    rcases mem_posRange.mp hx with ⟨hx1, hx2⟩
    refine (freeRange_mem_iff D blocked x).mpr ⟨hx1, by omega, ?_⟩
    intro hmem
    have hlt := hall x hmem
    omega
  have hcnt_ge : i + 1 ≤ countLe (freeRange D blocked) (i + 1) := by
    have hsub_cnt := countLe_sublist (pairwise_lt_nodup (posRange_pairwise_lt (i + 1))) hsub (i + 1)
    rw [countLe_posRange] at hsub_cnt
    omega
  apply Classical.byContradiction
  intro hne
  have hlt : i + 1 < (freeRange D blocked)[i] := by omega
  have hcnt_le := countLe_le_of_lt_getElem hp hi hlt
  omega

theorem freeRange_getElem_le_add_countLe (D : Nat) (blocked : List Nat)
    (hnd : blocked.Nodup) (hsub : ∀ x ∈ blocked, 1 ≤ x ∧ x ≤ D)
    (i : Nat) (hi : i < (freeRange D blocked).length) :
    (freeRange D blocked)[i] = (i + 1) + countLe blocked (freeRange D blocked)[i] := by
  have hmem := (freeRange_mem_iff D blocked (freeRange D blocked)[i]).mp (List.getElem_mem hi)
  have hsum := freeRange_countLe D blocked hnd hsub (freeRange D blocked)[i] hmem.2.1
  have hcnt := countLe_getElem_eq_succ (freeRange_pairwise_lt D blocked) hi
  omega

/-! ## 4. Largest `k` free columns in `{1, ..., D}` -/

/-- The largest `k` unblocked indices in `{1, ..., D}`, in strictly increasing order. -/
def largestFree (D : Nat) (blocked : List Nat) (k : Nat) : List Nat :=
  (freeRange D blocked).drop ((freeRange D blocked).length - k)

theorem largestFree_pairwise_lt (D : Nat) (blocked : List Nat) (k : Nat) :
    (largestFree D blocked k).Pairwise (· < ·) :=
  pairwise_drop (freeRange_pairwise_lt D blocked) _

theorem largestFree_length (D : Nat) (blocked : List Nat) (k : Nat)
    (hk : k ≤ (freeRange D blocked).length) :
    (largestFree D blocked k).length = k := by
  unfold largestFree
  rw [List.length_drop]
  omega

theorem largestFree_mem (D : Nat) (blocked : List Nat) (k x : Nat)
    (hx : x ∈ largestFree D blocked k) :
    1 ≤ x ∧ x ≤ D ∧ x ∉ blocked :=
  (freeRange_mem_iff D blocked x).mp (List.mem_of_mem_drop hx)

theorem largestFree_gt (D : Nat) (blocked : List Nat) (k x : Nat)
    (hx : x ∈ largestFree D blocked k) :
    D - (blocked.length + k) < x := by
  unfold largestFree at hx
  rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
  rw [List.getElem_drop]
  have hj_lt : (freeRange D blocked).length - k + j < (freeRange D blocked).length := by
    rw [List.length_drop] at hj
    omega
  have hge1 : ∀ y ∈ freeRange D blocked, 1 ≤ y :=
    fun y hy => (freeRange_mem_iff D blocked y).mp hy |>.1
  have hstrict := strict_getElem_ge (freeRange_pairwise_lt D blocked) hge1 hj_lt
  have hlen := freeRange_length_ge D blocked
  omega

theorem largestFree_add_ge (D : Nat) (blocked : List Nat) (k x : Nat)
    (hx : x ∈ largestFree D blocked k) :
    D + 1 ≤ x + blocked.length + k := by
  have hgt := largestFree_gt D blocked k x hx
  have hpos := (largestFree_mem D blocked k x hx).1
  omega

theorem largestFree_ge_after_prefix (D : Nat) (blocked : List Nat) (k s : Nat)
    (hpref : countLe (freeRange D blocked) s + k ≤ (freeRange D blocked).length) :
    ∀ x ∈ largestFree D blocked k, s < x := by
  intro x hx
  unfold largestFree at hx
  rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
  rw [List.getElem_drop]
  have hj_lt : (freeRange D blocked).length - k + j < (freeRange D blocked).length := by
    rw [List.length_drop] at hj
    omega
  apply Classical.byContradiction
  intro hnot
  have hle : (freeRange D blocked)[(freeRange D blocked).length - k + j]'hj_lt ≤ s := by omega
  have hcnt := countLe_ge_of_getElem_le (freeRange_pairwise_lt D blocked) hj_lt hle
  omega

/-! ## 5. Insertion sort on `List Nat` -/

/-- Insert `a` into a `List Nat` in nondecreasing order. -/
def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertNat a bs

/-- Insertion sort on `List Nat`. -/
def sortNat : List Nat → List Nat
  | [] => []
  | a :: as => insertNat a (sortNat as)

private theorem insertNat_perm (a : Nat) (l : List Nat) :
    (insertNat a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    unfold insertNat
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte]
      exact List.Perm.refl _
    · simp only [hle, ↓reduceIte]
      exact (ih.cons b).trans (List.Perm.swap a b bs)

theorem sortNat_perm (l : List Nat) : (sortNat l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih =>
    exact (insertNat_perm a (sortNat as)).trans (ih.cons a)

private theorem insertNat_pairwise_lt {a : Nat} {l : List Nat}
    (hp : l.Pairwise (· < ·)) (hnot : a ∉ l) :
    (insertNat a l).Pairwise (· < ·) := by
  induction l with
  | nil =>
    exact List.pairwise_singleton _ _
  | cons b bs ih =>
    cases hp with
    | cons hb hpbs =>
      have hab_ne : a ≠ b := fun h => hnot (by simp [h])
      have ha_bs : a ∉ bs := fun h => hnot (by simp [h])
      unfold insertNat
      by_cases hle : a ≤ b
      · simp only [hle, ↓reduceIte]
        refine List.Pairwise.cons ?_ (List.Pairwise.cons hb hpbs)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxbs
        · omega
        · exact Nat.lt_trans (by omega : a < b) (hb x hxbs)
      · simp only [hle, ↓reduceIte]
        refine List.Pairwise.cons ?_ (ih hpbs ha_bs)
        intro x hx
        have hmem := (insertNat_perm a bs).mem_iff.mp hx
        rcases List.mem_cons.mp hmem with rfl | hxbs
        · omega
        · exact hb x hxbs

theorem sortNat_pairwise_lt {l : List Nat} (hnd : l.Nodup) :
    (sortNat l).Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have hnot : a ∉ sortNat as := fun h => hnd.1 ((sortNat_perm as).mem_iff.mp h)
    exact insertNat_pairwise_lt (ih hnd.2) hnot

theorem sortNat_mem_iff (l : List Nat) (x : Nat) :
    x ∈ sortNat l ↔ x ∈ l :=
  (sortNat_perm l).mem_iff

theorem sortNat_length (l : List Nat) :
    (sortNat l).length = l.length :=
  (sortNat_perm l).length_eq

theorem countLe_sortNat (l : List Nat) (M : Nat) :
    countLe (sortNat l) M = countLe l M :=
  countLe_perm (sortNat_perm l) M

end Pinwheel.ThreeVisits.ShiftedGuards
