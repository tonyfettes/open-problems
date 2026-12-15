import Pinwheel.ThreeVisits.OuterPressure.Defs
import Pinwheel.ThreeVisits.OuterPressure.Calendar

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Core input and calendar infrastructure for `mixed_paths.md`

Defines `MixedInput` (the reduced regime `D ≥ 7r`, `0 < r`, `0 < n < 7r/2`,
`dVal` sorted and strictly above `D`, `E_1 = dVal r < 2D`, total `2D / d_i` cost `≤ 2r`)
and the day-owner `MixedCalendar` pattern for clean 3-visit schedule verification.
-/

/-- Reduced input for `mixed_paths.md` (Section 1):
`D - r` common tasks of deadline `D`, `r` middle tasks (`0..r-1`), and `n` outer tasks (`r..r+n-1`),
all strictly above `D`, sorted nondecreasingly, with `dVal r < 2 * D` and total `2D`-cost `≤ 2r`. -/
structure MixedInput where
  D : Nat
  r : Nat
  n : Nat
  hr : 0 < r
  hDr : 7 * r ≤ D
  hn_pos : 0 < n
  hn_hi : 2 * n < 7 * r
  dVal : Fin (r + n) → Nat
  hd_sorted : ∀ i j : Fin (r + n), i.val ≤ j.val → dVal i ≤ dVal j
  hd_gt_D : ∀ i : Fin (r + n), D < dVal i
  hE0_lt_2D : dVal ⟨r, by omega⟩ < 2 * D
  hbudget : finSum (fun i : Fin (r + n) => (2 * (D : Rat)) / (dVal i : Rat)) ≤ 2 * (r : Rat)

namespace MixedInput

/-- Outer deadline `E_j = d_{r + j}` (0-indexed `j : Fin n`). -/
def E (I : MixedInput) (j : Fin I.n) : Nat := I.dVal ⟨I.r + j.val, by omega⟩

theorem hD_pos (I : MixedInput) : 0 < I.D := by have := I.hr; have := I.hDr; omega

theorem hd_pos (I : MixedInput) (i : Fin (I.r + I.n)) : 0 < I.dVal i := by
  have := I.hD_pos; have := I.hd_gt_D i; omega

theorem hE_sorted (I : MixedInput) (i j : Fin I.n) (hij : i.val ≤ j.val) : I.E i ≤ I.E j :=
  I.hd_sorted ⟨I.r + i.val, by omega⟩ ⟨I.r + j.val, by omega⟩ (by dsimp only; omega)

theorem hE_gt_D (I : MixedInput) (j : Fin I.n) : I.D < I.E j :=
  I.hd_gt_D ⟨I.r + j.val, by omega⟩

/-- The full deadline list of `I`: `D - r` copies of `D`, followed by `dVal 0, ..., dVal (r+n-1)`. -/
def deadlines (I : MixedInput) : List Nat :=
  List.replicate (I.D - I.r) I.D ++ (List.finRange (I.r + I.n)).map I.dVal

theorem deadlines_length (I : MixedInput) : I.deadlines.length = (I.D - I.r) + (I.r + I.n) := by
  simp only [deadlines, List.length_append, List.length_replicate, List.length_map, List.length_finRange]

/-- Convert `density (replicate (D - r) D ++ excs) ≤ 1` into the `2D`-unit budget `≤ 2r`. -/
theorem budget_of_density {D r n : Nat} (hrD : r ≤ D) (hD : 0 < D) (dVal : Fin (r + n) → Nat)
    (hden : density (List.replicate (D - r) D ++ (List.finRange (r + n)).map dVal) ≤ 1) :
    finSum (fun i : Fin (r + n) => (2 * (D : Rat)) / (dVal i : Rat)) ≤ 2 * (r : Rat) := by
  rw [density_append, density_replicate] at hden
  have hmap_den : density ((List.finRange (r + n)).map dVal) =
      finSum (fun i : Fin (r + n) => (1 : Rat) / (dVal i : Rat)) := by
    rw [density_eq_finSum]
    unfold finSum
    congr 1
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.length_map, List.length_finRange] at h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      have hget : ((List.finRange (r + n)).map dVal)[idx]'(by simp; exact h2) = dVal ⟨idx, h2⟩ := by simp
      simp [hget]
  rw [hmap_den] at hden
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
  have h2D_pos : (0 : Rat) < 2 * (D : Rat) := Rat.mul_pos (by decide) hD_pos
  have hmul := Rat.mul_le_mul_of_nonneg_left hden (Rat.le_of_lt h2D_pos)
  rw [Rat.mul_add, Rat.mul_one] at hmul
  have hrep : 2 * (D : Rat) * (((D - r : Nat) : Rat) * ((1 : Rat) / (D : Rat))) =
      2 * ((D - r : Nat) : Rat) := by
    have hDne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_pos
    rw [Rat.div_def, Rat.one_mul, Rat.mul_comm (((D - r : Nat) : Rat)), ← Rat.mul_assoc,
        Rat.mul_assoc 2 (D : Rat), Rat.mul_inv_cancel _ hDne, Rat.mul_one]
  have hsum : 2 * (D : Rat) * finSum (fun i : Fin (r + n) => (1 : Rat) / (dVal i : Rat)) =
      finSum (fun i : Fin (r + n) => (2 * (D : Rat)) / (dVal i : Rat)) := by
    rw [← finSum_mul_left]
    congr 1; funext i; rw [rat_mul_div_assoc, Rat.mul_one]
  rw [hrep, hsum] at hmul
  have hDr_eq : ((D - r : Nat) : Rat) + (r : Rat) = (D : Rat) := by
    rw [← Rat.natCast_add, Nat.sub_add_cancel hrD]
  have h2Dr : 2 * ((D - r : Nat) : Rat) + 2 * (r : Rat) = 2 * (D : Rat) := by
    rw [← Rat.mul_add, hDr_eq]
  have hmul' : 2 * ((D - r : Nat) : Rat) +
      finSum (fun i : Fin (r + n) => (2 * (D : Rat)) / (dVal i : Rat)) ≤
      2 * ((D - r : Nat) : Rat) + 2 * (r : Rat) :=
    Rat.le_trans hmul (by rw [h2Dr]; exact Rat.le_refl)
  exact (Rat.add_le_add_left (c := 2 * ((D - r : Nat) : Rat))).mp hmul'

end MixedInput

/-- Helper: `finSum` of nonnegative terms is nonnegative. -/
theorem finSum_nonneg {m : Nat} {f : Fin m → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  have h0 : (0 : Rat) = finSum (fun _ : Fin m => (0 : Rat)) := by
    rw [finSum_const, Rat.mul_zero]
  rw [h0]; exact finSum_le h

/-- Helper: congruence of `finSum` across equal lengths. -/
theorem finSum_congr_len {m1 m2 : Nat} (hm : m1 = m2) {f1 : Fin m1 → Rat} {f2 : Fin m2 → Rat}
    (h : ∀ i : Fin m1, f1 i = f2 ⟨i.val, hm ▸ i.isLt⟩) : finSum f1 = finSum f2 := by
  subst hm; congr 1; funext i; exact h i

/-- Helper: split `finSum` at `k ≤ m`. -/
theorem finSum_split {m k : Nat} (hk : k ≤ m) (f : Fin m → Rat) :
    finSum f = finSum (fun i : Fin k => f ⟨i.val, by omega⟩) +
      finSum (fun i : Fin (m - k) => f ⟨k + i.val, by omega⟩) := by
  induction k generalizing m with
  | zero =>
    simp only [finSum_zero, Rat.zero_add]
    exact finSum_congr_len (by omega) (fun i => by congr 1; exact Fin.ext (by dsimp only; omega))
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m' =>
      rw [finSum_succ, finSum_succ, ih (by omega : k ≤ m') (fun i => f i.succ), Rat.add_assoc]
      congr 1; congr 1
      exact finSum_congr_len (by omega) (fun i => by congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega))

/-- Helper: `(a - b) * c = a * c - b * c`. -/
theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

/-- Helper: `2 * x = x + x` in `Rat`. -/
theorem rat_two_mul (x : Rat) : (2 : Rat) * x = x + x := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
    rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]

/-- Task index for `MixedInput`: either a common task `0..(D - r - 1)` or an exception `0..(r + n - 1)`. -/
inductive MixedTask (D r n : Nat) where
  | common (i : Fin (D - r))
  | exc (i : Fin (r + n))
  deriving DecidableEq

/-- Deadline of a `MixedTask` in `I`. -/
def MixedInput.taskDeadline (I : MixedInput) : MixedTask I.D I.r I.n → Nat
  | .common _ => I.D
  | .exc i => I.dVal i

/-- Convert `Fin I.deadlines.length` into `MixedTask I.D I.r I.n`. -/
def MixedInput.finToTask (I : MixedInput) (idx : Fin I.deadlines.length) :
    MixedTask I.D I.r I.n :=
  have hlen := I.deadlines_length
  if h : idx.val < I.D - I.r then
    .common ⟨idx.val, h⟩
  else
    .exc ⟨idx.val - (I.D - I.r), by omega⟩

theorem MixedInput.finToTask_injective (I : MixedInput) :
    ∀ a b : Fin I.deadlines.length, I.finToTask a = I.finToTask b → a = b := by
  intro a b hab
  unfold finToTask at hab
  by_cases ha : a.val < I.D - I.r <;> by_cases hb : b.val < I.D - I.r
  · rw [dite_eq_left ha, dite_eq_left hb] at hab
    injection hab with h'
    have hv : a.val = b.val := congrArg (Fin.val (n := I.D - I.r)) h'
    exact Fin.ext hv
  · rw [dite_eq_left ha, dite_eq_right hb] at hab; cases hab
  · rw [dite_eq_right ha, dite_eq_left hb] at hab; cases hab
  · rw [dite_eq_right ha, dite_eq_right hb] at hab
    injection hab with h'
    have hv : a.val - (I.D - I.r) = b.val - (I.D - I.r) := congrArg Fin.val h'
    apply Fin.ext; omega

theorem MixedInput.deadlines_getElem_eq (I : MixedInput) (idx : Fin I.deadlines.length) :
    I.deadlines[idx.val] = I.taskDeadline (I.finToTask idx) := by
  have hlen := I.deadlines_length
  unfold finToTask
  split
  · rename_i h
    unfold deadlines taskDeadline
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · rename_i h
    unfold deadlines taskDeadline
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, List.getElem_map, List.getElem_finRange]
    rfl

/-- A 3-visit calendar for `MixedInput` verified via a day-owner function. -/
structure MixedCalendar (I : MixedInput) where
  v1 : MixedTask I.D I.r I.n → Nat
  v2 : MixedTask I.D I.r I.n → Nat
  v3 : MixedTask I.D I.r I.n → Nat
  owner : Nat → MixedTask I.D I.r I.n
  owner_v1 : ∀ τ, owner (v1 τ) = τ
  owner_v2 : ∀ τ, owner (v2 τ) = τ
  owner_v3 : ∀ τ, owner (v3 τ) = τ
  valid_v1 : ∀ τ, 0 < v1 τ ∧ v1 τ ≤ I.taskDeadline τ
  valid_v2 : ∀ τ, v1 τ < v2 τ ∧ v2 τ ≤ v1 τ + I.taskDeadline τ
  valid_v3 : ∀ τ, v2 τ < v3 τ ∧ v3 τ ≤ v2 τ + I.taskDeadline τ

/-- Every `MixedCalendar I` yields a valid `Schedule 3 I.deadlines`. -/
def MixedCalendar.toSchedule {I : MixedInput} (C : MixedCalendar I) : Schedule 3 I.deadlines where
  visits idx :=
    let τ := I.finToTask idx
    [C.v1 τ, C.v2 τ, C.v3 τ]
  length_eq _ := rfl
  valid idx := by
    change ValidVisits I.deadlines[idx.val] _
    rw [I.deadlines_getElem_eq idx, validVisits_three_iff]
    exact ⟨(C.valid_v1 _).1, (C.valid_v1 _).2,
           (C.valid_v2 _).1, (C.valid_v2 _).2,
           (C.valid_v3 _).1, (C.valid_v3 _).2⟩
  disjoint i j t hti htj := by
    have hi : C.owner t = I.finToTask i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hti
      rcases hti with rfl | rfl | rfl
      · exact C.owner_v1 _
      · exact C.owner_v2 _
      · exact C.owner_v3 _
    have hj : C.owner t = I.finToTask j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htj
      rcases htj with rfl | rfl | rfl
      · exact C.owner_v1 _
      · exact C.owner_v2 _
      · exact C.owner_v3 _
    exact I.finToTask_injective i j (hi.symm.trans hj)

end Pinwheel.ThreeVisits.MixedPaths
