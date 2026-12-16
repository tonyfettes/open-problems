import Pinwheel.ThreeVisits.ShiftedGuards.Cuts
import Pinwheel.ThreeVisits.ShiftedGuards.LargeA
import Pinwheel.ThreeVisits.ShiftedGuards.Steps
import Pinwheel.ThreeVisits.ShiftedGuards.Common
import Pinwheel.ThreeVisits.ShiftedGuards.Tail

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Full Unrestricted `D ≥ 4r` Common-Deadline 3-Visits Theorem (`shifted_guards.md`)

Assembles:
- `Cuts.lean` (`feasible_of_reduced_solver`: two cuts, prefix cut, `mixed_horizon`,
  `restore_from_strict_threshold`),
- `LargeA.lean` (`ReducedInput.calendar_large_a`: `2 * t ≤ a`),
- `Steps.lean` + `Common.lean` + `Tail.lean` (`a < 2 * t`),
together with `r = 0` / empty-exception handling, absorption of `d = D` exceptions,
and permutation-invariant sorting into the top-level theorems:
- `Pinwheel.ThreeVisits.common_deadline_four_r`
- `Pinwheel.ThreeVisits.common_deadline_four_r_general`
-/

/-! ### Part 1: Gluing `CommonAssignment` and `EarlyLateAssignment` into `ReducedCalendar` -/

/-- Decidable day-support discriminator separating `EarlyLateAssignment` days (`true`)
from `CommonAssignment` days (`false`). -/
private def isEarlyLateDay {I : ReducedInput} (S : StepLayout I) (day : Nat) : Bool :=
  if 1 ≤ day ∧ day ≤ I.D then
    S.stepCols.contains day
  else if I.D < day ∧ day ≤ 2 * I.D then
    S.guardFirstList.contains (day - I.D) ||
    I.crossCols.contains (day - I.D) ||
    S.stepCols.contains (day - I.D)
  else if 2 * I.D < day ∧ day ≤ 3 * I.D then
    S.Z.contains (day - 2 * I.D) ||
    I.crossCols.contains (day - 2 * I.D) ||
    S.stepCols.contains (day - 2 * I.D)
  else
    decide (3 * I.D < day)

private theorem contains_eq_false_of_not_mem {l : List Nat} {x : Nat} (h : x ∉ l) :
    l.contains x = false :=
  Bool.eq_false_iff.mpr (fun ht => h (List.contains_iff_mem.mp ht))

private theorem isEarlyLateDay_false_of_common {I : ReducedInput} {S : StepLayout I}
    (C : CommonAssignment I S) {i : Fin (I.D - I.a)} {day : Nat} (h : day ∈ C.visits i) :
    isEarlyLateDay S day = false := by
  have hsup := C.day_support i day h
  unfold isEarlyLateDay
  rcases hsup with ⟨h1, h2, hns⟩ | ⟨h1, h2, hg, hc, hs⟩ | ⟨h1, h2, hz, hc, hs⟩
  · rw [ite_eq_left ⟨h1, h2⟩]
    exact contains_eq_false_of_not_mem hns
  · rw [ite_eq_right (by omega : ¬(1 ≤ day ∧ day ≤ I.D)), ite_eq_left ⟨h1, h2⟩]
    rw [contains_eq_false_of_not_mem hg, contains_eq_false_of_not_mem hc,
        contains_eq_false_of_not_mem hs]
    rfl
  · rw [ite_eq_right (by omega : ¬(1 ≤ day ∧ day ≤ I.D)),
        ite_eq_right (by omega : ¬(I.D < day ∧ day ≤ 2 * I.D)),
        ite_eq_left ⟨h1, h2⟩]
    rw [contains_eq_false_of_not_mem hz, contains_eq_false_of_not_mem hc,
        contains_eq_false_of_not_mem hs]
    rfl

private theorem isEarlyLateDay_true_of_earlyLate {I : ReducedInput} {S : StepLayout I}
    (E : EarlyLateAssignment I S) {day : Nat}
    (h : (∃ i, day ∈ E.earlyVisits i) ∨ (∃ j, day ∈ E.lateVisits j)) :
    isEarlyLateDay S day = true := by
  have hsup := E.day_support day h
  unfold isEarlyLateDay
  rcases hsup with ⟨h1, h2, hs⟩ | ⟨h1, h2, hmem⟩ | ⟨h1, h2, hmem⟩ | htail
  · rw [ite_eq_left ⟨h1, h2⟩]
    exact List.contains_iff_mem.mpr hs
  · rw [ite_eq_right (by omega : ¬(1 ≤ day ∧ day ≤ I.D)), ite_eq_left ⟨h1, h2⟩]
    rcases hmem with hg | hc | hs
    · rw [List.contains_iff_mem.mpr hg]; rfl
    · rw [List.contains_iff_mem.mpr hc]; simp
    · rw [List.contains_iff_mem.mpr hs]; simp
  · rw [ite_eq_right (by omega : ¬(1 ≤ day ∧ day ≤ I.D)),
        ite_eq_right (by omega : ¬(I.D < day ∧ day ≤ 2 * I.D)),
        ite_eq_left ⟨h1, h2⟩]
    rcases hmem with hz | hc | hs
    · rw [List.contains_iff_mem.mpr hz]; rfl
    · rw [List.contains_iff_mem.mpr hc]; simp
    · rw [List.contains_iff_mem.mpr hs]; simp
  · rw [ite_eq_right (by omega : ¬(1 ≤ day ∧ day ≤ I.D)),
        ite_eq_right (by omega : ¬(I.D < day ∧ day ≤ 2 * I.D)),
        ite_eq_right (by omega : ¬(2 * I.D < day ∧ day ≤ 3 * I.D))]
    exact decide_eq_true htail

/-- Combine `CommonAssignment` and `EarlyLateAssignment` for the same `StepLayout I`
into a complete `ReducedCalendar I`. -/
def glueCalendar {I : ReducedInput} (S : StepLayout I)
    (C : CommonAssignment I S) (E : EarlyLateAssignment I S) :
    ReducedCalendar I where
  visits
    | .common i => C.visits i
    | .early i => E.earlyVisits i
    | .late j => E.lateVisits j
  owner day :=
    let fallback : ReducedTask I.D I.a I.t I.q :=
      .common ⟨0, by have := I.h4a_le_D; have := I.ha_pos; omega⟩
    if isEarlyLateDay S day then
      match E.owner day with
      | some (Sum.inl i) => .early i
      | some (Sum.inr j) => .late j
      | none => fallback
    else
      match C.owner day with
      | some i => .common i
      | none => fallback
  owner_mem τ day hmem := by
    cases τ with
    | common i =>
      dsimp only at hmem ⊢
      simp only [isEarlyLateDay_false_of_common C hmem, Bool.false_eq_true, ↓reduceIte,
        C.owner_mem i day hmem]
    | early i =>
      dsimp only at hmem ⊢
      simp only [isEarlyLateDay_true_of_earlyLate E (Or.inl ⟨i, hmem⟩), ↓reduceIte,
        E.owner_early i day hmem]
    | late j =>
      dsimp only at hmem ⊢
      simp only [isEarlyLateDay_true_of_earlyLate E (Or.inr ⟨j, hmem⟩), ↓reduceIte,
        E.owner_late j day hmem]
  valid_common := C.valid
  valid_early := E.valid_early
  valid_late := E.valid_late

/-- Every `ReducedInput` admits a `ReducedCalendar` (`a ≥ 2t` via `LargeA`, `a < 2t` via
`Steps` + `Common` + `Tail`). -/
theorem ReducedInput.exists_calendar (I : ReducedInput) : Nonempty (ReducedCalendar I) := by
  by_cases ha : I.a < 2 * I.t
  · rcases I.exists_stepLayout ha with ⟨S⟩
    exact ⟨glueCalendar S (S.buildCommon ha) (S.buildEarlyLate ha)⟩
  · exact I.calendar_large_a (by omega)

/-! ### Part 2: Sorting and `d = D` absorption -/

private theorem insertNat_perm_local (x : Nat) (l : List Nat) :
    (insertNat x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertNat
    by_cases h : x ≤ y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem insertNat_sorted {x : Nat} {l : List Nat} (hl : Sorted l) :
    Sorted (insertNat x l) := by
  induction l with
  | nil => exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hl with ⟨hy, hys⟩
    unfold insertNat
    by_cases h : x ≤ y
    · rw [ite_eq_left h]
      apply List.pairwise_cons.mpr
      refine ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h
      · exact Nat.le_trans h (hy z hz)
    · rw [ite_eq_right h]
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih hys⟩
      intro z hz
      have hmem := (insertNat_perm_local x ys).mem_iff.mp hz
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · omega
      · exact hy z hmem

private theorem sortNat_sorted (l : List Nat) : Sorted (sortNat l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => unfold sortNat; exact insertNat_sorted ih

/-- Sorted `D ≥ 4r` theorem: handles `r = 0`, absorbs any `d = D` exceptions into the common
block by induction on `r`, and invokes `feasible_of_reduced_solver` when all exceptions `> D`. -/
private theorem common_deadline_four_r_sorted {D : Nat} (hD : 0 < D) :
    ∀ (r : Nat) (excs : List Nat),
      4 * r ≤ D →
      Sorted excs →
      (∀ d ∈ excs, D ≤ d) →
      density (List.replicate (D - r) D ++ excs) ≤ 1 →
      Feasible 3 (List.replicate (D - r) D ++ excs) := by
  intro r
  induction r with
  | zero =>
    intro excs _ _ hgeD hden
    have hnil : excs = [] := by
      cases excs with
      | nil => rfl
      | cons a as =>
        exfalso
        rw [Nat.sub_zero, density_append, density_replicate, density_cons] at hden
        have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
        have hrep1 : (D : Rat) * ((1 : Rat) / (D : Rat)) = 1 := by
          rw [rat_mul_div_assoc, Rat.mul_one,
              rat_div_eq_of_eq_mul (rat_ne_zero_of_pos hD_pos) (by rw [Rat.one_mul])]
        have ha_pos : 0 < a := by have := hgeD a (by simp); omega
        have h1a : (0 : Rat) < (1 : Rat) / (a : Rat) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos ha_pos)
        have hpos : (0 : Rat) < (1 : Rat) / (a : Rat) + density as :=
          rat_add_pos_of_pos_of_nonneg h1a (density_nonneg as)
        rw [hrep1] at hden
        have h1lt : (1 : Rat) < 1 + ((1 : Rat) / (a : Rat) + density as) := by
          have := (Rat.add_lt_add_left (c := (1 : Rat))).mpr hpos
          rwa [Rat.add_zero] at this
        exact (Rat.not_le.mpr h1lt) hden
    subst hnil
    rw [Nat.sub_zero, List.append_nil]
    exact feasible_three_rounds hD (by simp) (fun d hd => by rw [List.mem_replicate] at hd; omega)
  | succ r' ih =>
    intro excs hDr hsort hgeD hden
    cases excs with
    | nil =>
      rw [List.append_nil]
      exact feasible_three_rounds hD (by simp)
        (fun d hd => by rw [List.mem_replicate] at hd; omega)
    | cons d rest =>
      have hd_ge : D ≤ d := hgeD d (by simp)
      by_cases hd_eq : d = D
      · rw [hd_eq] at hsort hden ⊢
        have hrep : List.replicate (D - (r' + 1)) D ++ (D :: rest) =
            List.replicate (D - r') D ++ rest := by
          have hsub : D - r' = (D - (r' + 1)) + 1 := by omega
          rw [hsub, List.replicate_succ', List.append_assoc]; rfl
        rw [hrep] at hden ⊢
        exact ih rest (by omega) (List.pairwise_cons.mp hsort).2
          (fun x hx => hgeD x (by simp [hx])) hden
      · have hd_gt : D < d := by omega
        have hgtD : ∀ x ∈ d :: rest, D < x := by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hd_gt
          · have hle := (List.pairwise_cons.mp hsort).1 x hx
            omega
        exact feasible_of_reduced_solver (by omega) hDr hsort hgtD hden
          ReducedInput.exists_calendar

end Pinwheel.ThreeVisits.ShiftedGuards

namespace Pinwheel.ThreeVisits

open Pinwheel.ThreeVisits.ShiftedGuards

/-! ### Part 3: Unrestricted top-level `D ≥ 4r` theorems -/

/-- **Main Theorem (`D ≥ 4r` common-deadline 3-Visits, `shifted_guards.md`)**:
Let `D ≥ 4 * r` with `0 < D`. For any list `excs` of exception deadlines all `≥ D`
(with no restriction on the number of exceptions and no sorting requirement), if
`density (List.replicate (D - r) D ++ excs) ≤ 1`, then
`List.replicate (D - r) D ++ excs` is 3-visit feasible. -/
theorem common_deadline_four_r {D r : Nat} {excs : List Nat}
    (hD : 0 < D) (hDr : 4 * r ≤ D)
    (hgeD : ∀ d ∈ excs, D ≤ d)
    (hden : density (List.replicate (D - r) D ++ excs) ≤ 1) :
    Feasible 3 (List.replicate (D - r) D ++ excs) := by
  let excs' := ShiftedGuards.sortNat excs
  have hperm_e : excs'.Perm excs := ShiftedGuards.sortNat_perm excs
  have hperm : (List.replicate (D - r) D ++ excs').Perm (List.replicate (D - r) D ++ excs) :=
    List.Perm.append_left (List.replicate (D - r) D) hperm_e
  have hsort : Sorted excs' := ShiftedGuards.sortNat_sorted excs
  have hgeD' : ∀ d ∈ excs', D ≤ d := fun d hd => hgeD d (hperm_e.mem_iff.mp hd)
  have hden' : density (List.replicate (D - r) D ++ excs') ≤ 1 := by
    rwa [density_perm hperm]
  exact (feasible_perm hperm).mp (common_deadline_four_r_sorted hD r excs' hDr hsort hgeD' hden')

/-- Helper: any list `ds` is a permutation of `replicate (ds.count D) D ++ ds.filter (· != D)`. -/
private theorem perm_replicate_count_append_filter_four (D : Nat) (ds : List Nat) :
    ds.Perm (List.replicate (ds.count D) D ++ ds.filter (fun x => x != D)) := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = D
    · subst hx
      simp only [List.count_cons_self, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, List.replicate_succ, List.cons_append]
      exact List.Perm.cons x ih
    · have hne : (x == D) = false := beq_eq_false_iff_ne.mpr hx
      have hbne : (x != D) = true := bne_iff_ne.mpr hx
      simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        List.filter_cons, hbne]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm

/-- **General counting form of the `D ≥ 4r` common-deadline 3-Visits theorem**:
Any instance `ds` of density `≤ 1` with minimum deadline at least `D` occurring at least
`D - r` times (equivalently at least `3D/4` times when `4r ≤ D`), where `0 < D` and `4 * r ≤ D`,
is 3-visit feasible. -/
theorem common_deadline_four_r_general {D r : Nat} {ds : List Nat}
    (hD : 0 < D) (hDr : 4 * r ≤ D)
    (hgeD : ∀ d ∈ ds, D ≤ d)
    (hcnt : D - r ≤ ds.count D)
    (hden : density ds ≤ 1) :
    Feasible 3 ds := by
  let excs := List.replicate (ds.count D - (D - r)) D ++ ds.filter (fun x => x != D)
  have hperm : ds.Perm (List.replicate (D - r) D ++ excs) := by
    have h1 := perm_replicate_count_append_filter_four D ds
    have hrep : List.replicate (ds.count D) D =
        List.replicate (D - r) D ++ List.replicate (ds.count D - (D - r)) D := by
      have hadd : ∀ m n : Nat, List.replicate (m + n) D = List.replicate m D ++ List.replicate n D := by
        intro m n; induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
      rw [← hadd, Nat.add_sub_of_le hcnt]
    rw [hrep, List.append_assoc] at h1
    exact h1
  have hge_excs : ∀ d ∈ excs, D ≤ d := by
    intro d hd
    dsimp only [excs] at hd
    rcases List.mem_append.mp hd with h1 | h2
    · rw [List.mem_replicate] at h1; omega
    · exact hgeD d (List.mem_filter.mp h2).1
  have hden' : density (List.replicate (D - r) D ++ excs) ≤ 1 := by
    rwa [← density_perm hperm]
  exact (feasible_perm hperm).mpr (common_deadline_four_r hD hDr hge_excs hden')

end Pinwheel.ThreeVisits
