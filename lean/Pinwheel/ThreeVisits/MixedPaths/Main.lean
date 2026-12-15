import Pinwheel.ThreeVisits.MixedPaths.LargeA
import Pinwheel.ThreeVisits.MixedPaths.Tail
import Pinwheel.ThreeVisits.OuterPressure.Main

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Full Unrestricted `D ≥ 7r` Common-Deadline 3-Visits Theorem

Combines:
- `OuterPressure.outer_pressure` (at most `r` exceptions strictly below `2D`),
- `MixedInput.feasible_large_a` (`2 * t ≤ a`),
- `MixedInput.feasible_ordinary` (`a < 2 * t`, via `Tail.lean`),
with peeling induction (`2 * excs.length ≥ 9 * r`), absorption of `d = D` exceptions,
and permutation-invariant sorting to yield the full unrestricted theorem:
`Pinwheel.ThreeVisits.common_deadline_seven_r` and
`Pinwheel.ThreeVisits.common_deadline_seven_r_general`.
-/

/-! ### Part 1: Insertion sort on `List Nat` -/

private def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private theorem insertNat_perm (x : Nat) (l : List Nat) :
    (insertNat x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertNat
    by_cases h : x ≤ y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem sortNat_perm (l : List Nat) : (sortNat l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold sortNat
    exact (insertNat_perm x (sortNat xs)).trans (List.Perm.cons x ih)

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
      have hmem := (insertNat_perm x ys).mem_iff.mp hz
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · omega
      · exact hy z hmem

private theorem sortNat_sorted (l : List Nat) : Sorted (sortNat l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => unfold sortNat; exact insertNat_sorted ih

/-! ### Part 2: Core mixed-regime feasibility (`MixedInput`) -/

/-- Every `MixedInput` admits a valid 3-visit schedule. -/
theorem MixedInput.feasible (I : MixedInput) : Feasible 3 I.deadlines := by
  by_cases ha : I.a < 2 * I.t
  · exact I.feasible_ordinary ha
  · exact I.feasible_large_a (by omega)

/-- Reduced strict case (`0 < r`, `r < excs.length`, `2 * excs.length < 9 * r`,
all `d > D`, and `excs[r] < 2D`): constructs `MixedInput` and invokes `MixedInput.feasible`. -/
private theorem mixed_reduced {D r : Nat} {excs : List Nat}
    (hr : 0 < r) (hDr : 7 * r ≤ D)
    (hsort : Sorted excs)
    (hgtD : ∀ d ∈ excs, D < d)
    (hden : density (List.replicate (D - r) D ++ excs) ≤ 1)
    (hk_lo : r < excs.length) (hk_hi : 2 * excs.length < 9 * r)
    (hE0 : excs[r]'hk_lo < 2 * D) :
    Feasible 3 (List.replicate (D - r) D ++ excs) := by
  let n := excs.length - r
  have hlen : r + n = excs.length := by dsimp only [n]; omega
  let dVal : Fin (r + n) → Nat := fun i => excs[i.val]'(by omega)
  have hexcs_eq : excs = (List.finRange (r + n)).map dVal := by
    apply List.ext_getElem
    · simp [hlen]
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
  have hden' : density (List.replicate (D - r) D ++ (List.finRange (r + n)).map dVal) ≤ 1 := by
    rwa [← hexcs_eq]
  have hbudget := MixedInput.budget_of_density (by omega : r ≤ D) (by omega : 0 < D) dVal hden'
  let I : MixedInput := {
    D := D
    r := r
    n := n
    hr := hr
    hDr := hDr
    hn_pos := by dsimp only [n]; omega
    hn_hi := by dsimp only [n]; omega
    dVal := dVal
    hd_sorted := fun i j hij => by
      dsimp only [dVal]
      by_cases heq : i.val = j.val
      · have : i = j := Fin.ext heq; subst this; exact Nat.le_refl _
      · exact List.pairwise_iff_getElem.mp hsort i.val j.val (by omega) (by omega) (by omega)
    hd_gt_D := fun i => hgtD _ (List.getElem_mem _)
    hE0_lt_2D := hE0
    hbudget := hbudget
  }
  have hdl : I.deadlines = List.replicate (D - r) D ++ excs := by
    unfold MixedInput.deadlines; dsimp only [I]; rw [← hexcs_eq]
  rw [← hdl]
  exact I.feasible

/-! ### Part 3: Peeling induction and `d = D` absorption -/

/-- Strict sorted case (`0 < r`, `∀ d ∈ excs, D < d`) by peeling induction on `excs.length`. -/
private theorem seven_r_strict {D r : Nat} (hr : 0 < r) (hDr : 7 * r ≤ D) :
    ∀ (k : Nat) (excs : List Nat), excs.length = k →
      Sorted excs →
      (∀ d ∈ excs, D < d) →
      density (List.replicate (D - r) D ++ excs) ≤ 1 →
      Feasible 3 (List.replicate (D - r) D ++ excs) := by
  intro k
  induction k with
  | zero =>
    intro excs hk hsort hgtD hden
    exact outer_pressure (by omega) hDr hsort (fun d hd => Nat.le_of_lt (hgtD d hd))
      (fun i hi => by omega) hden
  | succ k' ih =>
    intro excs hk hsort hgtD hden
    by_cases hle_r : excs.length ≤ r
    · exact outer_pressure (by omega) hDr hsort (fun d hd => Nat.le_of_lt (hgtD d hd))
        (fun i hi => by omega) hden
    · by_cases hlt_9r : 2 * excs.length < 9 * r
      · by_cases h2D : 2 * D ≤ excs[r]'(by omega)
        · apply outer_pressure (by omega) hDr hsort (fun d hd => Nat.le_of_lt (hgtD d hd)) _ hden
          intro i hi
          by_cases heq : r = i.val
          · subst heq; exact h2D
          · have hle := List.pairwise_iff_getElem.mp hsort r i.val (by omega) i.isLt (by omega)
            exact Nat.le_trans h2D hle
        · exact mixed_reduced hr hDr hsort hgtD hden (by omega) hlt_9r (by omega)
      · have hpos : AllPos excs := fun d hd => by have := hgtD d hd; omega
        have hpeel := peel_bound hr hDr hsort hpos hden (by omega)
        have hne : excs ≠ [] := by intro h; rw [h] at hk; simp at hk
        let pref := excs.take k'
        let last := excs.getLast hne
        have hexcs_eq : excs = pref ++ [last] := by
          apply List.ext_getElem
          · simp only [pref, List.length_append, List.length_take, List.length_singleton]; omega
          · intro idx h1 h2
            by_cases hlt : idx < k'
            · rw [List.getElem_append_left (by simp [pref]; omega)]; simp [pref]
            · rw [List.getElem_append_right (by simp [pref]; omega)]
              simp only [List.getElem_singleton, last, List.getLast_eq_getElem hne]
              congr 1; omega
        have hpref_len : pref.length = k' := by simp [pref, hk]
        have hpref_sort : Sorted pref := by
          rw [hexcs_eq] at hsort; exact (List.pairwise_append.mp hsort).1
        have hpref_gtD : ∀ d ∈ pref, D < d := fun d hd => hgtD d (List.mem_of_mem_take hd)
        have hpref_den : density (List.replicate (D - r) D ++ pref) ≤ 1 := by
          rw [hexcs_eq, ← List.append_assoc, density_append] at hden
          have hnn : 0 ≤ density [last] := by
            rw [density_cons, density_nil, Rat.add_zero]
            exact rat_div_nonneg (by decide) (rat_natCast_pos (hpos last (List.getLast_mem hne)))
          have h1 := (Rat.add_le_add_left (c := density (List.replicate (D - r) D ++ pref))).mpr hnn
          rw [Rat.add_zero] at h1
          exact Rat.le_trans h1 hden
        have hsub := ih pref hpref_len hpref_sort hpref_gtD hpref_den
        rw [hexcs_eq, ← List.append_assoc]
        apply feasible_append_three_consecutive _ hsub
        simp only [List.length_append, List.length_replicate, hpref_len]
        dsimp only [last] at hpeel ⊢; omega

/-- Sorted case (`∀ d ∈ excs, D ≤ d`): absorbs leading copies of `D` into `replicate (D - r) D`,
then delegates to `outer_pressure` (`r = 0`) or `seven_r_strict` (`0 < r`). -/
theorem common_deadline_seven_r_sorted {D : Nat} (hD : 0 < D) :
    ∀ (r : Nat) (excs : List Nat), 7 * r ≤ D →
      Sorted excs →
      (∀ d ∈ excs, D ≤ d) →
      density (List.replicate (D - r) D ++ excs) ≤ 1 →
      Feasible 3 (List.replicate (D - r) D ++ excs) := by
  intro r
  induction r with
  | zero =>
    intro excs hDr hsort hgeD hden
    -- When `r = 0`, `density (replicate D D) = 1` forces `excs = []`, handled by `outer_pressure`.
    have hnil : excs = [] := by
      cases excs with
      | nil => rfl
      | cons a as =>
        exfalso
        rw [Nat.sub_zero, density_append, density_replicate, density_cons] at hden
        have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
        have hrep1 : (D : Rat) * ((1 : Rat) / (D : Rat)) = 1 := by
          rw [rat_mul_div_assoc, Rat.mul_one, rat_div_eq_of_eq_mul (rat_ne_zero_of_pos hD_pos) (by rw [Rat.one_mul])]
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
    exact outer_pressure hD hDr hsort hgeD (fun i => Fin.elim0 i) hden
  | succ r' ih =>
    intro excs hDr hsort hgeD hden
    cases excs with
    | nil =>
      exact outer_pressure hD hDr hsort hgeD (fun i => Fin.elim0 i) hden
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
        exact seven_r_strict (by omega) hDr (d :: rest).length (d :: rest) rfl hsort hgtD hden

end Pinwheel.ThreeVisits.MixedPaths

namespace Pinwheel.ThreeVisits

open Pinwheel.ThreeVisits.MixedPaths

/-! ### Part 4: Unrestricted top-level `D ≥ 7r` theorems -/

/-- **Main Theorem (`D ≥ 7r` common-deadline 3-Visits)**:
Let `D ≥ 7 * r` with `0 < D`. For any list `excs` of exception deadlines all `≥ D`
(with no bound on how many lie below `2D` and no sorting requirement), if
`density (List.replicate (D - r) D ++ excs) ≤ 1`, then
`List.replicate (D - r) D ++ excs` is 3-visit feasible. -/
theorem common_deadline_seven_r {D r : Nat} {excs : List Nat}
    (hD : 0 < D) (hDr : 7 * r ≤ D)
    (hgeD : ∀ d ∈ excs, D ≤ d)
    (hden : density (List.replicate (D - r) D ++ excs) ≤ 1) :
    Feasible 3 (List.replicate (D - r) D ++ excs) := by
  let excs' := MixedPaths.sortNat excs
  have hperm_e : excs'.Perm excs := MixedPaths.sortNat_perm excs
  have hperm : (List.replicate (D - r) D ++ excs').Perm (List.replicate (D - r) D ++ excs) :=
    List.Perm.append_left (List.replicate (D - r) D) hperm_e
  have hsort : Sorted excs' := MixedPaths.sortNat_sorted excs
  have hgeD' : ∀ d ∈ excs', D ≤ d := fun d hd => hgeD d (hperm_e.mem_iff.mp hd)
  have hden' : density (List.replicate (D - r) D ++ excs') ≤ 1 := by
    rwa [density_perm hperm]
  exact (feasible_perm hperm).mp (common_deadline_seven_r_sorted hD r excs' hDr hsort hgeD' hden')

/-- Helper: any list `ds` is a permutation of `replicate (ds.count D) D ++ ds.filter (· != D)`. -/
private theorem perm_replicate_count_append_filter (D : Nat) (ds : List Nat) :
    ds.Perm (List.replicate (ds.count D) D ++ ds.filter (fun x => x != D)) := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = D
    · subst hx
      simp only [List.count_cons_self, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.replicate_succ, List.cons_append]
      exact List.Perm.cons x ih
    · have hne : (x == D) = false := beq_eq_false_iff_ne.mpr hx
      have hbne : (x != D) = true := bne_iff_ne.mpr hx
      simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        List.filter_cons, hbne]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm

/-- **General counting form of the `D ≥ 7r` common-deadline 3-Visits theorem**:
Any instance `ds` of density `≤ 1` with all deadlines `≥ D` and at least `D - r`
tasks of deadline `D`, where `0 < D` and `7 * r ≤ D`, is 3-visit feasible. -/
theorem common_deadline_seven_r_general {D r : Nat} {ds : List Nat}
    (hD : 0 < D) (hDr : 7 * r ≤ D)
    (hgeD : ∀ d ∈ ds, D ≤ d)
    (hcnt : D - r ≤ ds.count D)
    (hden : density ds ≤ 1) :
    Feasible 3 ds := by
  let excs := List.replicate (ds.count D - (D - r)) D ++ ds.filter (fun x => x != D)
  have hperm : ds.Perm (List.replicate (D - r) D ++ excs) := by
    have h1 := perm_replicate_count_append_filter D ds
    have hrep : List.replicate (ds.count D) D =
        List.replicate (D - r) D ++ List.replicate (ds.count D - (D - r)) D := by
      have hadd : ∀ m n : Nat, List.replicate (m + n) D = List.replicate m D ++ List.replicate n D := by
        intro m n; induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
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
  exact (feasible_perm hperm).mpr (common_deadline_seven_r hD hDr hge_excs hden')

end Pinwheel.ThreeVisits
