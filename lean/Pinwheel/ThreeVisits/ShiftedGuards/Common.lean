import Pinwheel.ThreeVisits.ShiftedGuards.StepLayout

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Common-deadline 3-visit assignment (`shifted_guards.md`, Section 8)

Given any `StepLayout I` (with `I.a < 2 * I.t`), constructs the complete 3-visit assignment for
the `I.D - I.a` common-style tasks (deadline `I.D`) in three groups:
1. `I.w` triples `[i + 1, I.w + i + 1, 2 * I.w + i + 1]` in Row 1 (`{1, ..., 3w}`);
2. `I.g` triples `[3w + k + 1, nonStep[3w + g + k], D + unassignedZ[k]]` covering the `g`
   unassigned row-2 positions of `Z`;
3. `I.D - I.R` triples `[nonStep[3w + 2g + k], D + compCols[k], 2D + compCols[k]]` matching the
   complementary columns of Rows 1, 2, 3 by rank.
-/

/-- Complete 3-visit assignment for the `D - a` common-style tasks given a `StepLayout I`. -/
structure CommonAssignment (I : ReducedInput) (S : StepLayout I) where
  visits : Fin (I.D - I.a) → List Nat
  owner : Nat → Option (Fin (I.D - I.a))
  owner_mem : ∀ i day, day ∈ visits i → owner day = some i
  valid : ∀ i, (visits i).length = 3 ∧ ValidVisits I.D (visits i)
  /-- Exact day support:
  - Row 1 (`1 ≤ day ≤ D`): `day ∉ S.stepCols`
  - Row 2 (`D < day ≤ 2D`): `day - D ∉ S.guardFirstList ∧ day - D ∉ I.crossCols ∧ day - D ∉ S.stepCols`
  - Row 3 (`2D < day ≤ 3D`): `day - 2D ∉ S.Z ∧ day - 2D ∉ I.crossCols ∧ day - 2D ∉ S.stepCols`
  - Tail (`3D < day`): never used! -/
  day_support : ∀ i day, day ∈ visits i →
    (1 ≤ day ∧ day ≤ I.D ∧ day ∉ S.stepCols) ∨
    (I.D < day ∧ day ≤ 2 * I.D ∧
      day - I.D ∉ S.guardFirstList ∧ day - I.D ∉ I.crossCols ∧ day - I.D ∉ S.stepCols) ∨
    (2 * I.D < day ∧ day ≤ 3 * I.D ∧
      day - 2 * I.D ∉ S.Z ∧ day - 2 * I.D ∉ I.crossCols ∧ day - 2 * I.D ∉ S.stepCols)

/-! ## Private list & `countLe` helpers -/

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
      | cons _ hpas => simpa using ih hpas

private theorem countLe_filter_add (l : List Nat) (p : Nat → Bool) (M : Nat) :
    OuterPressure.countLe (l.filter (fun x => !p x)) M +
    OuterPressure.countLe (l.filter p) M =
    OuterPressure.countLe l M := by
  unfold OuterPressure.countLe
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> simp [hpa, List.countP_cons] <;> omega

private theorem countLe_eq_length_of_le {l : List Nat} {M : Nat}
    (hle : ∀ x ∈ l, x ≤ M) :
    OuterPressure.countLe l M = l.length := by
  unfold OuterPressure.countLe
  rw [List.countP_eq_length]
  intro x hx
  simp only [decide_eq_true_eq]
  exact hle x hx

private theorem countLe_min_of_le {l : List Nat} {D : Nat}
    (hle : ∀ x ∈ l, x ≤ D) (M : Nat) :
    OuterPressure.countLe l M = OuterPressure.countLe l (min M D) := by
  unfold OuterPressure.countLe
  apply List.countP_congr
  intro x hx
  have hxD := hle x hx
  by_cases hM : x ≤ M
  · have hmin : x ≤ min M D := by omega
    simp [hM, hmin]
  · have hmin : ¬ (x ≤ min M D) := by omega
    simp [hM, hmin]

private theorem countLe_drop_eq_sub {l : List Nat} (hp : l.Pairwise (· < ·))
    {n : Nat} (hn : n ≤ l.length) (M : Nat) :
    OuterPressure.countLe (l.drop n) M = OuterPressure.countLe l M - n := by
  have hsplit : OuterPressure.countLe l M =
      OuterPressure.countLe (l.take n) M + OuterPressure.countLe (l.drop n) M := by
    have h := countLe_append (l.take n) (l.drop n) M
    rwa [List.take_append_drop] at h
  have htake_len : (l.take n).length = n := by
    rw [List.length_take]
    omega
  by_cases hzero : OuterPressure.countLe (l.drop n) M = 0
  · have htle : OuterPressure.countLe (l.take n) M ≤ n := by
      have := countLe_le_length (l.take n) M
      omega
    omega
  · have hpos : 0 < (l.drop n).countP (fun x => decide (x ≤ M)) := by
      unfold OuterPressure.countLe at hzero
      omega
    rcases List.countP_pos_iff.mp hpos with ⟨y, hy_mem, hy_le⟩
    rw [decide_eq_true_eq] at hy_le
    have hp_app : (l.take n ++ l.drop n).Pairwise (· < ·) := by
      rwa [List.take_append_drop]
    have hrel := (List.pairwise_append.mp hp_app).2.2
    have htake_le : ∀ x ∈ l.take n, x ≤ M := fun x hx =>
      Nat.le_trans (Nat.le_of_lt (hrel x hx y hy_mem)) hy_le
    have htake_cnt : OuterPressure.countLe (l.take n) M = n := by
      rw [countLe_eq_length_of_le htake_le, htake_len]
    omega

private theorem nodup_length_le_of_subset {l₁ l₂ : List Nat}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) {B : Nat}
    (hb1 : ∀ x ∈ l₁, x ≤ B) (hb2 : ∀ x ∈ l₂, x ≤ B) :
    l₁.length ≤ l₂.length := by
  have h := countLe_sublist hnd hsub B
  rw [countLe_eq_length_of_le hb1, countLe_eq_length_of_le hb2] at h
  exact h

/-! ## Arithmetic & structural lemmas on `StepLayout I` -/

private theorem three_w_add_two_g_add_P_eq {I : ReducedInput} (ha : I.a < 2 * I.t) :
    3 * I.w + 2 * I.g + I.P = I.R := by
  have hR := I.R_eq ha
  have hGH := I.G_add_H_eq ha
  omega

private theorem R_eq_a_add_w_add_g {I : ReducedInput} (ha : I.a < 2 * I.t) :
    I.R = I.a + I.w + I.g := by
  have hCw := I.C_ge_w
  have hCH := I.C_add_H_le_t ha
  have hPm := I.P_le_m ha
  have ht := I.ht_le
  dsimp only [ReducedInput.R, ReducedInput.w, ReducedInput.H, ReducedInput.P,
    ReducedInput.g, ReducedInput.m] at *
  omega

private theorem common_count_eq {I : ReducedInput} (ha : I.a < 2 * I.t) :
    I.w + I.g + (I.D - I.R) = I.D - I.a := by
  have hR := R_eq_a_add_w_add_g ha
  have h2R := I.two_R_le_D ha
  omega

private theorem stepCols_length {I : ReducedInput} (S : StepLayout I) :
    S.stepCols.length = I.P := by
  rw [S.stepCols_eq]
  simp

private theorem crossCols_bounds {I : ReducedInput} (ha : I.a < 2 * I.t)
    {x : Nat} (hx : x ∈ I.crossCols) : 1 ≤ x ∧ x ≤ I.D := by
  rcases (I.mem_crossCols_iff x).mp hx with ⟨j, rfl⟩
  exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩

private theorem nonStep_pairwise_lt {I : ReducedInput} (S : StepLayout I) :
    S.nonStep.Pairwise (· < ·) :=
  freeRange_pairwise_lt I.D S.stepCols

private theorem nonStep_nodup {I : ReducedInput} (S : StepLayout I) :
    S.nonStep.Nodup :=
  pairwise_lt_nodup (nonStep_pairwise_lt S)

private theorem nonStep_length {I : ReducedInput} (S : StepLayout I) :
    S.nonStep.length = I.D - I.P := by
  unfold StepLayout.nonStep
  rw [freeRange_length_eq I.D S.stepCols S.stepCols_nodup S.stepCols_bounds, stepCols_length S]

private theorem nonStep_mem_iff {I : ReducedInput} (S : StepLayout I) (x : Nat) :
    x ∈ S.nonStep ↔ 1 ≤ x ∧ x ≤ I.D ∧ x ∉ S.stepCols :=
  freeRange_mem_iff I.D S.stepCols x

private theorem nonStep_getElem_eq_succ {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {r : Nat} (hr : r < 3 * I.w + I.g) :
    S.nonStep[r]'(by
      have := nonStep_length S
      have := three_w_add_two_g_add_P_eq ha
      have := I.two_R_le_D ha
      omega) = r + 1 := by
  unfold StepLayout.nonStep
  apply freeRange_getElem_eq_succ_of_lt
  intro x hx
  have hgt := S.stepCols_gt_3wg x hx
  omega

private theorem guardFirstList_length {I : ReducedInput} (S : StepLayout I) :
    S.guardFirstList.length = I.G := by
  simp [StepLayout.guardFirstList]

private theorem guardFirstList_nodup {I : ReducedInput} (S : StepLayout I) :
    S.guardFirstList.Nodup := by
  unfold StepLayout.guardFirstList
  exact List.Pairwise.map S.guardFirst (fun a b hne heq => hne (S.guardFirst_inj a b heq))
    (List.nodup_finRange I.G)

private theorem guardFirstList_sub_Z {I : ReducedInput} (S : StepLayout I)
    {x : Nat} (hx : x ∈ S.guardFirstList) : x ∈ S.Z := by
  unfold StepLayout.guardFirstList at hx
  rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
  exact S.guardFirst_mem_Z k

private theorem Z_filter_guardFirstList_length {I : ReducedInput} (S : StepLayout I) :
    (S.Z.filter (fun x => S.guardFirstList.contains x)).length = I.G := by
  let inter := S.Z.filter (fun x => S.guardFirstList.contains x)
  have hnd_inter : inter.Nodup := S.Z_nodup.filter _
  have hsub1 : ∀ x ∈ inter, x ∈ S.guardFirstList := by
    intro x hx
    rw [List.mem_filter] at hx
    exact List.contains_iff_mem.mp hx.2
  have hsub2 : ∀ x ∈ S.guardFirstList, x ∈ inter := by
    intro x hx
    rw [List.mem_filter]
    exact ⟨guardFirstList_sub_Z S hx, List.contains_iff_mem.mpr hx⟩
  have hb_inter : ∀ x ∈ inter, x ≤ I.D := fun x hx =>
    (S.Z_bounds (List.mem_filter.mp hx).1).2
  have hb_gf : ∀ x ∈ S.guardFirstList, x ≤ I.D := fun x hx =>
    (S.Z_bounds (guardFirstList_sub_Z S hx)).2
  have hle1 := nodup_length_le_of_subset hnd_inter hsub1 hb_inter hb_gf
  have hle2 := nodup_length_le_of_subset (guardFirstList_nodup S) hsub2 hb_gf hb_inter
  have hglen := guardFirstList_length S
  dsimp only [inter] at hle1 hle2
  omega

private theorem unassignedZ_pairwise_lt {I : ReducedInput} (S : StepLayout I) :
    S.unassignedZ.Pairwise (· < ·) :=
  S.Z_pairwise_lt.filter _

private theorem unassignedZ_nodup {I : ReducedInput} (S : StepLayout I) :
    S.unassignedZ.Nodup :=
  pairwise_lt_nodup (unassignedZ_pairwise_lt S)

private theorem unassignedZ_length {I : ReducedInput} (S : StepLayout I) :
    S.unassignedZ.length = I.g := by
  have hcomp := length_filter_complement S.Z (fun x => S.guardFirstList.contains x)
  have hgf := Z_filter_guardFirstList_length S
  have hZ := S.Z_length
  unfold StepLayout.unassignedZ
  omega

private theorem unassignedZ_mem_Z {I : ReducedInput} (S : StepLayout I)
    {x : Nat} (hx : x ∈ S.unassignedZ) : x ∈ S.Z :=
  (List.mem_filter.mp hx).1

private theorem unassignedZ_not_mem_guardFirstList {I : ReducedInput} (S : StepLayout I)
    {x : Nat} (hx : x ∈ S.unassignedZ) : x ∉ S.guardFirstList := by
  have h := (List.mem_filter.mp hx).2
  simpa using h

private theorem cross_step_nodup {I : ReducedInput} (S : StepLayout I) :
    (I.crossCols ++ S.stepCols).Nodup := by
  refine List.nodup_append.mpr ⟨I.crossCols_nodup, S.stepCols_nodup, ?_⟩
  intro a ha b hb heq
  exact S.stepCols_disj_cross b hb (heq ▸ ha)

private theorem cross_step_bounds {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {x : Nat} (hx : x ∈ I.crossCols ++ S.stepCols) :
    1 ≤ x ∧ x ≤ I.D := by
  rcases List.mem_append.mp hx with hc | hs
  · exact crossCols_bounds ha hc
  · exact S.stepCols_bounds x hs

private theorem blocked_all_nodup {I : ReducedInput} (S : StepLayout I) :
    (S.Z ++ I.crossCols ++ S.stepCols).Nodup := by
  have h1 : (S.Z ++ I.crossCols).Nodup := by
    refine List.nodup_append.mpr ⟨S.Z_nodup, I.crossCols_nodup, ?_⟩
    intro a ha b hb heq
    exact S.Z_disj_cross ha (heq ▸ hb)
  refine List.nodup_append.mpr ⟨h1, S.stepCols_nodup, ?_⟩
  intro a ha b hb heq
  rcases List.mem_append.mp ha with hZ | hC
  · exact S.Z_disj_step hZ (heq ▸ hb)
  · exact S.stepCols_disj_cross b hb (heq ▸ hC)

private theorem blocked_all_bounds {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {x : Nat} (hx : x ∈ S.Z ++ I.crossCols ++ S.stepCols) :
    1 ≤ x ∧ x ≤ I.D := by
  rcases List.mem_append.mp hx with hZC | hs
  · rcases List.mem_append.mp hZC with hZ | hC
    · exact S.Z_bounds hZ
    · exact crossCols_bounds ha hC
  · exact S.stepCols_bounds x hs

private theorem compCols_pairwise_lt {I : ReducedInput} (S : StepLayout I) :
    S.compCols.Pairwise (· < ·) :=
  freeRange_pairwise_lt I.D (S.Z ++ I.crossCols ++ S.stepCols)

private theorem compCols_nodup {I : ReducedInput} (S : StepLayout I) :
    S.compCols.Nodup :=
  pairwise_lt_nodup (compCols_pairwise_lt S)

private theorem compCols_length {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) : S.compCols.length = I.D - I.R := by
  unfold StepLayout.compCols
  rw [freeRange_length_eq I.D (S.Z ++ I.crossCols ++ S.stepCols)
    (blocked_all_nodup S) (fun x hx => blocked_all_bounds ha S hx)]
  simp only [List.length_append, S.Z_length, I.crossCols_length, stepCols_length S]
  have hR := I.R_eq ha
  omega

private theorem compCols_mem_spec {I : ReducedInput} (S : StepLayout I)
    {x : Nat} (hx : x ∈ S.compCols) :
    1 ≤ x ∧ x ≤ I.D ∧ x ∉ S.Z ∧ x ∉ I.crossCols ∧ x ∉ S.stepCols := by
  rcases (freeRange_mem_iff I.D (S.Z ++ I.crossCols ++ S.stepCols) x).mp hx with ⟨h1, h2, hnot⟩
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro hZ; exact hnot (List.mem_append_left _ (List.mem_append_left _ hZ))
  · intro hC; exact hnot (List.mem_append_left _ (List.mem_append_right _ hC))
  · intro hS; exact hnot (List.mem_append_right _ hS)

/-! ## Rank dominance inequalities for Groups 2 and 3 -/

private theorem countLe_freeRange_eq_countLe_Z {I : ReducedInput} (S : StepLayout I)
    {v : Nat} (hv : v ∈ S.Z) :
    OuterPressure.countLe (freeRange I.D (I.crossCols ++ S.stepCols)) v =
    OuterPressure.countLe S.Z v := by
  rcases List.getElem_of_mem hv with ⟨j, hj, hZj⟩
  have hF_len : S.Z.length ≤ (freeRange I.D (I.crossCols ++ S.stepCols)).length := by
    rw [S.Z_eq, List.length_take]
    exact Nat.min_le_right _ _
  have hjF : j < (freeRange I.D (I.crossCols ++ S.stepCols)).length :=
    Nat.lt_of_lt_of_le hj hF_len
  have hFj : (freeRange I.D (I.crossCols ++ S.stepCols))[j]'hjF = v := by
    have htake : ((freeRange I.D (I.crossCols ++ S.stepCols)).take (I.G + I.g))[j]'(by
        rw [← S.Z_eq]; exact hj) = v := by
      simpa [S.Z_eq] using hZj
    simpa [List.getElem_take] using htake
  rw [← hFj, countLe_getElem_eq_succ (freeRange_pairwise_lt _ _) hjF]
  rw [hFj, ← hZj, countLe_getElem_eq_succ S.Z_pairwise_lt hj]

/-- Group 2 rank inequality (`shifted_guards.md` line 530):
`S.unassignedZ[k] ≤ S.nonStep[3 * I.w + I.g + k]`. -/
private theorem unassignedZ_le_nonStep {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {k : Nat} (hk : k < I.g) :
    S.unassignedZ[k]'(by rw [unassignedZ_length S]; exact hk) ≤
    S.nonStep[3 * I.w + I.g + k]'(by
      have := nonStep_length S
      have := three_w_add_two_g_add_P_eq ha
      have := I.two_R_le_D ha
      omega) := by
  have hk_uz : k < S.unassignedZ.length := by rw [unassignedZ_length S]; exact hk
  let v := S.unassignedZ[k]'hk_uz
  have hv_uz : v ∈ S.unassignedZ := List.getElem_mem hk_uz
  have hv_Z : v ∈ S.Z := unassignedZ_mem_Z S hv_uz
  have hv_bounds := S.Z_bounds hv_Z
  have hcnt_Z : OuterPressure.countLe S.Z v ≤ I.G + k + 1 := by
    have hsplit := countLe_filter_add S.Z (fun x => S.guardFirstList.contains x) v
    have huz : OuterPressure.countLe S.unassignedZ v = k + 1 :=
      countLe_getElem_eq_succ (unassignedZ_pairwise_lt S) hk_uz
    have hgf_le : OuterPressure.countLe (S.Z.filter (fun x => S.guardFirstList.contains x)) v ≤ I.G := by
      have h1 := countLe_le_length (S.Z.filter (fun x => S.guardFirstList.contains x)) v
      have h2 := Z_filter_guardFirstList_length S
      omega
    unfold StepLayout.unassignedZ at huz
    omega
  have hcnt_nonStep : OuterPressure.countLe S.nonStep v ≤ 3 * I.w + I.g + k + 1 := by
    have h1 := freeRange_countLe I.D S.stepCols S.stepCols_nodup S.stepCols_bounds v hv_bounds.2
    have h2 := freeRange_countLe I.D (I.crossCols ++ S.stepCols)
      (cross_step_nodup S) (fun x hx => cross_step_bounds ha S hx) v hv_bounds.2
    rw [countLe_append, countLe_freeRange_eq_countLe_Z S hv_Z] at h2
    have hC_le : OuterPressure.countLe I.crossCols v ≤ I.H := by
      have := countLe_le_length I.crossCols v
      rw [I.crossCols_length] at this
      exact this
    have hGH := I.G_add_H_eq ha
    unfold StepLayout.nonStep
    omega
  have hv_ns : v ∈ S.nonStep :=
    (nonStep_mem_iff S v).mpr ⟨hv_bounds.1, hv_bounds.2, S.Z_disj_step hv_Z⟩
  rcases List.getElem_of_mem hv_ns with ⟨m, hm, hvm⟩
  have hcnt_m : OuterPressure.countLe S.nonStep v = m + 1 := by
    rw [← hvm]
    exact countLe_getElem_eq_succ (nonStep_pairwise_lt S) hm
  have hm_le : m ≤ 3 * I.w + I.g + k := by omega
  have hidx_lt : 3 * I.w + I.g + k < S.nonStep.length := by
    have := nonStep_length S
    have := three_w_add_two_g_add_P_eq ha
    have := I.two_R_le_D ha
    omega
  have hdom := pairwise_lt_le_of_le (nonStep_pairwise_lt S) hm hidx_lt hm_le
  simpa [hvm] using hdom

/-- Group 3 rank inequality (`shifted_guards.md` lines 533–537):
`S.compCols[k] ≤ S.nonStep[3 * I.w + 2 * I.g + k]`. -/
private theorem compCols_le_nonStep_drop {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {k : Nat} (hk : k < I.D - I.R) :
    S.compCols[k]'(by rw [compCols_length ha S]; exact hk) ≤
    S.nonStep[3 * I.w + 2 * I.g + k]'(by
      have := nonStep_length S
      have := three_w_add_two_g_add_P_eq ha
      have := I.two_R_le_D ha
      omega) := by
  let compRow1 := S.nonStep.drop (3 * I.w + 2 * I.g)
  have hpref_le : 3 * I.w + 2 * I.g ≤ S.nonStep.length := by
    have := nonStep_length S
    have := three_w_add_two_g_add_P_eq ha
    have := I.two_R_le_D ha
    omega
  have hA : compRow1.Pairwise (· < ·) := pairwise_drop (nonStep_pairwise_lt S) _
  have hB : S.compCols.Pairwise (· < ·) := compCols_pairwise_lt S
  have hcnt : ∀ M, OuterPressure.countLe compRow1 M ≤ OuterPressure.countLe S.compCols M := by
    intro M
    dsimp only [compRow1]
    rw [countLe_drop_eq_sub (nonStep_pairwise_lt S) hpref_le M]
    have hns_le : ∀ x ∈ S.nonStep, x ≤ I.D := fun x hx => ((nonStep_mem_iff S x).mp hx).2.1
    have hcc_le : ∀ x ∈ S.compCols, x ≤ I.D := fun x hx => (compCols_mem_spec S hx).2.1
    rw [countLe_min_of_le hns_le M, countLe_min_of_le hcc_le M]
    have hM' : min M I.D ≤ I.D := Nat.min_le_right M I.D
    have h1 := freeRange_countLe I.D S.stepCols S.stepCols_nodup S.stepCols_bounds (min M I.D) hM'
    have h2 := freeRange_countLe I.D (S.Z ++ I.crossCols ++ S.stepCols)
      (blocked_all_nodup S) (fun x hx => blocked_all_bounds ha S hx) (min M I.D) hM'
    rw [countLe_append, countLe_append] at h2
    have hZ_le : OuterPressure.countLe S.Z (min M I.D) ≤ I.G + I.g := by
      have := countLe_le_length S.Z (min M I.D)
      rw [S.Z_length] at this
      exact this
    have hC_le : OuterPressure.countLe I.crossCols (min M I.D) ≤ I.H := by
      have := countLe_le_length I.crossCols (min M I.D)
      rw [I.crossCols_length] at this
      exact this
    have hGH := I.G_add_H_eq ha
    unfold StepLayout.nonStep StepLayout.compCols
    omega
  have hkA : k < compRow1.length := by
    dsimp only [compRow1]
    rw [List.length_drop, nonStep_length S]
    have := three_w_add_two_g_add_P_eq ha
    have := I.two_R_le_D ha
    omega
  have hkB : k < S.compCols.length := by rw [compCols_length ha S]; exact hk
  have hdom := rank_dom_of_countLe hA hB hcnt hkA hkB
  simpa [compRow1, List.getElem_drop] using hdom

/-! ## Construction of `visits` and `owner` -/

private def commonVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (i : Fin (I.D - I.a)) : List Nat :=
  if h1 : i.val < I.w then
    [i.val + 1, I.w + i.val + 1, 2 * I.w + i.val + 1]
  else if h2 : i.val < I.w + I.g then
    let k := i.val - I.w
    [3 * I.w + k + 1,
     S.nonStep[3 * I.w + I.g + k]'(by
       have := nonStep_length S
       have := three_w_add_two_g_add_P_eq ha
       have := I.two_R_le_D ha
       omega),
     I.D + S.unassignedZ[k]'(by rw [unassignedZ_length S]; omega)]
  else
    let k := i.val - (I.w + I.g)
    [S.nonStep[3 * I.w + 2 * I.g + k]'(by
       have := nonStep_length S
       have := three_w_add_two_g_add_P_eq ha
       have := common_count_eq ha
       have := I.two_R_le_D ha
       omega),
     I.D + S.compCols[k]'(by
       have := compCols_length ha S
       have := common_count_eq ha
       omega),
     2 * I.D + S.compCols[k]'(by
       have := compCols_length ha S
       have := common_count_eq ha
       omega)]

private def commonOwner {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (day : Nat) : Option (Fin (I.D - I.a)) :=
  have hcnt := common_count_eq ha
  if hrow1 : 1 ≤ day ∧ day ≤ I.D then
    let idx := S.nonStep.idxOf day
    if h1 : idx < I.w then
      some ⟨idx, by omega⟩
    else if h2 : idx < 2 * I.w then
      some ⟨idx - I.w, by omega⟩
    else if h3 : idx < 3 * I.w then
      some ⟨idx - 2 * I.w, by omega⟩
    else if h4 : idx < 3 * I.w + I.g then
      some ⟨I.w + (idx - 3 * I.w), by omega⟩
    else if h5 : idx < 3 * I.w + 2 * I.g then
      some ⟨I.w + (idx - (3 * I.w + I.g)), by omega⟩
    else if h6 : idx < S.nonStep.length then
      have hlen := nonStep_length S
      have hR := three_w_add_two_g_add_P_eq ha
      have h2R := I.two_R_le_D ha
      some ⟨I.w + I.g + (idx - (3 * I.w + 2 * I.g)), by omega⟩
    else
      none
  else if hrow2 : I.D < day ∧ day ≤ 2 * I.D then
    let col := day - I.D
    if S.unassignedZ.contains col then
      let k := S.unassignedZ.idxOf col
      if hk : k < I.g then
        some ⟨I.w + k, by omega⟩
      else
        none
    else if S.compCols.contains col then
      let k := S.compCols.idxOf col
      if hk : k < I.D - I.R then
        some ⟨I.w + I.g + k, by omega⟩
      else
        none
    else
      none
  else if hrow3 : 2 * I.D < day ∧ day ≤ 3 * I.D then
    let col := day - 2 * I.D
    if S.compCols.contains col then
      let k := S.compCols.idxOf col
      if hk : k < I.D - I.R then
        some ⟨I.w + I.g + k, by omega⟩
      else
        none
    else
      none
  else
    none

/-! ## Owner verification lemmas -/

private theorem commonOwner_row1_nonStep {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {r : Nat} (hr : r < S.nonStep.length) :
    commonOwner ha S (S.nonStep[r]'hr) =
      let hcnt := common_count_eq ha
      if h1 : r < I.w then
        some ⟨r, by omega⟩
      else if h2 : r < 2 * I.w then
        some ⟨r - I.w, by omega⟩
      else if h3 : r < 3 * I.w then
        some ⟨r - 2 * I.w, by omega⟩
      else if h4 : r < 3 * I.w + I.g then
        some ⟨I.w + (r - 3 * I.w), by omega⟩
      else if h5 : r < 3 * I.w + 2 * I.g then
        some ⟨I.w + (r - (3 * I.w + I.g)), by omega⟩
      else
        have hlen := nonStep_length S
        have hR := three_w_add_two_g_add_P_eq ha
        have h2R := I.two_R_le_D ha
        some ⟨I.w + I.g + (r - (3 * I.w + 2 * I.g)), by omega⟩ := by
  have hb := (nonStep_mem_iff S (S.nonStep[r]'hr)).mp (List.getElem_mem hr)
  have hrow1 : 1 ≤ S.nonStep[r]'hr ∧ S.nonStep[r]'hr ≤ I.D := ⟨hb.1, hb.2.1⟩
  have hidx : S.nonStep.idxOf (S.nonStep[r]'hr) = r :=
    getElem_indexOf_eq (nonStep_nodup S) hr
  unfold commonOwner
  rw [dite_eq_left hrow1]
  simp only [hidx, hr, ↓reduceDIte]

private theorem commonOwner_row2_unassignedZ {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {k : Nat} (hk : k < I.g) :
    commonOwner ha S (I.D + S.unassignedZ[k]'(by rw [unassignedZ_length S]; exact hk)) =
      some ⟨I.w + k, by have := common_count_eq ha; omega⟩ := by
  have hk_uz : k < S.unassignedZ.length := by rw [unassignedZ_length S]; exact hk
  let v := S.unassignedZ[k]'hk_uz
  have hv_mem : v ∈ S.unassignedZ := List.getElem_mem hk_uz
  have hv_bounds := S.Z_bounds (unassignedZ_mem_Z S hv_mem)
  have hnot1 : ¬ (1 ≤ I.D + v ∧ I.D + v ≤ I.D) := by omega
  have hrow2 : I.D < I.D + v ∧ I.D + v ≤ 2 * I.D := by omega
  have hsub : I.D + v - I.D = v := by omega
  have hcont : S.unassignedZ.contains v = true := List.contains_iff_mem.mpr hv_mem
  have hidx : S.unassignedZ.idxOf v = k := getElem_indexOf_eq (unassignedZ_nodup S) hk_uz
  dsimp only [v] at hnot1 hrow2 hsub hcont hidx
  unfold commonOwner
  rw [dite_eq_right hnot1, dite_eq_left hrow2]
  simp only [hsub, hcont, ↓reduceIte, hidx, hk, ↓reduceDIte]

private theorem commonOwner_row2_compCols {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {k : Nat} (hk : k < I.D - I.R) :
    commonOwner ha S (I.D + S.compCols[k]'(by rw [compCols_length ha S]; exact hk)) =
      some ⟨I.w + I.g + k, by have := common_count_eq ha; omega⟩ := by
  have hk_cc : k < S.compCols.length := by rw [compCols_length ha S]; exact hk
  let c := S.compCols[k]'hk_cc
  have hc_mem : c ∈ S.compCols := List.getElem_mem hk_cc
  have hc_spec := compCols_mem_spec S hc_mem
  have hnot1 : ¬ (1 ≤ I.D + c ∧ I.D + c ≤ I.D) := by omega
  have hrow2 : I.D < I.D + c ∧ I.D + c ≤ 2 * I.D := by omega
  have hsub : I.D + c - I.D = c := by omega
  have hnot_uz : S.unassignedZ.contains c = false := by
    cases h : S.unassignedZ.contains c with
    | false => rfl
    | true => exact absurd (unassignedZ_mem_Z S (List.contains_iff_mem.mp h)) hc_spec.2.2.1
  have hcont : S.compCols.contains c = true := List.contains_iff_mem.mpr hc_mem
  have hidx : S.compCols.idxOf c = k := getElem_indexOf_eq (compCols_nodup S) hk_cc
  dsimp only [c] at hnot1 hrow2 hsub hnot_uz hcont hidx
  unfold commonOwner
  rw [dite_eq_right hnot1, dite_eq_left hrow2]
  simp only [hsub, hnot_uz, Bool.false_eq_true, ↓reduceIte, hcont, hidx, hk, ↓reduceDIte]

private theorem commonOwner_row3_compCols {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {k : Nat} (hk : k < I.D - I.R) :
    commonOwner ha S (2 * I.D + S.compCols[k]'(by rw [compCols_length ha S]; exact hk)) =
      some ⟨I.w + I.g + k, by have := common_count_eq ha; omega⟩ := by
  have hk_cc : k < S.compCols.length := by rw [compCols_length ha S]; exact hk
  let c := S.compCols[k]'hk_cc
  have hc_mem : c ∈ S.compCols := List.getElem_mem hk_cc
  have hc_spec := compCols_mem_spec S hc_mem
  have hnot1 : ¬ (1 ≤ 2 * I.D + c ∧ 2 * I.D + c ≤ I.D) := by omega
  have hnot2 : ¬ (I.D < 2 * I.D + c ∧ 2 * I.D + c ≤ 2 * I.D) := by omega
  have hrow3 : 2 * I.D < 2 * I.D + c ∧ 2 * I.D + c ≤ 3 * I.D := by omega
  have hsub : 2 * I.D + c - 2 * I.D = c := by omega
  have hcont : S.compCols.contains c = true := List.contains_iff_mem.mpr hc_mem
  have hidx : S.compCols.idxOf c = k := getElem_indexOf_eq (compCols_nodup S) hk_cc
  dsimp only [c] at hnot1 hnot2 hrow3 hsub hcont hidx
  unfold commonOwner
  rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left hrow3]
  simp only [hsub, hcont, ↓reduceIte, hidx, hk, ↓reduceDIte]

private theorem common_owner_mem {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (i : Fin (I.D - I.a)) (day : Nat) (hmem : day ∈ commonVisits ha S i) :
    commonOwner ha S day = some i := by
  have hlen := nonStep_length S
  have hR := three_w_add_two_g_add_P_eq ha
  have h2R := I.two_R_le_D ha
  have hcnt := common_count_eq ha
  unfold commonVisits at hmem
  by_cases h1 : i.val < I.w
  · rw [dite_eq_left h1] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · have hr : i.val < S.nonStep.length := by omega
      have heq := nonStep_getElem_eq_succ ha S (r := i.val) (by omega)
      rw [← heq, commonOwner_row1_nonStep ha S hr]
      simp only [h1, ↓reduceDIte]
    · have hr : I.w + i.val < S.nonStep.length := by omega
      have heq := nonStep_getElem_eq_succ ha S (r := I.w + i.val) (by omega)
      rw [← heq, commonOwner_row1_nonStep ha S hr]
      have hn1 : ¬ (I.w + i.val < I.w) := by omega
      have h2 : I.w + i.val < 2 * I.w := by omega
      simp only [hn1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · have hr : 2 * I.w + i.val < S.nonStep.length := by omega
      have heq := nonStep_getElem_eq_succ ha S (r := 2 * I.w + i.val) (by omega)
      rw [← heq, commonOwner_row1_nonStep ha S hr]
      have hn1 : ¬ (2 * I.w + i.val < I.w) := by omega
      have hn2 : ¬ (2 * I.w + i.val < 2 * I.w) := by omega
      have h3 : 2 * I.w + i.val < 3 * I.w := by omega
      simp only [hn1, hn2, h3, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [dite_eq_right h1] at hmem
    by_cases h2 : i.val < I.w + I.g
    · rw [dite_eq_left h2] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      let k := i.val - I.w
      have hk : k < I.g := by omega
      rcases hmem with rfl | rfl | rfl
      · have hr : 3 * I.w + k < S.nonStep.length := by omega
        have heq := nonStep_getElem_eq_succ ha S (r := 3 * I.w + k) (by omega)
        rw [← heq, commonOwner_row1_nonStep ha S hr]
        have hn1 : ¬ (3 * I.w + k < I.w) := by omega
        have hn2 : ¬ (3 * I.w + k < 2 * I.w) := by omega
        have hn3 : ¬ (3 * I.w + k < 3 * I.w) := by omega
        have h4 : 3 * I.w + k < 3 * I.w + I.g := by omega
        simp only [hn1, hn2, hn3, h4, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · have hr : 3 * I.w + I.g + k < S.nonStep.length := by omega
        rw [commonOwner_row1_nonStep ha S hr]
        have hn1 : ¬ (3 * I.w + I.g + k < I.w) := by omega
        have hn2 : ¬ (3 * I.w + I.g + k < 2 * I.w) := by omega
        have hn3 : ¬ (3 * I.w + I.g + k < 3 * I.w) := by omega
        have hn4 : ¬ (3 * I.w + I.g + k < 3 * I.w + I.g) := by omega
        have h5 : 3 * I.w + I.g + k < 3 * I.w + 2 * I.g := by omega
        simp only [hn1, hn2, hn3, hn4, h5, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [commonOwner_row2_unassignedZ ha S hk]
        congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right h2] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      let k := i.val - (I.w + I.g)
      have hk : k < I.D - I.R := by omega
      rcases hmem with rfl | rfl | rfl
      · have hr : 3 * I.w + 2 * I.g + k < S.nonStep.length := by omega
        rw [commonOwner_row1_nonStep ha S hr]
        have hn1 : ¬ (3 * I.w + 2 * I.g + k < I.w) := by omega
        have hn2 : ¬ (3 * I.w + 2 * I.g + k < 2 * I.w) := by omega
        have hn3 : ¬ (3 * I.w + 2 * I.g + k < 3 * I.w) := by omega
        have hn4 : ¬ (3 * I.w + 2 * I.g + k < 3 * I.w + I.g) := by omega
        have hn5 : ¬ (3 * I.w + 2 * I.g + k < 3 * I.w + 2 * I.g) := by omega
        simp only [hn1, hn2, hn3, hn4, hn5, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [commonOwner_row2_compCols ha S hk]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [commonOwner_row3_compCols ha S hk]
        congr 1; exact Fin.ext (by dsimp only; omega)

/-! ## Validity and day-support verification -/

private theorem common_valid {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (i : Fin (I.D - I.a)) :
    (commonVisits ha S i).length = 3 ∧ ValidVisits I.D (commonVisits ha S i) := by
  have hR := three_w_add_two_g_add_P_eq ha
  have h2R := I.two_R_le_D ha
  have hcnt := common_count_eq ha
  have hDpos := I.hD_pos
  unfold commonVisits
  by_cases h1 : i.val < I.w
  · rw [dite_eq_left h1]
    refine ⟨rfl, ?_⟩
    rw [validVisits_three_iff]
    omega
  · rw [dite_eq_right h1]
    by_cases h2 : i.val < I.w + I.g
    · rw [dite_eq_left h2]
      refine ⟨rfl, ?_⟩
      rw [validVisits_three_iff]
      let k := i.val - I.w
      have hk : k < I.g := by omega
      have hidx : 3 * I.w + I.g + k < S.nonStep.length := by
        have := nonStep_length S; omega
      have hge1 : ∀ x ∈ S.nonStep, 1 ≤ x := fun x hx => ((nonStep_mem_iff S x).mp hx).1
      have hd2_ge := strict_getElem_ge (nonStep_pairwise_lt S) hge1 hidx
      have hd2_le := ((nonStep_mem_iff S _).mp (List.getElem_mem hidx)).2.1
      have hv_bounds := S.Z_bounds (unassignedZ_mem_Z S (List.getElem_mem (by
        rw [unassignedZ_length S]; exact hk)))
      have hv_le := unassignedZ_le_nonStep ha S hk
      dsimp only [k] at hd2_ge hd2_le hv_bounds hv_le
      omega
    · rw [dite_eq_right h2]
      refine ⟨rfl, ?_⟩
      rw [validVisits_three_iff]
      let k := i.val - (I.w + I.g)
      have hk : k < I.D - I.R := by omega
      have hidx : 3 * I.w + 2 * I.g + k < S.nonStep.length := by
        have := nonStep_length S; omega
      have hd1_mem := (nonStep_mem_iff S _).mp (List.getElem_mem hidx)
      have hc_spec := compCols_mem_spec S (List.getElem_mem (by
        rw [compCols_length ha S]; exact hk))
      have hc_le := compCols_le_nonStep_drop ha S hk
      dsimp only [k] at hd1_mem hc_spec hc_le
      omega

private theorem common_day_support {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (i : Fin (I.D - I.a)) (day : Nat) (hmem : day ∈ commonVisits ha S i) :
    (1 ≤ day ∧ day ≤ I.D ∧ day ∉ S.stepCols) ∨
    (I.D < day ∧ day ≤ 2 * I.D ∧
      day - I.D ∉ S.guardFirstList ∧ day - I.D ∉ I.crossCols ∧ day - I.D ∉ S.stepCols) ∨
    (2 * I.D < day ∧ day ≤ 3 * I.D ∧
      day - 2 * I.D ∉ S.Z ∧ day - 2 * I.D ∉ I.crossCols ∧ day - 2 * I.D ∉ S.stepCols) := by
  have hR := three_w_add_two_g_add_P_eq ha
  have h2R := I.two_R_le_D ha
  have hcnt := common_count_eq ha
  unfold commonVisits at hmem
  by_cases h1 : i.val < I.w
  · rw [dite_eq_left h1] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    left
    rcases hmem with rfl | rfl | rfl
    · exact ⟨by omega, by omega, fun hs => by have := S.stepCols_gt_3wg _ hs; omega⟩
    · exact ⟨by omega, by omega, fun hs => by have := S.stepCols_gt_3wg _ hs; omega⟩
    · exact ⟨by omega, by omega, fun hs => by have := S.stepCols_gt_3wg _ hs; omega⟩
  · rw [dite_eq_right h1] at hmem
    by_cases h2 : i.val < I.w + I.g
    · rw [dite_eq_left h2] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · left
        exact ⟨by omega, by omega, fun hs => by have := S.stepCols_gt_3wg _ hs; omega⟩
      · left
        exact (nonStep_mem_iff S _).mp (List.getElem_mem _)
      · right; left
        have hk_uz : i.val - I.w < S.unassignedZ.length := by rw [unassignedZ_length S]; omega
        have hv_uz := List.getElem_mem hk_uz
        have hv_Z := unassignedZ_mem_Z S hv_uz
        have hvb := S.Z_bounds hv_Z
        have hsub : I.D + S.unassignedZ[i.val - I.w]'hk_uz - I.D =
            S.unassignedZ[i.val - I.w]'hk_uz := by omega
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [hsub]; exact unassignedZ_not_mem_guardFirstList S hv_uz
        · rw [hsub]; exact S.Z_disj_cross hv_Z
        · rw [hsub]; exact S.Z_disj_step hv_Z
    · rw [dite_eq_right h2] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · left
        exact (nonStep_mem_iff S _).mp (List.getElem_mem _)
      · right; left
        have hk_cc : i.val - (I.w + I.g) < S.compCols.length := by
          rw [compCols_length ha S]; omega
        have hc_spec := compCols_mem_spec S (List.getElem_mem hk_cc)
        have hsub : I.D + S.compCols[i.val - (I.w + I.g)]'hk_cc - I.D =
            S.compCols[i.val - (I.w + I.g)]'hk_cc := by omega
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [hsub]; exact fun hgf => hc_spec.2.2.1 (guardFirstList_sub_Z S hgf)
        · rw [hsub]; exact hc_spec.2.2.2.1
        · rw [hsub]; exact hc_spec.2.2.2.2
      · right; right
        have hk_cc : i.val - (I.w + I.g) < S.compCols.length := by
          rw [compCols_length ha S]; omega
        have hc_spec := compCols_mem_spec S (List.getElem_mem hk_cc)
        have hsub : 2 * I.D + S.compCols[i.val - (I.w + I.g)]'hk_cc - 2 * I.D =
            S.compCols[i.val - (I.w + I.g)]'hk_cc := by omega
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [hsub]; exact hc_spec.2.2.1
        · rw [hsub]; exact hc_spec.2.2.2.1
        · rw [hsub]; exact hc_spec.2.2.2.2

/-- Construct the `D - a` common-style triples from any `StepLayout I` (`a < 2t`). -/
def StepLayout.buildCommon {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I) :
    CommonAssignment I S where
  visits := commonVisits ha S
  owner := commonOwner ha S
  owner_mem := common_owner_mem ha S
  valid := common_valid ha S
  day_support := common_day_support ha S

end Pinwheel.ThreeVisits.ShiftedGuards
