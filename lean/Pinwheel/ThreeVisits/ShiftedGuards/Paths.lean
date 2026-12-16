import Pinwheel.ThreeVisits.ShiftedGuards.Roles
import Pinwheel.ThreeVisits.ShiftedGuards.ClosedPath

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Path selection and sufficiency (`shifted_guards.md`, Section 6, lines 336–441)

Defines `ReducedInput.sumPairA`, `GuardPath`, and `PathPlan`, proves the path-budget
inequalities (eqs. (14) and (15)), and constructs a `PathPlan` for every `ReducedInput`
with `a < 2t`.
-/

/-! ## Private `Rat` helpers -/

private theorem rat_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_sub_self_zero (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_max_eq_left {a b : Rat} (h : b ≤ a) : max a b = a := by
  simp only [max, Max.max]
  split
  · rename_i hab; exact Rat.le_antisymm h hab
  · rfl

private theorem rat_max_eq_right {a b : Rat} (h : a ≤ b) : max a b = b := by
  simp only [max, Max.max]
  split
  · rfl
  · rename_i hna; exact absurd h hna

private theorem rat_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - c ≤ b := by
  have h1 := rat_sub_le_sub_right h c
  rwa [rat_add_sub_cancel] at h1

private theorem rat_sub_lt_of_lt_add {a b c : Rat} (h : a < b + c) : a - c < b := by
  have h1 := rat_sub_lt_sub_right h c
  rwa [rat_add_sub_cancel] at h1

private theorem rat_frac_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  rw [rat_div_le_iff (rat_natCast_pos hb), Rat.mul_comm ((c : Rat) / (d : Rat)),
      rat_mul_div_assoc, rat_le_div_iff (rat_natCast_pos hd), Rat.mul_comm (b : Rat) (c : Rat),
      ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact rat_natCast_le h

private theorem rat_half_lt_two : (1 : Rat) / 2 < 2 := by
  have h2 : (0 : Rat) < 2 := by decide
  have hm := Rat.mul_lt_mul_of_pos_right (by decide : (1 : Rat) < 4) (Rat.inv_pos.mpr h2)
  have h42 : (4 : Rat) * (2 : Rat)⁻¹ = 2 := by
    rw [← Rat.div_def]
    have h := rat_nat_div_mul (a := 4) (b := 2) (c := 1) (d := 2) (by decide) (by decide)
    simpa [Rat.mul_one] using h
  rw [← Rat.div_def, h42] at hm
  exact hm

private theorem rat_div_eq_double_div (x D : Nat) (hD : 0 < D) :
    (x : Rat) / (D : Rat) = ((2 * x : Nat) : Rat) / ((2 * D : Nat) : Rat) := by
  have hD_ne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hD)
  have h2_ne : (2 : Rat) ≠ 0 := by decide
  rw [Rat.natCast_mul 2 x, Rat.natCast_mul 2 D]
  change (x : Rat) / (D : Rat) = (2 * (x : Rat)) / (2 * (D : Rat))
  rw [Rat.mul_comm 2 (x : Rat), Rat.mul_comm 2 (D : Rat)]
  exact (rat_div_mul_cancel_right hD_ne h2_ne).symm

private theorem rat_four_thirds_sub_one : (4 : Rat) / 3 - 1 = (1 : Rat) / 3 := by
  have h3_ne : (3 : Rat) ≠ 0 := by decide
  have h1 : (3 : Rat) / 3 = 1 := by
    rw [Rat.div_def, Rat.mul_inv_cancel _ h3_ne]
  have hadd : (1 : Rat) / 3 + 1 = (4 : Rat) / 3 := by
    calc (1 : Rat) / 3 + 1 = (1 : Rat) / 3 + (3 : Rat) / 3 := by rw [h1]
      _ = ((1 : Rat) + 3) / 3 := (rat_add_div 1 3 3).symm
      _ = (4 : Rat) / 3 := by
        congr 1
        change ((1 : Nat) : Rat) + ((3 : Nat) : Rat) = ((4 : Nat) : Rat)
        rw [← Rat.natCast_add]
  rw [← hadd, rat_add_sub_cancel]

private theorem rat_three_halves_sub_one : (3 : Rat) / 2 - 1 = (1 : Rat) / 2 := by
  have h2_ne : (2 : Rat) ≠ 0 := by decide
  have h1 : (2 : Rat) / 2 = 1 := by
    rw [Rat.div_def, Rat.mul_inv_cancel _ h2_ne]
  have hadd : (1 : Rat) / 2 + 1 = (3 : Rat) / 2 := by
    calc (1 : Rat) / 2 + 1 = (1 : Rat) / 2 + (2 : Rat) / 2 := by rw [h1]
      _ = ((1 : Rat) + 2) / 2 := (rat_add_div 1 2 2).symm
      _ = (3 : Rat) / 2 := by
        congr 1
        change ((1 : Nat) : Rat) + ((2 : Nat) : Rat) = ((3 : Nat) : Rat)
        rw [← Rat.natCast_add]
  rw [← hadd, rat_add_sub_cancel]

private theorem rat_five_eighths_add_three_eighths : (5 : Rat) / 8 + (3 : Rat) / 8 = 1 := by
  rw [← rat_add_div]
  have h8 : (5 : Rat) + 3 = 8 := by
    change ((5 : Nat) : Rat) + ((3 : Nat) : Rat) = ((8 : Nat) : Rat)
    rw [← Rat.natCast_add]
  rw [h8, Rat.div_def, Rat.mul_inv_cancel _ (by decide : (8 : Rat) ≠ 0)]

private theorem rat_five_eighths_sub_max_le (x : Rat) :
    (5 : Rat) / 8 - max (x - (3 : Rat) / 8) 0 ≤ 1 - x := by
  have hle : x - (3 : Rat) / 8 ≤ max (x - (3 : Rat) / 8) 0 :=
    ReducedInput.rat_le_max_left _ _
  have hstep := rat_sub_le_sub_left hle ((5 : Rat) / 8)
  have heq : (5 : Rat) / 8 - (x - (3 : Rat) / 8) = 1 - x := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        Rat.add_comm (-x) ((3 : Rat) / 8), ← Rat.add_assoc,
        rat_five_eighths_add_three_eighths, ← Rat.sub_eq_add_neg]
  rwa [heq] at hstep

private theorem ratListSum_append (xs ys : List Rat) :
    ratListSum (xs ++ ys) = ratListSum xs + ratListSum ys := by
  induction xs with
  | nil => simp [ratListSum, Rat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, ratListSum, ih, Rat.add_assoc]

private theorem finSum_one (f : Fin 1 → Rat) : finSum f = f ⟨0, Nat.zero_lt_one⟩ := by
  have h : f = fun _ : Fin 1 => f ⟨0, Nat.zero_lt_one⟩ := by
    funext i
    congr 1
    exact Fin.ext (by omega)
  rw [h, finSum_const]
  change (1 : Rat) * _ = _
  exact Rat.one_mul _

/-! ## Public definitions -/

namespace ReducedInput

/-- Sum of `pairA` over pairs `start, start + 1, ..., start + len - 1`. -/
def sumPairA (I : ReducedInput) (start len : Nat) : Nat :=
  ((List.range len).map (fun k => I.pairA (start + k))).sum

theorem sumPairA_zero (I : ReducedInput) (start : Nat) :
    I.sumPairA start 0 = 0 := rfl

theorem sumPairA_succ (I : ReducedInput) (start len : Nat) :
    I.sumPairA start (len + 1) = I.sumPairA start len + I.pairA (start + len) := by
  unfold sumPairA
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sumPairA_one (I : ReducedInput) (start : Nat) :
    I.sumPairA start 1 = I.pairA start := by
  rw [sumPairA_succ, sumPairA_zero, Nat.zero_add, Nat.add_zero]

end ReducedInput

/-- A path assigned to 0-indexed available guard `guardIdx < M`
(whose early-task index is `I.G - I.M + guardIdx`). -/
structure GuardPath where
  guardIdx : Nat
  isSpecial : Bool
  startPair : Nat
  len : Nat
  deriving DecidableEq

/-- Complete path partition of all `pPos` positive pairs among the first `L = min P M`
available guards (`shifted_guards.md`, Section 6). -/
structure PathPlan (I : ReducedInput) where
  paths : List GuardPath
  len_le_L : paths.length ≤ I.L
  guardIdx_eq : ∀ k (hk : k < paths.length), (paths[k]'hk).guardIdx = k
  len_pos : ∀ p ∈ paths, 0 < p.len
  special_len_one : ∀ p ∈ paths, p.isSpecial = true → p.len = 1
  start_zero : ∀ h : 0 < paths.length, (paths[0]'h).startPair = 0
  contiguous : ∀ k (hk : k + 1 < paths.length),
    (paths[k]'(by omega)).startPair + (paths[k]'(by omega)).len = (paths[k + 1]'hk).startPair
  covers_all :
    (paths = [] ∧ I.pPos = 0) ∨
    (∃ h : 0 < paths.length,
      (paths[paths.length - 1]'(by omega)).startPair +
      (paths[paths.length - 1]'(by omega)).len = I.pPos)
  ordinary_cap : ∀ p ∈ paths, p.isSpecial = false →
    I.sumPairA p.startPair p.len + I.Bcap ≤ I.sAt (I.G - I.M + p.guardIdx)
  all_special_of_M_ge : I.pPos ≤ I.M → ∀ p ∈ paths, p.isSpecial = true

/-! ## `PathPlan` structural helper lemmas -/

namespace PathPlan

private theorem startPair_ge_index {I : ReducedInput} (plan : PathPlan I) :
    ∀ k (hk : k < plan.paths.length), k ≤ (plan.paths[k]'hk).startPair := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [plan.start_zero hk]
    exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hk' : k < plan.paths.length := by omega
    have hih := ih hk'
    have hpos := plan.len_pos (plan.paths[k]'hk') (List.getElem_mem hk')
    have hcont := plan.contiguous k hk
    omega

theorem startPair_ge_guardIdx {I : ReducedInput} (plan : PathPlan I)
    (p : GuardPath) (hp : p ∈ plan.paths) : p.guardIdx ≤ p.startPair := by
  rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
  rw [plan.guardIdx_eq k hk]
  exact plan.startPair_ge_index k hk

private theorem end_le_start_of_lt {I : ReducedInput} (plan : PathPlan I) :
    ∀ {j k : Nat} (hj : j < plan.paths.length) (hk : k < plan.paths.length),
      j < k →
      (plan.paths[j]'hj).startPair + (plan.paths[j]'hj).len ≤ (plan.paths[k]'hk).startPair := by
  intro j k hj hk hjk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hjk' : j = k
    · subst hjk'
      exact Nat.le_of_eq (plan.contiguous j hk)
    · have hk' : k < plan.paths.length := by omega
      have h1 := ih hk' (by omega)
      have hcont := plan.contiguous k hk
      have hpos := plan.len_pos (plan.paths[k]'hk') (List.getElem_mem hk')
      omega

private theorem end_le_end_of_le {I : ReducedInput} (plan : PathPlan I)
    {j k : Nat} (hj : j < plan.paths.length) (hk : k < plan.paths.length) (hjk : j ≤ k) :
    (plan.paths[j]'hj).startPair + (plan.paths[j]'hj).len ≤
      (plan.paths[k]'hk).startPair + (plan.paths[k]'hk).len := by
  by_cases heq : j = k
  · subst heq; exact Nat.le_refl _
  · have h1 := plan.end_le_start_of_lt hj hk (by omega)
    omega

theorem end_le_pPos {I : ReducedInput} (plan : PathPlan I)
    (p : GuardPath) (hp : p ∈ plan.paths) : p.startPair + p.len ≤ I.pPos := by
  rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
  rcases plan.covers_all with ⟨hnil, _⟩ | ⟨hpos, hend⟩
  · rw [hnil] at hk; simp at hk
  · have hlast : plan.paths.length - 1 < plan.paths.length := by omega
    have h1 := plan.end_le_end_of_le hk hlast (by omega)
    omega

private theorem exists_index_of_lt_end {I : ReducedInput} (plan : PathPlan I) :
    ∀ k (hk : k < plan.paths.length) (i : Nat),
      i < (plan.paths[k]'hk).startPair + (plan.paths[k]'hk).len →
      ∃ j, ∃ hj : j ≤ k,
        (plan.paths[j]'(by omega)).startPair ≤ i ∧
        i < (plan.paths[j]'(by omega)).startPair + (plan.paths[j]'(by omega)).len := by
  intro k
  induction k with
  | zero =>
    intro hk i hi
    refine ⟨0, Nat.le_refl 0, ?_, hi⟩
    rw [plan.start_zero hk]
    exact Nat.zero_le _
  | succ k ih =>
    intro hk i hi
    by_cases hge : (plan.paths[k + 1]'hk).startPair ≤ i
    · exact ⟨k + 1, Nat.le_refl _, hge, hi⟩
    · have hk' : k < plan.paths.length := by omega
      have hcont := plan.contiguous k hk
      rcases ih hk' i (by omega) with ⟨j, hj, h1, h2⟩
      exact ⟨j, by omega, h1, h2⟩

theorem pair_mem_unique {I : ReducedInput} (plan : PathPlan I) (i : Nat) (hi : i < I.pPos) :
    ∃ p ∈ plan.paths, p.startPair ≤ i ∧ i < p.startPair + p.len ∧
      ∀ q ∈ plan.paths, q.startPair ≤ i → i < q.startPair + q.len → q = p := by
  rcases plan.covers_all with ⟨_, hp0⟩ | ⟨hpos, hend⟩
  · omega
  · have hlast : plan.paths.length - 1 < plan.paths.length := by omega
    rcases plan.exists_index_of_lt_end (plan.paths.length - 1) hlast i (by omega) with
      ⟨j, hj_le, hj1, hj2⟩
    have hj : j < plan.paths.length := by omega
    refine ⟨plan.paths[j]'hj, List.getElem_mem hj, hj1, hj2, ?_⟩
    intro q hq hq1 hq2
    rcases List.getElem_of_mem hq with ⟨k, hk, rfl⟩
    by_cases hjk : j = k
    · subst hjk; rfl
    · by_cases hlt : j < k
      · have hsep := plan.end_le_start_of_lt hj hk hlt
        omega
      · have hsep := plan.end_le_start_of_lt hk hj (by omega)
        omega

end PathPlan

/-! ## Basic `ReducedInput` size bounds -/

namespace ReducedInput

theorem P_le_a (I : ReducedInput) (ha : I.a < 2 * I.t) : I.P ≤ I.a := by
  by_cases hP : 0 < I.P
  · by_cases hH : 0 < I.H
    · have := I.P_add_two_H_le_a_of_P_pos ha hP hH
      omega
    · have hC := I.C_le_t ha
      have hCw := I.C_ge_w
      dsimp only [H, P, w] at *
      omega
  · omega

theorem Bcap_le_R_add_q_add_H (I : ReducedInput) (ha : I.a < 2 * I.t) :
    I.Bcap ≤ I.R + I.q + I.H := by
  have hJ := I.J_le_Gg ha
  have hR := I.R_eq ha
  unfold Bcap
  omega

theorem R_add_q_add_H_le_D (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) :
    I.R + I.q + I.H ≤ I.D := by
  have hR := I.R_le_two_a ha
  have hq := I.four_q_le_D_of_P_pos ha hP
  have h4a := I.h4a_le_D
  have ht := I.ht_le
  have hH : I.H ≤ I.a := by unfold H; omega
  omega

theorem Bcap_le_D (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) :
    I.Bcap ≤ I.D :=
  Nat.le_trans (I.Bcap_le_R_add_q_add_H ha) (I.R_add_q_add_H_le_D ha hP)

/-! ## Path budget inequalities: eqs. (14) and (15) -/

private theorem nPlus_ge_of_M_lt_pPos (I : ReducedInput) (ha : I.a < 2 * I.t)
    (hM : I.M < I.pPos) : I.G + 2 * I.M + 1 ≤ I.nPlus := by
  have hpPos_le := I.pPos_le_P
  have hA_eq := I.A_eq ha
  have hA_le := I.A_le_at ha
  have hk_lt_A : I.G + 2 * I.M < I.A := by omega
  have hpos : 0 < I.pairA I.M := (I.pairA_pos_iff I.M (by omega)).mpr hM
  unfold pairA at hpos
  have hs_lt : I.s ⟨I.G + 2 * I.M, by omega⟩ < I.D := by
    unfold sAt at hpos
    rw [dite_eq_left (by omega)] at hpos
    omega
  have hd_eq := I.hs_eq_sub_of_lt ⟨I.G + 2 * I.M, by omega⟩ hs_lt
  have hd_le : I.dAt (I.G + 2 * I.M) ≤ 2 * I.D := by
    unfold dAt
    rw [dite_eq_left (by omega)]
    omega
  have hlt := (I.nPlus_iff ha (I.G + 2 * I.M) hk_lt_A).mp hd_le
  omega

private theorem unavail_Lcost_sum_ge (I : ReducedInput) (ha : I.a < 2 * I.t) :
    ((I.G - I.M : Nat) : Rat) / 3 + (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) ≤
      finSum (fun i : Fin (I.G - I.M) => I.LcostAt i.val) := by
  have huGM := I.u_le_G_sub_M ha
  have hMG := I.M_le_G
  have hA_eq := I.A_eq ha
  have hA_le := I.A_le_at ha
  have hsp := finSum_split huGM (fun i : Fin (I.G - I.M) => I.LcostAt i.val)
  have h43 := rat_four_thirds_sub_one
  have hpart1 : (I.u : Rat) * ((1 : Rat) / 3 + (I.a : Rat) / (I.D : Rat)) ≤
      finSum (fun i : Fin I.u => I.LcostAt i.val) := by
    rw [← finSum_const]
    apply finSum_le
    intro i
    have hi_at : i.val < I.a + I.t := by have := I.u_lt_a; omega
    unfold LcostAt
    rw [dite_eq_left hi_at]
    have hurg := I.urgent_cost_ge ⟨i.val, hi_at⟩ i.isLt
    have hsub := rat_sub_le_sub_right hurg 1
    have heq : (4 : Rat) / 3 + (I.a : Rat) / (I.D : Rat) - 1 =
        (1 : Rat) / 3 + (I.a : Rat) / (I.D : Rat) := by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm ((I.a : Rat) / (I.D : Rat)) (-1),
          ← Rat.add_assoc, ← Rat.sub_eq_add_neg, h43]
    rw [heq] at hsub
    exact Rat.le_trans hsub (I.Lcost_ge_sub_one _)
  have hpart2 : ((I.G - I.M - I.u : Nat) : Rat) * ((1 : Rat) / 3) ≤
      finSum (fun i : Fin (I.G - I.M - I.u) => I.LcostAt (I.u + i.val)) := by
    rw [← finSum_const]
    apply finSum_le
    intro i
    have hk_G : I.u + i.val < I.G := by omega
    have hk_at : I.u + i.val < I.a + I.t := by omega
    unfold LcostAt
    rw [dite_eq_left hk_at]
    have hnot : ¬ (I.D ≤ 2 * I.sAt (I.u + i.val)) := by
      rw [I.avail_guard_iff (I.u + i.val) hk_G]
      omega
    have h2s : 2 * I.s ⟨I.u + i.val, hk_at⟩ < I.D := by
      unfold sAt at hnot
      rw [dite_eq_left hk_at] at hnot
      omega
    have hgt := Rat.le_of_lt (I.s_lt_half_D_cost_gt ⟨I.u + i.val, hk_at⟩ h2s)
    have hsub := rat_sub_le_sub_right hgt 1
    rw [h43] at hsub
    exact Rat.le_trans hsub (I.Lcost_ge_sub_one _)
  have hcomb := rat_add_le_add hpart1 hpart2
  rw [← hsp] at hcomb
  have hre : (I.u : Rat) * ((1 : Rat) / 3 + (I.a : Rat) / (I.D : Rat)) +
      ((I.G - I.M - I.u : Nat) : Rat) * ((1 : Rat) / 3) =
      ((I.G - I.M : Nat) : Rat) / 3 + (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) := by
    rw [Rat.mul_add, Rat.add_assoc,
        Rat.add_comm ((I.u : Rat) * ((I.a : Rat) / (I.D : Rat))),
        ← Rat.add_assoc, ← Rat.add_mul, ← Rat.natCast_add, Nat.add_sub_of_le huGM,
        rat_mul_div_assoc, Rat.mul_one]
  rwa [hre] at hcomb

private theorem eq14_err_bound (I : ReducedInput) (ha : I.a < 2 * I.t)
    (hM : I.M < I.pPos) {y : Nat} (hy : y ≤ I.t - I.C) :
    (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
      ((2 * I.D + I.u + y : Nat) : Rat) + ((I.M * I.u : Nat) : Rat) / (I.D : Rat)
    ≤ (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3 := by
  have hpPos_le := I.pPos_le_P
  have hP : 0 < I.P := by omega
  have hD_pos : 0 < I.D := I.hD_pos
  have hA_eq := I.A_eq ha
  have hnPlus := I.nPlus_ge_of_M_lt_pPos ha hM
  have hu_lt := I.u_lt_a
  have h4a := I.h4a_le_D
  let N : Nat := 2 * I.P + I.H - 2 * I.M
  have h2M_le : 2 * I.M ≤ 2 * I.P + I.H := by omega
  have hAy_le : I.A + y - I.nPlus ≤ N + y := by omega
  have h2PH_le : 2 * I.P + I.H ≤ 2 * I.a := by
    by_cases hH : 0 < I.H
    · have := I.P_add_two_H_le_a_of_P_pos ha hP hH; omega
    · have := I.P_le_a ha; omega
  have hNy_le : N + y ≤ 2 * I.a := by
    have hCH := I.C_add_H_le_t ha
    have hCw := I.C_ge_w
    have hC_le := I.C_le_t ha
    by_cases hH : 0 < I.H
    · have hP2H := I.P_add_two_H_le_a_of_P_pos ha hP hH
      dsimp only [N, H, P, w] at *
      omega
    · dsimp only [N, H, P, w] at *
      omega
  have hden_pos : (0 : Rat) < ((2 * I.D + I.u + y : Nat) : Rat) := rat_natCast_pos (by omega)
  have hstep1 : (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
      ((2 * I.D + I.u + y : Nat) : Rat) ≤
      (((N + y : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
      ((2 * I.D + I.u + y : Nat) : Rat) := by
    apply rat_div_le_div_of_le_left hden_pos
    exact Rat.mul_le_mul_of_nonneg_right (rat_natCast_le hAy_le) Rat.natCast_nonneg
  have hsplit_nat : (N + y) * (I.u + y) = N * I.u + (N + y + I.u) * y := by
    calc (N + y) * (I.u + y)
        = (N + y) * I.u + (N + y) * y := Nat.mul_add (N + y) I.u y
      _ = N * I.u + y * I.u + (N + y) * y := by rw [Nat.add_mul]
      _ = N * I.u + (I.u * y + (N + y) * y) := by rw [Nat.mul_comm y I.u, Nat.add_assoc]
      _ = N * I.u + ((N + y) * y + I.u * y) := by rw [Nat.add_comm (I.u * y)]
      _ = N * I.u + (N + y + I.u) * y := by rw [← Nat.add_mul]
  have hsplit_rat : (((N + y : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
      ((2 * I.D + I.u + y : Nat) : Rat) =
      ((N * I.u : Nat) : Rat) / ((2 * I.D + I.u + y : Nat) : Rat) +
      (((N + y + I.u) * y : Nat) : Rat) / ((2 * I.D + I.u + y : Nat) : Rat) := by
    rw [← Rat.natCast_mul, hsplit_nat, Rat.natCast_add, rat_add_div]
  have hterm1 : ((N * I.u : Nat) : Rat) / ((2 * I.D + I.u + y : Nat) : Rat) ≤
      ((N * I.u : Nat) : Rat) / ((2 * I.D : Nat) : Rat) :=
    rat_div_le_div_of_le_right Rat.natCast_nonneg (rat_natCast_pos (by omega))
      (rat_natCast_le (by omega))
  have hterm2 : (((N + y + I.u) * y : Nat) : Rat) / ((2 * I.D + I.u + y : Nat) : Rat) ≤
      (y : Rat) / 3 := by
    have hnat : (N + y + I.u) * y * 3 ≤ y * (2 * I.D + I.u + y) := by
      have hcoef : 3 * (N + y + I.u) ≤ 2 * I.D + I.u + y := by omega
      have hmul := Nat.mul_le_mul_left y hcoef
      have hl : (N + y + I.u) * y * 3 = y * (3 * (N + y + I.u)) := by
        rw [Nat.mul_comm (N + y + I.u) y, Nat.mul_assoc, Nat.mul_comm (N + y + I.u) 3]
      rwa [hl]
    exact rat_frac_le (d := 3) (by omega) (by decide) hnat
  have hterm1_comb : ((N * I.u : Nat) : Rat) / ((2 * I.D : Nat) : Rat) +
      ((I.M * I.u : Nat) : Rat) / (I.D : Rat) ≤ (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) := by
    have hMu : ((I.M * I.u : Nat) : Rat) / (I.D : Rat) =
        ((2 * (I.M * I.u) : Nat) : Rat) / ((2 * I.D : Nat) : Rat) :=
      rat_div_eq_double_div (I.M * I.u) I.D hD_pos
    have hua : (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) =
        ((2 * (I.u * I.a) : Nat) : Rat) / ((2 * I.D : Nat) : Rat) := by
      rw [rat_mul_div_assoc, ← Rat.natCast_mul]
      exact rat_div_eq_double_div (I.u * I.a) I.D hD_pos
    rw [hMu, hua, ← rat_add_div, ← Rat.natCast_add]
    apply rat_div_le_div_of_le_left (rat_natCast_pos (by omega))
    apply rat_natCast_le
    have hN2M : N + 2 * I.M = 2 * I.P + I.H := by omega
    calc N * I.u + 2 * (I.M * I.u)
        = N * I.u + (2 * I.M) * I.u := by rw [Nat.mul_assoc]
      _ = (N + 2 * I.M) * I.u := (Nat.add_mul N (2 * I.M) I.u).symm
      _ = (2 * I.P + I.H) * I.u := by rw [hN2M]
      _ ≤ (2 * I.a) * I.u := Nat.mul_le_mul_right I.u h2PH_le
      _ = 2 * (I.u * I.a) := by rw [Nat.mul_assoc, Nat.mul_comm I.a I.u]
  have h12 : (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
      ((2 * I.D + I.u + y : Nat) : Rat) ≤
      ((N * I.u : Nat) : Rat) / ((2 * I.D : Nat) : Rat) + (y : Rat) / 3 :=
    Rat.le_trans hstep1 (by rw [hsplit_rat]; exact rat_add_le_add hterm1 hterm2)
  have hadd := (Rat.add_le_add_right (c := ((I.M * I.u : Nat) : Rat) / (I.D : Rat))).mpr h12
  have hre : ((N * I.u : Nat) : Rat) / ((2 * I.D : Nat) : Rat) + (y : Rat) / 3 +
      ((I.M * I.u : Nat) : Rat) / (I.D : Rat) =
      (((N * I.u : Nat) : Rat) / ((2 * I.D : Nat) : Rat) +
        ((I.M * I.u : Nat) : Rat) / (I.D : Rat)) + (y : Rat) / 3 := by
    rw [Rat.add_assoc, Rat.add_comm ((y : Rat) / 3), ← Rat.add_assoc]
  rw [hre] at hadd
  exact Rat.le_trans hadd ((Rat.add_le_add_right (c := (y : Rat) / 3)).mpr hterm1_comb)

/-- Path budget inequality (eq. (14) of `shifted_guards.md`). -/
theorem eq14 (I : ReducedInput) (ha : I.a < 2 * I.t) (hM : I.M < I.pPos) :
    finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val))
      + I.beta * (I.q : Rat) + (I.H : Rat) / 3
      + ((I.M * I.u : Nat) : Rat) / (I.D : Rat)
    ≤ (I.M : Rat) / 3 := by
  have hpPos_le := I.pPos_le_P
  have hP : 0 < I.P := by omega
  have hMG := I.M_le_G
  have hA_eq := I.A_eq ha
  rcases I.exists_C_witness ha hP with ⟨y, hy, _, _, hwit⟩
  have h5 := I.master_ineq_eq5 ha hP hy hwit
  -- Split `finSum (Fin A) LcostAt` into `[0, G - M)`, `[G - M, G + 2P)`, `[G + 2P, A)`.
  have hGM_le_A : I.G - I.M ≤ I.A := by omega
  have hsp1 := finSum_split hGM_le_A (fun i : Fin I.A => I.LcostAt i.val)
  have hM2P_le : I.M + 2 * I.P ≤ I.A - (I.G - I.M) := by omega
  have hsp2 := finSum_split hM2P_le
    (fun i : Fin (I.A - (I.G - I.M)) => I.LcostAt (I.G - I.M + i.val))
  have htail_nn : (0 : Rat) ≤
      finSum (fun i : Fin (I.A - (I.G - I.M) - (I.M + 2 * I.P)) =>
        I.LcostAt (I.G - I.M + (I.M + 2 * I.P + i.val))) :=
    finSum_nonneg (fun _ => I.LcostAt_nonneg _)
  have hL_ge :
      (((I.G - I.M : Nat) : Rat) / 3 + (I.u : Rat) * ((I.a : Rat) / (I.D : Rat))) +
        finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) ≤
      finSum (fun i : Fin I.A => I.LcostAt i.val) := by
    rw [hsp1, hsp2]
    have hmid : finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) ≤
        finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) +
        finSum (fun i : Fin (I.A - (I.G - I.M) - (I.M + 2 * I.P)) =>
          I.LcostAt (I.G - I.M + (I.M + 2 * I.P + i.val))) := by
      have h0 := (Rat.add_le_add_left (c := finSum (fun k : Fin (I.M + 2 * I.P) =>
        I.LcostAt (I.G - I.M + k.val)))).mpr htail_nn
      rwa [Rat.add_zero] at h0
    exact rat_add_le_add (I.unavail_Lcost_sum_ge ha) hmid
  -- Substitute lower bound into (5) and add `M * u / D`.
  have hstep1 :
      (((I.G - I.M : Nat) : Rat) / 3 + (I.u : Rat) * ((I.a : Rat) / (I.D : Rat))) +
        finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) +
        I.beta * (I.q : Rat) + ((I.H + y : Nat) : Rat) / 3 ≤
      (I.G : Rat) / 3 +
        (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
          ((2 * I.D + I.u + y : Nat) : Rat) := by
    have h1 := (Rat.add_le_add_right (c := I.beta * (I.q : Rat))).mpr hL_ge
    have h2 := (Rat.add_le_add_right (c := ((I.H + y : Nat) : Rat) / 3)).mpr h1
    exact Rat.le_trans h2 h5
  have hstep2 := (Rat.add_le_add_right (c := ((I.M * I.u : Nat) : Rat) / (I.D : Rat))).mpr hstep1
  have herr := I.eq14_err_bound ha hM hy
  have hstep3 :
      (I.G : Rat) / 3 +
        (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
          ((2 * I.D + I.u + y : Nat) : Rat) +
        ((I.M * I.u : Nat) : Rat) / (I.D : Rat) ≤
      (I.G : Rat) / 3 + ((I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3) := by
    rw [Rat.add_assoc ((I.G : Rat) / 3)]
    exact (Rat.add_le_add_left (c := (I.G : Rat) / 3)).mpr herr
  have hcomb := Rat.le_trans hstep2 hstep3
  have hHy : ((I.H + y : Nat) : Rat) / 3 = (I.H : Rat) / 3 + (y : Rat) / 3 := by
    rw [Rat.natCast_add, rat_add_div]
  have hGsplit : (I.G : Rat) / 3 = ((I.G - I.M : Nat) : Rat) / 3 + (I.M : Rat) / 3 := by
    have hnat : I.G = (I.G - I.M) + I.M := by omega
    conv => lhs; rw [hnat]
    rw [Rat.natCast_add, rat_add_div]
  rw [hHy, hGsplit] at hcomb
  -- Cancel `(G - M) / 3 + u * (a / D) + y / 3` from both sides.
  have hreL : ∀ a b c d e f g : Rat,
      (a + b) + c + d + (e + f) + g = (a + b + f) + (c + d + e + g) := by
    intro a b c d e f g
    rw [Rat.add_assoc (a + b) c d, Rat.add_assoc (a + b) (c + d) (e + f),
        Rat.add_assoc (a + b) (c + d + (e + f)) g,
        ← Rat.add_assoc (c + d) e f, Rat.add_assoc (c + d + e) f g,
        Rat.add_comm f g, ← Rat.add_assoc (c + d + e) g f, Rat.add_comm (c + d + e + g) f,
        ← Rat.add_assoc (a + b) f (c + d + e + g)]
  have hreR : ∀ a b c d : Rat,
      (a + c) + (b + d) = (a + b + d) + c := by
    intro a b c d
    rw [Rat.add_assoc a c (b + d), Rat.add_comm c (b + d), ← Rat.add_assoc a (b + d) c,
        ← Rat.add_assoc a b d]
  have hreL' := hreL (((I.G - I.M : Nat) : Rat) / 3) ((I.u : Rat) * ((I.a : Rat) / (I.D : Rat)))
      (finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)))
      (I.beta * (I.q : Rat)) ((I.H : Rat) / 3) ((y : Rat) / 3)
      (((I.M * I.u : Nat) : Rat) / (I.D : Rat))
  have hreR' := hreR (((I.G - I.M : Nat) : Rat) / 3) ((I.u : Rat) * ((I.a : Rat) / (I.D : Rat)))
      ((I.M : Rat) / 3) ((y : Rat) / 3)
  rw [hreL', hreR'] at hcomb
  exact (Rat.add_le_add_left (c := ((I.G - I.M : Nat) : Rat) / 3 +
    (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3)).mp hcomb

private theorem Bcap_div_sub_three_eighths_le (I : ReducedInput) {X : Nat}
    (hX : 2 * I.Bcap ≤ 3 * I.a + 2 * X) :
    (I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8 ≤ (X : Rat) / (I.D : Rat) := by
  have hD_pos : 0 < I.D := I.hD_pos
  have h4a := I.h4a_le_D
  have h8 : 8 * I.Bcap ≤ 3 * I.D + 8 * X := by omega
  have hle : (I.Bcap : Rat) / (I.D : Rat) ≤ (3 : Rat) / 8 + (X : Rat) / (I.D : Rat) := by
    have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
    have h8D_pos : (0 : Rat) < 8 * (I.D : Rat) := Rat.mul_pos (by decide) hD_rpos
    have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
    have h8_ne : (8 : Rat) ≠ 0 := by decide
    apply rat_le_of_mul_le_mul_right h8D_pos
    rw [Rat.add_mul]
    have hl : (I.Bcap : Rat) / (I.D : Rat) * (8 * (I.D : Rat)) = 8 * (I.Bcap : Rat) := by
      rw [Rat.mul_comm 8 (I.D : Rat), ← Rat.mul_assoc, rat_div_mul_cancel hD_ne, Rat.mul_comm]
    have hr1 : (3 : Rat) / 8 * (8 * (I.D : Rat)) = 3 * (I.D : Rat) := by
      rw [← Rat.mul_assoc, rat_div_mul_cancel h8_ne]
    have hr2 : (X : Rat) / (I.D : Rat) * (8 * (I.D : Rat)) = 8 * (X : Rat) := by
      rw [Rat.mul_comm 8 (I.D : Rat), ← Rat.mul_assoc, rat_div_mul_cancel hD_ne, Rat.mul_comm]
    rw [hl, hr1, hr2]
    have hcast : ((8 * I.Bcap : Nat) : Rat) ≤ ((3 * I.D + 8 * X : Nat) : Rat) := rat_natCast_le h8
    simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
  rw [Rat.add_comm ((3 : Rat) / 8)] at hle
  exact rat_sub_le_of_le_add hle

private theorem two_Bcap_bound_case1 (I : ReducedInput) (ha : I.a < 2 * I.t)
    (hge : I.a ≤ 2 * (I.w + I.P)) :
    2 * I.Bcap ≤ 3 * I.a + 2 * (I.q + I.H) := by
  have hB := I.Bcap_le_R_add_q_add_H ha
  have hR : 2 * I.R ≤ 3 * I.a := by unfold R; omega
  omega

private theorem two_Bcap_bound_case23 (I : ReducedInput) (ha : I.a < 2 * I.t)
    (hM : I.M < I.pPos) (hlt : 2 * (I.w + I.P) < I.a) :
    2 * I.Bcap ≤ 3 * I.a + 2 * (2 * I.H + I.q + I.u) := by
  have hpPos_le := I.pPos_le_P
  have hPm := I.P_le_m ha
  have hCw := I.C_ge_w
  have hCH := I.C_add_H_le_t ha
  have ht := I.ht_le
  by_cases hHMg : I.H + I.M ≤ I.g
  · have hins : I.isInsertion = true := by
      unfold isInsertion
      rw [decide_eq_true_eq]
      exact ⟨hlt, hHMg⟩
    have hJ : I.J = max (max (I.G + I.H) (I.g + I.u + I.M)) I.m := by
      unfold J; rw [hins]; rfl
    have h1 : 2 * (I.G + I.H + I.P) ≤ 3 * I.a := by
      dsimp only [G, H, P, m, w] at *
      omega
    have h2 : 2 * (I.g + I.u + I.M + I.P) ≤ 3 * I.a + 2 * I.u := by
      dsimp only [g, H, P, w] at *
      omega
    have h3 : 2 * (I.m + I.P) ≤ 3 * I.a := by
      dsimp only [m, P, w] at *
      omega
    have hJP : 2 * (I.J + I.P) ≤ 3 * I.a + 2 * I.u := by
      rw [hJ]
      omega
    unfold Bcap
    omega
  · have hB := I.Bcap_le_R_add_q_add_H ha
    have h2R : 2 * I.R ≤ 3 * I.a + 2 * I.H := by
      dsimp only [R, g, H, P, w] at *
      omega
    omega

/-- Error budget inequality (eq. (15) of `shifted_guards.md`). -/
theorem eq15 (I : ReducedInput) (ha : I.a < 2 * I.t) (hM : I.M < I.pPos) :
    (I.M : Rat) * max ((I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8) 0
    ≤ I.beta * (I.q : Rat) + (I.H : Rat) / 3
      + ((I.M * I.u : Nat) : Rat) / (I.D : Rat) := by
  have hpPos_le := I.pPos_le_P
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have h4a := I.h4a_le_D
  have hPa := I.P_le_a ha
  have hbq_nn : (0 : Rat) ≤ I.beta * (I.q : Rat) :=
    Rat.mul_nonneg I.beta_nonneg Rat.natCast_nonneg
  have hH3_nn : (0 : Rat) ≤ (I.H : Rat) / 3 :=
    rat_div_nonneg Rat.natCast_nonneg (by decide)
  have hMu_nn : (0 : Rat) ≤ ((I.M * I.u : Nat) : Rat) / (I.D : Rat) :=
    rat_div_nonneg Rat.natCast_nonneg hD_rpos
  by_cases hneg : (I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8 ≤ 0
  · rw [rat_max_eq_right hneg, Rat.mul_zero]
    have h1 := rat_add_le_add (rat_add_le_add hbq_nn hH3_nn) hMu_nn
    simpa [Rat.add_zero] using h1
  · have hpos : (0 : Rat) ≤ (I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8 :=
      Rat.le_of_lt (Rat.not_le.mp hneg)
    rw [rat_max_eq_left hpos]
    have hMD_le_beta : (I.M : Rat) / (I.D : Rat) ≤ I.beta := by
      have h1 : (I.M : Rat) / (I.D : Rat) ≤ (2 * (I.a : Rat)) / (I.D : Rat) := by
        apply rat_div_le_div_of_le_left hD_rpos
        have hcast : (I.M : Rat) ≤ ((2 * I.a : Nat) : Rat) := rat_natCast_le (by omega)
        simpa [Rat.natCast_mul] using hcast
      exact Rat.le_trans h1 I.beta_ge
    have hMq : (I.M : Rat) * ((I.q : Rat) / (I.D : Rat)) ≤ I.beta * (I.q : Rat) := by
      rw [rat_mul_div_assoc, Rat.mul_comm (I.M : Rat) (I.q : Rat), ← rat_mul_div_assoc,
          Rat.mul_comm (I.q : Rat)]
      exact Rat.mul_le_mul_of_nonneg_right hMD_le_beta Rat.natCast_nonneg
    by_cases hge : I.a ≤ 2 * (I.w + I.P)
    · have hB := I.Bcap_div_sub_three_eighths_le (I.two_Bcap_bound_case1 ha hge)
      rw [Rat.natCast_add, rat_add_div] at hB
      have hmul := Rat.mul_le_mul_of_nonneg_left hB (Rat.natCast_nonneg (a := I.M))
      rw [Rat.mul_add] at hmul
      have hMH : (I.M : Rat) * ((I.H : Rat) / (I.D : Rat)) ≤ (I.H : Rat) / 3 := by
        rw [rat_mul_div_assoc, ← Rat.natCast_mul]
        exact rat_frac_le hD_pos (by decide) (by
          have h3M : 3 * I.M ≤ I.D := by omega
          have h1 := Nat.mul_le_mul_right I.H h3M
          have hl : I.M * I.H * 3 = 3 * I.M * I.H := by
            rw [Nat.mul_comm (I.M * I.H) 3, ← Nat.mul_assoc]
          have hr : I.H * I.D = I.D * I.H := Nat.mul_comm I.H I.D
          rw [hl, hr]; exact h1)
      have hsum := rat_add_le_add hMq hMH
      have hfin := Rat.le_trans hmul hsum
      have h0 := (Rat.add_le_add_left (c := I.beta * (I.q : Rat) + (I.H : Rat) / 3)).mpr hMu_nn
      rw [Rat.add_zero] at h0
      exact Rat.le_trans hfin h0
    · have hlt : 2 * (I.w + I.P) < I.a := by omega
      have hB := I.Bcap_div_sub_three_eighths_le (I.two_Bcap_bound_case23 ha hM hlt)
      rw [Rat.natCast_add, Rat.natCast_add, rat_add_div, rat_add_div] at hB
      have hmul := Rat.mul_le_mul_of_nonneg_left hB (Rat.natCast_nonneg (a := I.M))
      rw [Rat.mul_add, Rat.mul_add] at hmul
      have hM2H : (I.M : Rat) * (((2 * I.H : Nat) : Rat) / (I.D : Rat)) ≤ (I.H : Rat) / 3 := by
        rw [rat_mul_div_assoc, ← Rat.natCast_mul]
        exact rat_frac_le (d := 3) hD_pos (by decide) (by
          have h6M : 6 * I.M ≤ I.D := by omega
          have h1 := Nat.mul_le_mul_right I.H h6M
          have hl : I.M * (2 * I.H) * 3 = 6 * I.M * I.H := by
            calc I.M * (2 * I.H) * 3 = ((I.M * 2) * I.H) * 3 := by rw [Nat.mul_assoc I.M 2 I.H]
              _ = 3 * ((2 * I.M) * I.H) := by rw [Nat.mul_comm _ 3, Nat.mul_comm I.M 2]
              _ = (3 * 2) * I.M * I.H := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
              _ = 6 * I.M * I.H := rfl
          have hr : I.H * I.D = I.D * I.H := Nat.mul_comm I.H I.D
          rw [hl, hr]; exact h1)
      have hMu_eq : (I.M : Rat) * ((I.u : Rat) / (I.D : Rat)) =
          ((I.M * I.u : Nat) : Rat) / (I.D : Rat) := by
        rw [rat_mul_div_assoc, ← Rat.natCast_mul]
      rw [hMu_eq] at hmul
      have hre : (I.M : Rat) * (((2 * I.H : Nat) : Rat) / (I.D : Rat)) +
          (I.M : Rat) * ((I.q : Rat) / (I.D : Rat)) + ((I.M * I.u : Nat) : Rat) / (I.D : Rat) ≤
          I.beta * (I.q : Rat) + (I.H : Rat) / 3 + ((I.M * I.u : Nat) : Rat) / (I.D : Rat) := by
        rw [Rat.add_comm ((I.M : Rat) * (((2 * I.H : Nat) : Rat) / (I.D : Rat)))]
        exact (Rat.add_le_add_right (c := ((I.M * I.u : Nat) : Rat) / (I.D : Rat))).mpr
          (rat_add_le_add hMq hM2H)
      exact Rat.le_trans hmul hre

/-! ## Connecting `pathF` and `LcostAt` -/

private theorem pathF_le_LcostAt (I : ReducedInput) {k : Nat} (hk : k < I.a + I.t)
    (hs : I.D ≤ 2 * I.sAt k) :
    pathF (((I.D - I.sAt k : Nat) : Rat) / (I.D : Rat)) ≤ I.LcostAt k := by
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
  have hs_eq : I.sAt k = I.s ⟨k, hk⟩ := by unfold sAt; rw [dite_eq_left hk]
  have hs_le_D : I.sAt k ≤ I.D := by rw [hs_eq]; exact I.hs_le_D ⟨k, hk⟩
  have hL_eq : I.LcostAt k = I.Lcost ⟨k, hk⟩ := by unfold LcostAt; rw [dite_eq_left hk]
  rw [hL_eq]
  let x : Rat := ((I.D - I.sAt k : Nat) : Rat) / (I.D : Rat)
  have hx0 : 0 ≤ x := rat_div_nonneg Rat.natCast_nonneg hD_rpos
  have hx_half : x ≤ (1 : Rat) / 2 :=
    rat_frac_le (a := I.D - I.sAt k) (b := I.D) (c := 1) (d := 2) hD_pos (by decide) (by omega)
  by_cases hded : k < I.dedLen
  · have h32 := I.adjCost_ded_ge_three_halves ⟨k, hk⟩ hded
    have h12 : (1 : Rat) / 2 ≤ I.Lcost ⟨k, hk⟩ := by
      have hsub := rat_sub_le_sub_right h32 1
      rw [rat_three_halves_sub_one] at hsub
      exact Rat.le_trans hsub (I.Lcost_ge_sub_one _)
    have hfx : pathF x ≤ (1 : Rat) / 3 := by
      rw [← pathF_half]
      exact pathF_mono hx0 hx_half rat_half_lt_two
    have h13_12 : (1 : Rat) / 3 ≤ (1 : Rat) / 2 :=
      rat_frac_le (a := 1) (b := 3) (c := 1) (d := 2) (by decide) (by decide) (by decide)
    exact Rat.le_trans hfx (Rat.le_trans h13_12 h12)
  · by_cases hsD : I.sAt k = I.D
    · have hx_zero : x = 0 := by
        show ((I.D - I.sAt k : Nat) : Rat) / (I.D : Rat) = 0
        rw [hsD, Nat.sub_self]
        change (0 : Rat) / (I.D : Rat) = 0
        rw [Rat.div_def, Rat.zero_mul]
      have hf0 : pathF x = 0 := by
        unfold pathF; rw [hx_zero, Rat.div_def, Rat.zero_mul]
      rw [hf0]
      exact I.Lcost_nonneg _
    · have hs_lt : I.s ⟨k, hk⟩ < I.D := by omega
      have hd_eq : I.dVal ⟨k, hk⟩ = I.D + I.sAt k := by
        rw [hs_eq]; exact I.hs_eq_sub_of_lt ⟨k, hk⟩ hs_lt
      have hratio := I.adjCost_ge_ratio ⟨k, hk⟩ (by dsimp only; omega)
      rw [hd_eq] at hratio
      have hDs_pos : (0 : Rat) < ((I.D + I.sAt k : Nat) : Rat) := rat_natCast_pos (by omega)
      have hDs_ne : ((I.D + I.sAt k : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hDs_pos
      have h2x : (2 : Rat) - x = ((I.D + I.sAt k : Nat) : Rat) / (I.D : Rat) := by
        symm
        apply rat_div_eq_of_eq_mul hD_ne
        rw [rat_sub_mul, rat_div_mul_cancel hD_ne]
        have hnat : (I.D + I.sAt k) + (I.D - I.sAt k) = 2 * I.D := by omega
        have hadd : ((I.D + I.sAt k : Nat) : Rat) + ((I.D - I.sAt k : Nat) : Rat) =
            2 * (I.D : Rat) := by
          rw [← Rat.natCast_add, hnat, Rat.natCast_mul]; rfl
        rw [← hadd, rat_add_sub_cancel]
      have hfx_eq : pathF x = (2 * (I.D : Rat)) / ((I.D + I.sAt k : Nat) : Rat) - 1 := by
        unfold pathF
        rw [h2x]
        have hstep1 : x / (((I.D + I.sAt k : Nat) : Rat) / (I.D : Rat)) =
            ((I.D - I.sAt k : Nat) : Rat) / ((I.D + I.sAt k : Nat) : Rat) := by
          have hfrac_ne : ((I.D + I.sAt k : Nat) : Rat) / (I.D : Rat) ≠ 0 :=
            rat_ne_zero_of_pos (Rat.mul_pos hDs_pos (Rat.inv_pos.mpr hD_rpos))
          apply rat_div_eq_of_eq_mul hfrac_ne
          rw [Rat.mul_comm (((I.D - I.sAt k : Nat) : Rat) / ((I.D + I.sAt k : Nat) : Rat)),
              Rat.div_def ((I.D + I.sAt k : Nat) : Rat), Rat.mul_assoc,
              Rat.mul_comm (I.D : Rat)⁻¹, ← Rat.mul_assoc,
              rat_mul_div_cancel hDs_ne, ← Rat.div_def]
        rw [hstep1]
        have h1 : (1 : Rat) = ((I.D + I.sAt k : Nat) : Rat) / ((I.D + I.sAt k : Nat) : Rat) := by
          rw [Rat.div_def, Rat.mul_inv_cancel _ hDs_ne]
        have hadd : ((I.D - I.sAt k : Nat) : Rat) / ((I.D + I.sAt k : Nat) : Rat) + 1 =
            (2 * (I.D : Rat)) / ((I.D + I.sAt k : Nat) : Rat) := by
          conv => lhs; rhs; rw [h1]
          rw [← rat_add_div, ← Rat.natCast_add]
          have hnat : (I.D - I.sAt k) + (I.D + I.sAt k) = 2 * I.D := by omega
          rw [hnat, Rat.natCast_mul]; rfl
        rw [← hadd, rat_add_sub_cancel]
      have hsub := rat_sub_le_sub_right hratio 1
      rw [← hfx_eq] at hsub
      exact Rat.le_trans hsub (I.Lcost_ge_sub_one _)

private theorem LcostAt_pos_of_pairA_pos (I : ReducedInput) (ha : I.a < 2 * I.t)
    {i : Nat} (hi : i < I.pPos) : 0 < I.LcostAt (I.G + 2 * i) := by
  have hpPos_le := I.pPos_le_P
  have hP : 0 < I.P := by omega
  have hA_eq := I.A_eq ha
  have hA_le := I.A_le_at ha
  have hk_at : I.G + 2 * i < I.a + I.t := by omega
  have hs_ge := I.sAt_ge_half_D_after_G ha hP (by omega) hk_at
  have hpos : 0 < I.pairA i := (I.pairA_pos_iff i (by omega)).mpr hi
  unfold pairA at hpos
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have hx_pos : (0 : Rat) < ((I.D - I.sAt (I.G + 2 * i) : Nat) : Rat) / (I.D : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_pos (rat_natCast_pos hpos) (Rat.inv_pos.mpr hD_rpos)
  have hx_le : ((I.D - I.sAt (I.G + 2 * i) : Nat) : Rat) / (I.D : Rat) ≤ (1 : Rat) / 2 :=
    rat_frac_le (a := I.D - I.sAt (I.G + 2 * i)) (b := I.D) (c := 1) (d := 2)
      hD_pos (by decide) (by omega)
  have h2x_pos : (0 : Rat) < 2 - ((I.D - I.sAt (I.G + 2 * i) : Nat) : Rat) / (I.D : Rat) := by
    have h1 := rat_sub_le_sub_left hx_le 2
    have h32 : (0 : Rat) < 2 - (1 : Rat) / 2 := by
      have h := rat_sub_lt_sub_right rat_half_lt_two ((1 : Rat) / 2)
      rwa [rat_sub_self_zero] at h
    exact rat_lt_of_lt_of_le h32 h1
  have hfx_pos : 0 < pathF (((I.D - I.sAt (I.G + 2 * i) : Nat) : Rat) / (I.D : Rat)) := by
    unfold pathF
    rw [Rat.div_def]
    exact Rat.mul_pos hx_pos (Rat.inv_pos.mpr h2x_pos)
  exact rat_lt_of_lt_of_le hfx_pos (I.pathF_le_LcostAt hk_at hs_ge)

private theorem pairChain_range (I : ReducedInput) :
    ∀ (len start : Nat) (top : Rat),
      (I.pairA start : Rat) / (I.D : Rat) ≤ top →
      PairChain top ((I.pairA (start + len) : Rat) / (I.D : Rat))
        ((List.range len).map (fun j =>
          ((I.pairA (start + j) : Rat) / (I.D : Rat),
           (I.pairB (start + j) : Rat) / (I.D : Rat)))) := by
  intro len
  induction len with
  | zero =>
    intro start top htop
    simpa [PairChain] using htop
  | succ len ih =>
    intro start top htop
    have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    refine ⟨htop, ?_, ?_⟩
    · exact rat_div_le_div_of_le_left hD_rpos (rat_natCast_le (I.pairA_ge_pairB start))
    · have hnext : (I.pairA (start + 1) : Rat) / (I.D : Rat) ≤
          (I.pairB start : Rat) / (I.D : Rat) :=
        rat_div_le_div_of_le_left hD_rpos (rat_natCast_le (I.pairB_ge_next_pairA start))
      have hih := ih (start + 1) ((I.pairB start : Rat) / (I.D : Rat)) hnext
      have hidx : start + 1 + len = start + (len + 1) := by omega
      rw [hidx] at hih
      have hmap : (List.range len).map ((fun j =>
            ((I.pairA (start + j) : Rat) / (I.D : Rat),
             (I.pairB (start + j) : Rat) / (I.D : Rat))) ∘ Nat.succ) =
          (List.range len).map (fun j =>
            ((I.pairA (start + 1 + j) : Rat) / (I.D : Rat),
             (I.pairB (start + 1 + j) : Rat) / (I.D : Rat))) := by
        apply List.map_congr_left
        intro j _
        have h1 : start + (j + 1) = start + 1 + j := by omega
        simp only [Function.comp, Nat.succ_eq_add_one, h1]
      rwa [hmap]

private theorem ratListSum_range_fst (I : ReducedInput) (start len : Nat) :
    ratListSum (((List.range len).map (fun j =>
      ((I.pairA (start + j) : Rat) / (I.D : Rat),
       (I.pairB (start + j) : Rat) / (I.D : Rat)))).map Prod.fst) =
    (I.sumPairA start len : Rat) / (I.D : Rat) := by
  induction len with
  | zero =>
    simp [sumPairA, ratListSum, Rat.div_def, Rat.zero_mul]
  | succ len ih =>
    rw [List.range_succ, List.map_append, List.map_append, ratListSum_append, ih, sumPairA_succ,
        Rat.natCast_add, rat_add_div]
    simp [ratListSum, Rat.add_zero]

private theorem ratListSum_range_charge_le (I : ReducedInput) (ha : I.a < 2 * I.t)
    (hP : 0 < I.P) (start len : Nat) (hbound : start + len ≤ I.P) :
    ratListSum (((List.range len).map (fun j =>
      ((I.pairA (start + j) : Rat) / (I.D : Rat),
       (I.pairB (start + j) : Rat) / (I.D : Rat)))).map (fun q => pathF q.1 + pathF q.2)) ≤
    finSum (fun i : Fin (2 * len) => I.LcostAt (I.G + 2 * start + i.val)) := by
  have hA_eq := I.A_eq ha
  have hA_le := I.A_le_at ha
  induction len with
  | zero =>
    simp [ratListSum, finSum]
  | succ len ih =>
    have hih := ih (by omega)
    rw [List.range_succ, List.map_append, List.map_append, ratListSum_append]
    simp only [List.map_cons, List.map_nil, ratListSum, Rat.add_zero]
    have hsp := finSum_split (by omega : 2 * len ≤ 2 * (len + 1))
      (fun i : Fin (2 * (len + 1)) => I.LcostAt (I.G + 2 * start + i.val))
    rw [hsp]
    have hlast : pathF ((I.pairA (start + len) : Rat) / (I.D : Rat)) +
        pathF ((I.pairB (start + len) : Rat) / (I.D : Rat)) ≤
        finSum (fun i : Fin (2 * (len + 1) - 2 * len) =>
          I.LcostAt (I.G + 2 * start + (2 * len + i.val))) := by
      have hlen2 : 2 * (len + 1) - 2 * len = 2 := by omega
      have hcongr : finSum (fun i : Fin (2 * (len + 1) - 2 * len) =>
            I.LcostAt (I.G + 2 * start + (2 * len + i.val))) =
          finSum (fun i : Fin 2 => I.LcostAt (I.G + 2 * start + (2 * len + i.val))) :=
        finSum_congr_len hlen2 (fun _ => rfl)
      rw [hcongr]
      have htwo : finSum (fun i : Fin 2 => I.LcostAt (I.G + 2 * start + (2 * len + i.val))) =
          I.LcostAt (I.G + 2 * (start + len)) + I.LcostAt (I.G + 2 * (start + len) + 1) := by
        have hsp2 := finSum_split (by omega : 1 ≤ 2)
          (fun i : Fin 2 => I.LcostAt (I.G + 2 * start + (2 * len + i.val)))
        rw [hsp2, finSum_one, finSum_one]
        have heq1 : I.G + 2 * start + (2 * len + 0) = I.G + 2 * (start + len) := by omega
        have heq2 : I.G + 2 * start + (2 * len + (1 + 0)) = I.G + 2 * (start + len) + 1 := by omega
        dsimp only
        rw [heq1, heq2]
      rw [htwo]
      have hk1 : I.G + 2 * (start + len) < I.a + I.t := by omega
      have hk2 : I.G + 2 * (start + len) + 1 < I.a + I.t := by omega
      have hs1 := I.sAt_ge_half_D_after_G ha hP (by omega) hk1
      have hs2 := I.sAt_ge_half_D_after_G ha hP (by omega) hk2
      exact rat_add_le_add (I.pathF_le_LcostAt hk1 hs1) (I.pathF_le_LcostAt hk2 hs2)
    exact rat_add_le_add hih hlast

/-! ## Case 1: `pPos ≤ M` -/

private def pathPlanOfMGe (I : ReducedInput) (hle : I.pPos ≤ I.M) : PathPlan I where
  paths := (List.range I.pPos).map (fun k =>
    { guardIdx := k, isSpecial := true, startPair := k, len := 1 })
  len_le_L := by
    rw [List.length_map, List.length_range]
    have hp := I.pPos_le_P
    unfold L
    omega
  guardIdx_eq k hk := by
    simp
  len_pos p hp := by
    rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
    exact Nat.zero_lt_one
  special_len_one p hp _ := by
    rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
    rfl
  start_zero h := by
    simp
  contiguous k hk := by
    simp
  covers_all := by
    by_cases hp0 : I.pPos = 0
    · left; simp [hp0]
    · right
      refine ⟨by simp; omega, ?_⟩
      simp
      omega
  ordinary_cap p hp hord := by
    rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
    simp at hord
  all_special_of_M_ge _ p hp := by
    rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
    rfl

/-! ## Case 2: `M < pPos` (greedy construction & sufficiency) -/

private def greedyLen (I : ReducedInput) (cap cur : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
    if I.sumPairA cur (rem + 1) + I.Bcap ≤ cap then
      rem + 1
    else
      greedyLen I cap cur rem

private theorem greedyLen_le (I : ReducedInput) (cap cur : Nat) :
    ∀ rem, greedyLen I cap cur rem ≤ rem
  | 0 => Nat.le_refl 0
  | rem + 1 => by
    unfold greedyLen
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (greedyLen_le I cap cur rem) (Nat.le_succ rem)

private theorem greedyLen_pos_spec (I : ReducedInput) (cap cur : Nat) :
    ∀ rem, 0 < greedyLen I cap cur rem →
      I.sumPairA cur (greedyLen I cap cur rem) + I.Bcap ≤ cap
  | 0, h => by simp [greedyLen] at h
  | rem + 1, h => by
    unfold greedyLen at h ⊢
    by_cases hc : I.sumPairA cur (rem + 1) + I.Bcap ≤ cap
    · rw [ite_eq_left hc]; exact hc
    · rw [ite_eq_right hc] at h ⊢
      exact greedyLen_pos_spec I cap cur rem h

private theorem greedyLen_maximal (I : ReducedInput) (cap cur : Nat) :
    ∀ rem k, greedyLen I cap cur rem < k → k ≤ rem →
      cap < I.sumPairA cur k + I.Bcap
  | 0, k, _, hk => by omega
  | rem + 1, k, hlt, hk => by
    unfold greedyLen at hlt
    by_cases hc : I.sumPairA cur (rem + 1) + I.Bcap ≤ cap
    · rw [ite_eq_left hc] at hlt; omega
    · rw [ite_eq_right hc] at hlt
      by_cases heq : k = rem + 1
      · subst heq; omega
      · exact greedyLen_maximal I cap cur rem k hlt (by omega)

private def greedyStep (I : ReducedInput) (gIdx cur : Nat) : GuardPath × Nat :=
  let cap := I.sAt (I.G - I.M + gIdx)
  let fit := greedyLen I cap cur (I.pPos - cur)
  if 0 < fit then
    ({ guardIdx := gIdx, isSpecial := false, startPair := cur, len := fit }, cur + fit)
  else
    ({ guardIdx := gIdx, isSpecial := true, startPair := cur, len := 1 }, cur + 1)

private def greedyRun (I : ReducedInput) : Nat → List GuardPath × Nat
  | 0 => ([], 0)
  | k + 1 =>
    let res := greedyRun I k
    if res.2 < I.pPos then
      let step := greedyStep I k res.2
      (res.1 ++ [step.1], step.2)
    else
      res

private structure GreedyInv (I : ReducedInput) (k : Nat) (ps : List GuardPath) (cur : Nat) : Prop where
  cur_le : cur ≤ I.pPos
  len_le : ps.length ≤ k
  len_eq_of_lt : cur < I.pPos → ps.length = k
  guardIdx_eq : ∀ j (hj : j < ps.length), (ps[j]'hj).guardIdx = j
  len_pos : ∀ p ∈ ps, 0 < p.len
  special_len_one : ∀ p ∈ ps, p.isSpecial = true → p.len = 1
  start_zero : ∀ h : 0 < ps.length, (ps[0]'h).startPair = 0
  contiguous : ∀ j (hj : j + 1 < ps.length),
    (ps[j]'(by omega)).startPair + (ps[j]'(by omega)).len = (ps[j + 1]'hj).startPair
  end_eq : (ps = [] ∧ cur = 0) ∨
    (∃ h : 0 < ps.length,
      (ps[ps.length - 1]'(by omega)).startPair +
      (ps[ps.length - 1]'(by omega)).len = cur)
  ordinary_cap : ∀ p ∈ ps, p.isSpecial = false →
    I.sumPairA p.startPair p.len + I.Bcap ≤ I.sAt (I.G - I.M + p.guardIdx)

private theorem greedyStep_props (I : ReducedInput) (gIdx cur : Nat) (hcur : cur < I.pPos) :
    let step := greedyStep I gIdx cur
    step.1.guardIdx = gIdx ∧
    step.1.startPair = cur ∧
    0 < step.1.len ∧
    step.2 = cur + step.1.len ∧
    step.2 ≤ I.pPos ∧
    (step.1.isSpecial = true → step.1.len = 1) ∧
    (step.1.isSpecial = false →
      I.sumPairA step.1.startPair step.1.len + I.Bcap ≤ I.sAt (I.G - I.M + gIdx)) ∧
    (step.2 < I.pPos →
      I.sAt (I.G - I.M + gIdx) <
        I.sumPairA step.1.startPair step.1.len + I.pairA step.2 + I.Bcap) := by
  dsimp only [greedyStep]
  have hfit_le : greedyLen I (I.sAt (I.G - I.M + gIdx)) cur (I.pPos - cur) ≤ I.pPos - cur :=
    greedyLen_le I (I.sAt (I.G - I.M + gIdx)) cur (I.pPos - cur)
  by_cases hpos : 0 < greedyLen I (I.sAt (I.G - I.M + gIdx)) cur (I.pPos - cur)
  · rw [ite_eq_left hpos]
    dsimp only
    refine ⟨rfl, rfl, hpos, rfl, by omega, fun h => absurd h (by decide), ?_, ?_⟩
    · intro _
      exact greedyLen_pos_spec I (I.sAt (I.G - I.M + gIdx)) cur (I.pPos - cur) hpos
    · intro hlt
      have hmax := greedyLen_maximal I (I.sAt (I.G - I.M + gIdx)) cur (I.pPos - cur)
        (greedyLen I (I.sAt (I.G - I.M + gIdx)) cur (I.pPos - cur) + 1) (by omega) (by omega)
      rwa [I.sumPairA_succ cur _] at hmax
  · rw [ite_eq_right hpos]
    dsimp only
    refine ⟨rfl, rfl, Nat.zero_lt_one, rfl, by omega, fun _ => rfl,
      fun h => absurd h (by decide), ?_⟩
    intro _
    have hmax := greedyLen_maximal I (I.sAt (I.G - I.M + gIdx)) cur (I.pPos - cur) 1
      (by omega) (by omega)
    omega

private theorem greedyRun_inv (I : ReducedInput) :
    ∀ k, GreedyInv I k (greedyRun I k).1 (greedyRun I k).2
  | 0 =>
    { cur_le := Nat.zero_le _
      len_le := Nat.le_refl 0
      len_eq_of_lt := fun _ => rfl
      guardIdx_eq := fun _ hj => by simp [greedyRun] at hj
      len_pos := fun _ hp => by simp [greedyRun] at hp
      special_len_one := fun _ hp => by simp [greedyRun] at hp
      start_zero := fun h => by simp [greedyRun] at h
      contiguous := fun _ hj => by simp [greedyRun] at hj
      end_eq := Or.inl ⟨rfl, rfl⟩
      ordinary_cap := fun _ hp => by simp [greedyRun] at hp }
  | k + 1 => by
    have ih := greedyRun_inv I k
    dsimp only [greedyRun]
    by_cases hcur : (greedyRun I k).2 < I.pPos
    · rw [ite_eq_left hcur]
      have hlen_k : (greedyRun I k).1.length = k := ih.len_eq_of_lt hcur
      have hsp := greedyStep_props I k (greedyRun I k).2 hcur
      dsimp only at hsp ⊢
      refine
        { cur_le := hsp.2.2.2.2.1
          len_le := by rw [List.length_append]; simp; omega
          len_eq_of_lt := fun _ => by rw [List.length_append]; simp; omega
          guardIdx_eq := fun j hj => by
            rw [List.length_append] at hj; simp at hj
            by_cases hjk : j < (greedyRun I k).1.length
            · rw [List.getElem_append_left hjk]
              exact ih.guardIdx_eq j hjk
            · have heq : j = (greedyRun I k).1.length := by omega
              subst heq
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp [Nat.sub_self, hsp.1, hlen_k]
          len_pos := fun p hp => by
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact ih.len_pos p hp1
            · simp at hp2; subst hp2; exact hsp.2.2.1
          special_len_one := fun p hp hspec => by
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact ih.special_len_one p hp1 hspec
            · simp at hp2; subst hp2; exact hsp.2.2.2.2.2.1 hspec
          start_zero := fun h => by
            by_cases h0 : 0 < (greedyRun I k).1.length
            · rw [List.getElem_append_left h0]
              exact ih.start_zero h0
            · have hnil : (greedyRun I k).1 = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hcur0 : (greedyRun I k).2 = 0 := by
                rcases ih.end_eq with ⟨_, hc⟩ | ⟨hpos, _⟩
                · exact hc
                · omega
              have hget : ((greedyRun I k).1 ++ [(greedyStep I k (greedyRun I k).2).1])[0]'h =
                  (greedyStep I k (greedyRun I k).2).1 := by
                simp [hnil]
              rw [hget, hsp.2.1, hcur0]
          contiguous := fun j hj => by
            rw [List.length_append] at hj; simp at hj
            by_cases hj1 : j + 1 < (greedyRun I k).1.length
            · rw [List.getElem_append_left (by omega : j < (greedyRun I k).1.length),
                  List.getElem_append_left hj1]
              exact ih.contiguous j hj1
            · have hj_lt : j < (greedyRun I k).1.length := by omega
              rw [List.getElem_append_left hj_lt,
                  List.getElem_append_right (by omega : (greedyRun I k).1.length ≤ j + 1)]
              have hsub : j + 1 - (greedyRun I k).1.length = 0 := by omega
              simp only [hsub, List.getElem_cons_zero]
              rcases ih.end_eq with ⟨hnil, _⟩ | ⟨_, hend⟩
              · rw [hnil] at hj_lt; simp at hj_lt
              · have hjeq : j = (greedyRun I k).1.length - 1 := by omega
                subst hjeq
                rw [hend, hsp.2.1]
          end_eq := Or.inr ⟨by rw [List.length_append]; simp, by
            have hidx : ((greedyRun I k).1 ++ [(greedyStep I k (greedyRun I k).2).1]).length - 1 =
                (greedyRun I k).1.length := by
              rw [List.length_append]; simp
            have hget : ((greedyRun I k).1 ++ [(greedyStep I k (greedyRun I k).2).1])[
                ((greedyRun I k).1 ++ [(greedyStep I k (greedyRun I k).2).1]).length - 1]'(by
                rw [List.length_append]; simp) = (greedyStep I k (greedyRun I k).2).1 := by
              rw [List.getElem_append_right (by omega)]
              simp
            rw [hget, hsp.2.1, ← hsp.2.2.2.1]⟩
          ordinary_cap := fun p hp hord => by
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact ih.ordinary_cap p hp1 hord
            · simp at hp2; subst hp2
              rw [hsp.1]
              exact hsp.2.2.2.2.2.2.1 hord }
    · rw [ite_eq_right hcur]
      exact
        { cur_le := ih.cur_le
          len_le := Nat.le_trans ih.len_le (Nat.le_succ k)
          len_eq_of_lt := fun hlt => absurd hlt hcur
          guardIdx_eq := ih.guardIdx_eq
          len_pos := ih.len_pos
          special_len_one := ih.special_len_one
          start_zero := ih.start_zero
          contiguous := ih.contiguous
          end_eq := ih.end_eq
          ordinary_cap := ih.ordinary_cap }

private theorem greedyRun_cur_mono (I : ReducedInput) :
    ∀ k, (greedyRun I k).2 ≤ (greedyRun I (k + 1)).2 := by
  intro k
  dsimp only [greedyRun]
  by_cases hcur : (greedyRun I k).2 < I.pPos
  · rw [ite_eq_left hcur]
    have hsp := greedyStep_props I k (greedyRun I k).2 hcur
    omega
  · rw [ite_eq_right hcur]
    exact Nat.le_refl _

private theorem greedyStep_charge_ge (I : ReducedInput) (ha : I.a < 2 * I.t)
    (hM : I.M < I.pPos) {k cur : Nat} (hk : k < I.M)
    (hcur : cur < I.pPos) (hnext : (greedyStep I k cur).2 < I.pPos) :
    (1 : Rat) / 3 - max ((I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8) 0 ≤
      I.LcostAt (I.G - I.M + k) +
      finSum (fun i : Fin (2 * (greedyStep I k cur).1.len) =>
        I.LcostAt (I.G + 2 * cur + i.val)) := by
  have hpPos_le := I.pPos_le_P
  have hP : 0 < I.P := by omega
  have hMG := I.M_le_G
  have hA_eq := I.A_eq ha
  have hA_le := I.A_le_at ha
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have hsp := greedyStep_props I k cur hcur
  dsimp only at hsp
  have hlen_pos : 0 < (greedyStep I k cur).1.len := hsp.2.2.1
  have hstart_eq : (greedyStep I k cur).1.startPair = cur := hsp.2.1
  have hsnd_eq : (greedyStep I k cur).2 = cur + (greedyStep I k cur).1.len := hsp.2.2.2.1
  let eps : Rat := max ((I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8) 0
  let l : Rat := ((I.D - I.sAt (I.G - I.M + k) : Nat) : Rat) / (I.D : Rat)
  let aStar : Rat := (I.pairA (cur + (greedyStep I k cur).1.len) : Rat) / (I.D : Rat)
  let pairs : List (Rat × Rat) := (List.range (greedyStep I k cur).1.len).map (fun j =>
    ((I.pairA (cur + j) : Rat) / (I.D : Rat),
     (I.pairB (cur + j) : Rat) / (I.D : Rat)))
  have hg_lt_G : I.G - I.M + k < I.G := by omega
  have hg_lt_at : I.G - I.M + k < I.a + I.t := by omega
  have hs_ge : I.D ≤ 2 * I.sAt (I.G - I.M + k) :=
    (I.avail_guard_iff (I.G - I.M + k) hg_lt_G).mpr (by omega)
  have hs_le_D : I.sAt (I.G - I.M + k) ≤ I.D := by
    unfold sAt; rw [dite_eq_left hg_lt_at]; exact I.hs_le_D _
  have hl0 : 0 ≤ l := rat_div_nonneg Rat.natCast_nonneg hD_rpos
  have hl_half : l ≤ (1 : Rat) / 2 :=
    rat_frac_le (a := I.D - I.sAt (I.G - I.M + k)) (b := I.D) (c := 1) (d := 2)
      hD_pos (by decide) (by omega)
  have heps : 0 ≤ eps := rat_le_max_right _ _
  have hcur_next : cur + (greedyStep I k cur).1.len < I.pPos := by rw [← hsnd_eq]; exact hnext
  have haStar_pos : 0 < aStar := by
    have hpos : 0 < I.pairA (cur + (greedyStep I k cur).1.len) :=
      (I.pairA_pos_iff (cur + (greedyStep I k cur).1.len) (by omega)).mpr hcur_next
    change 0 < (I.pairA (cur + (greedyStep I k cur).1.len) : Rat) / (I.D : Rat)
    rw [Rat.div_def]
    exact Rat.mul_pos (rat_natCast_pos hpos) (Rat.inv_pos.mpr hD_rpos)
  have hne : pairs ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [pairs, List.length_map, List.length_range, List.length_nil] at hlen
    omega
  have htop : (I.pairA cur : Rat) / (I.D : Rat) ≤ l := by
    apply rat_div_le_div_of_le_left hD_rpos
    apply rat_natCast_le
    unfold pairA
    have := I.sAt_sorted (by omega : I.G - I.M + k ≤ I.G + 2 * cur)
    omega
  have hchain : PairChain l aStar pairs := I.pairChain_range (greedyStep I k cur).1.len cur l htop
  have hsum : (5 : Rat) / 8 - eps < l + ratListSum (pairs.map Prod.fst) + aStar := by
    have hfail := hsp.2.2.2.2.2.2.2 hnext
    rw [hstart_eq, hsnd_eq] at hfail
    have hD_lt : I.D <
        (I.D - I.sAt (I.G - I.M + k)) + I.sumPairA cur (greedyStep I k cur).1.len +
        I.pairA (cur + (greedyStep I k cur).1.len) + I.Bcap := by omega
    have hrat_lt : (I.D : Rat) <
        (((I.D - I.sAt (I.G - I.M + k) : Nat) + I.sumPairA cur (greedyStep I k cur).1.len +
          I.pairA (cur + (greedyStep I k cur).1.len) + I.Bcap : Nat) : Rat) := rat_natCast_lt hD_lt
    have hdiv_lt := Rat.mul_lt_mul_of_pos_right hrat_lt (Rat.inv_pos.mpr hD_rpos)
    have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
    rw [Rat.mul_inv_cancel _ hD_ne, ← Rat.div_def,
        Rat.natCast_add, Rat.natCast_add, Rat.natCast_add,
        rat_add_div, rat_add_div, rat_add_div] at hdiv_lt
    have hfst := I.ratListSum_range_fst cur (greedyStep I k cur).1.len
    rw [← hfst] at hdiv_lt
    have h1sub : 1 - (I.Bcap : Rat) / (I.D : Rat) <
        l + ratListSum (pairs.map Prod.fst) + aStar :=
      rat_sub_lt_of_lt_add hdiv_lt
    exact rat_lt_of_le_of_lt (rat_five_eighths_sub_max_le ((I.Bcap : Rat) / (I.D : Rat))) h1sub
  have hcp := closed_path_charge_ge hl0 hl_half heps haStar_pos hne hchain hsum
  have hguard := I.pathF_le_LcostAt hg_lt_at hs_ge
  have hpairs := I.ratListSum_range_charge_le ha hP cur (greedyStep I k cur).1.len (by omega)
  exact Rat.le_trans hcp (rat_add_le_add hguard hpairs)

private theorem greedyRun_charge_ge (I : ReducedInput) (ha : I.a < 2 * I.t)
    (hM : I.M < I.pPos) :
    ∀ k, k ≤ I.M → (greedyRun I k).2 < I.pPos →
      (k : Rat) * ((1 : Rat) / 3 - max ((I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8) 0) ≤
        finSum (fun j : Fin k => I.LcostAt (I.G - I.M + j.val)) +
        finSum (fun i : Fin (2 * (greedyRun I k).2) => I.LcostAt (I.G + i.val)) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp [greedyRun, finSum, Rat.zero_mul, Rat.add_zero]
  | succ k ih =>
    intro hk hnext
    have hprev : (greedyRun I k).2 < I.pPos :=
      Nat.lt_of_le_of_lt (I.greedyRun_cur_mono k) hnext
    have hih := ih (by omega) hprev
    have hstep_eq : (greedyRun I (k + 1)).2 = (greedyStep I k (greedyRun I k).2).2 := by
      dsimp only [greedyRun]; rw [ite_eq_left hprev]
    have hnext' : (greedyStep I k (greedyRun I k).2).2 < I.pPos := by rwa [← hstep_eq]
    have hsp := greedyStep_props I k (greedyRun I k).2 hprev
    have hcur_eq : (greedyRun I (k + 1)).2 =
        (greedyRun I k).2 + (greedyStep I k (greedyRun I k).2).1.len := by
      rw [hstep_eq, hsp.2.2.2.1]
    have hch := I.greedyStep_charge_ge ha hM (by omega : k < I.M) hprev hnext'
    -- Split both `finSum`s at `k` and `2 * cur`.
    have hsp1 := finSum_split (by omega : k ≤ k + 1)
      (fun j : Fin (k + 1) => I.LcostAt (I.G - I.M + j.val))
    have hlast1 : finSum (fun j : Fin (k + 1 - k) => I.LcostAt (I.G - I.M + (k + j.val))) =
        I.LcostAt (I.G - I.M + k) := by
      have hc : finSum (fun j : Fin (k + 1 - k) => I.LcostAt (I.G - I.M + (k + j.val))) =
          finSum (fun j : Fin 1 => I.LcostAt (I.G - I.M + (k + j.val))) :=
        finSum_congr_len (by omega) (fun _ => rfl)
      rw [hc, finSum_one]
      simp
    have hsp2 : finSum (fun i : Fin (2 * (greedyRun I (k + 1)).2) => I.LcostAt (I.G + i.val)) =
        finSum (fun i : Fin (2 * (greedyRun I k).2) => I.LcostAt (I.G + i.val)) +
        finSum (fun i : Fin (2 * (greedyStep I k (greedyRun I k).2).1.len) =>
          I.LcostAt (I.G + 2 * (greedyRun I k).2 + i.val)) := by
      have hc1 : finSum (fun i : Fin (2 * (greedyRun I (k + 1)).2) => I.LcostAt (I.G + i.val)) =
          finSum (fun i : Fin (2 * (greedyRun I k).2 +
            2 * (greedyStep I k (greedyRun I k).2).1.len) => I.LcostAt (I.G + i.val)) :=
        finSum_congr_len (by omega) (fun _ => rfl)
      rw [hc1]
      have hsp' := finSum_split (by omega :
          2 * (greedyRun I k).2 ≤
          2 * (greedyRun I k).2 + 2 * (greedyStep I k (greedyRun I k).2).1.len)
        (fun i : Fin (2 * (greedyRun I k).2 + 2 * (greedyStep I k (greedyRun I k).2).1.len) =>
          I.LcostAt (I.G + i.val))
      rw [hsp']
      congr 1
      apply finSum_congr_len (by omega)
      intro i
      dsimp only
      congr 1; omega
    rw [hsp1, hlast1, hsp2]
    have hadd := rat_add_le_add hih hch
    have hreL : ((k + 1 : Nat) : Rat) *
        ((1 : Rat) / 3 - max ((I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8) 0) =
        (k : Rat) * ((1 : Rat) / 3 - max ((I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8) 0) +
        ((1 : Rat) / 3 - max ((I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8) 0) := by
      rw [Rat.natCast_add, Rat.add_mul]
      change (k : Rat) * _ + (1 : Rat) * _ = _
      rw [Rat.one_mul]
    have hreR : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Rat.add_assoc a b (c + d), ← Rat.add_assoc b c d, Rat.add_comm b c,
          Rat.add_assoc c b d, ← Rat.add_assoc a c (b + d)]
    rw [hreL, ← hreR]
    exact hadd

private theorem greedyRun_covers_all (I : ReducedInput) (ha : I.a < 2 * I.t)
    (hM : I.M < I.pPos) : (greedyRun I I.M).2 = I.pPos := by
  have hinv := greedyRun_inv I I.M
  have hcur_le := hinv.cur_le
  by_cases hcur_lt : (greedyRun I I.M).2 < I.pPos
  · exfalso
    have hpPos_le := I.pPos_le_P
    have hMG := I.M_le_G
    let cur := (greedyRun I I.M).2
    let eps : Rat := max ((I.Bcap : Rat) / (I.D : Rat) - (3 : Rat) / 8) 0
    have hge := I.greedyRun_charge_ge ha hM I.M (Nat.le_refl I.M) hcur_lt
    -- Split `finSum (Fin (M + 2P))` into `Fin M`, `Fin (2 * cur)`, and waiting positive pair + tail.
    have hsp1 := finSum_split (by omega : I.M ≤ I.M + 2 * I.P)
      (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val))
    have htail1 : finSum (fun k : Fin (I.M + 2 * I.P - I.M) =>
        I.LcostAt (I.G - I.M + (I.M + k.val))) =
        finSum (fun i : Fin (2 * I.P) => I.LcostAt (I.G + i.val)) := by
      apply finSum_congr_len (by omega)
      intro i; dsimp only; congr 1; omega
    have hsp2 := finSum_split (by omega : 2 * cur ≤ 2 * I.P)
      (fun i : Fin (2 * I.P) => I.LcostAt (I.G + i.val))
    have hsp3 := finSum_split (by omega : 1 ≤ 2 * I.P - 2 * cur)
      (fun i : Fin (2 * I.P - 2 * cur) => I.LcostAt (I.G + (2 * cur + i.val)))
    have hwait_pos : 0 < I.LcostAt (I.G + 2 * cur) := I.LcostAt_pos_of_pairA_pos ha hcur_lt
    have hwait_le : I.LcostAt (I.G + 2 * cur) ≤
        finSum (fun i : Fin (2 * I.P - 2 * cur) => I.LcostAt (I.G + (2 * cur + i.val))) := by
      rw [hsp3]
      have h1 : finSum (fun i : Fin 1 => I.LcostAt (I.G + (2 * cur + i.val))) =
          I.LcostAt (I.G + 2 * cur) := by
        rw [finSum_one]
        simp
      rw [h1]
      have hnn : 0 ≤ finSum (fun i : Fin (2 * I.P - 2 * cur - 1) =>
          I.LcostAt (I.G + (2 * cur + (1 + i.val)))) :=
        finSum_nonneg (fun _ => I.LcostAt_nonneg _)
      have h0 := (Rat.add_le_add_left (c := I.LcostAt (I.G + 2 * cur))).mpr hnn
      rwa [Rat.add_zero] at h0
    have hstrict :
        (I.M : Rat) * ((1 : Rat) / 3 - eps) <
        finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) := by
      rw [hsp1, htail1, hsp2, ← Rat.add_assoc]
      have hlt1 : finSum (fun j : Fin I.M => I.LcostAt (I.G - I.M + j.val)) +
          finSum (fun i : Fin (2 * cur) => I.LcostAt (I.G + i.val)) <
          finSum (fun j : Fin I.M => I.LcostAt (I.G - I.M + j.val)) +
          finSum (fun i : Fin (2 * cur) => I.LcostAt (I.G + i.val)) +
          I.LcostAt (I.G + 2 * cur) := by
        have h0 := (Rat.add_lt_add_left (c := finSum (fun j : Fin I.M => I.LcostAt (I.G - I.M + j.val)) +
          finSum (fun i : Fin (2 * cur) => I.LcostAt (I.G + i.val)))).mpr hwait_pos
        rwa [Rat.add_zero] at h0
      have hle2 := (Rat.add_le_add_left (c := finSum (fun j : Fin I.M => I.LcostAt (I.G - I.M + j.val)) +
        finSum (fun i : Fin (2 * cur) => I.LcostAt (I.G + i.val)))).mpr hwait_le
      exact rat_lt_of_le_of_lt hge (rat_lt_of_lt_of_le hlt1 hle2)
    -- Compare with eq. (14) and eq. (15).
    have h14 := I.eq14 ha hM
    have h15 := I.eq15 ha hM
    have hupper : finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) ≤
        (I.M : Rat) * ((1 : Rat) / 3 - eps) := by
      have h1 : finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) +
          (I.M : Rat) * eps ≤ (I.M : Rat) / 3 := by
        have hstep := (Rat.add_le_add_left (c :=
          finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)))).mpr h15
        have hre : finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) +
            (I.beta * (I.q : Rat) + (I.H : Rat) / 3 + ((I.M * I.u : Nat) : Rat) / (I.D : Rat)) =
            finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) +
            I.beta * (I.q : Rat) + (I.H : Rat) / 3 + ((I.M * I.u : Nat) : Rat) / (I.D : Rat) := by
          rw [← Rat.add_assoc, ← Rat.add_assoc]
        rw [hre] at hstep
        exact Rat.le_trans hstep h14
      have h2 : finSum (fun k : Fin (I.M + 2 * I.P) => I.LcostAt (I.G - I.M + k.val)) ≤
          (I.M : Rat) / 3 - (I.M : Rat) * eps := by
        have hsub := rat_sub_le_sub_right h1 ((I.M : Rat) * eps)
        rwa [rat_add_sub_cancel] at hsub
      have hdist : (I.M : Rat) / 3 - (I.M : Rat) * eps = (I.M : Rat) * ((1 : Rat) / 3 - eps) := by
        rw [rat_mul_sub, rat_mul_div_assoc, Rat.mul_one]
      rwa [hdist] at h2
    exact Rat.not_le.mpr hstrict hupper
  · omega

private def pathPlanOfMLt (I : ReducedInput) (ha : I.a < 2 * I.t)
    (hM : I.M < I.pPos) : PathPlan I :=
  let res := greedyRun I I.M
  have hinv : GreedyInv I I.M res.1 res.2 := greedyRun_inv I I.M
  have hcov : res.2 = I.pPos := I.greedyRun_covers_all ha hM
  have hpPos_le := I.pPos_le_P
  { paths := res.1
    len_le_L := by
      have hlen := hinv.len_le
      unfold L; omega
    guardIdx_eq := hinv.guardIdx_eq
    len_pos := hinv.len_pos
    special_len_one := hinv.special_len_one
    start_zero := hinv.start_zero
    contiguous := hinv.contiguous
    covers_all := by
      rcases hinv.end_eq with ⟨hnil, h0⟩ | ⟨hpos, hend⟩
      · omega
      · exact Or.inr ⟨hpos, by rw [hend, hcov]⟩
    ordinary_cap := hinv.ordinary_cap
    all_special_of_M_ge := fun hle => by omega }

/-- Every `ReducedInput` with `a < 2t` admits a `PathPlan` (`shifted_guards.md`, Section 6). -/
theorem exists_pathPlan (I : ReducedInput) (ha : I.a < 2 * I.t) :
    Nonempty (PathPlan I) := by
  by_cases hle : I.pPos ≤ I.M
  · exact ⟨I.pathPlanOfMGe hle⟩
  · exact ⟨I.pathPlanOfMLt ha (by omega)⟩

end ReducedInput

end Pinwheel.ThreeVisits.ShiftedGuards
