import Pinwheel.ThreeVisits.ShiftedGuards.Roles

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Margins for positive pairs and crossings (`shifted_guards.md`, Section 4)

Proves eq. (7) for every positive pair `i < P` (`margin_eq7_pair`) and for the crossing
prefix when `H > 0` (`margin_eq7_cross_head`, `margin_eq7_crossB`), via a unified
derivation of eqs. (8)–(9) from the master inequality (eq. (5)).
-/

/-! ## Private `Rat` algebra helpers -/

private theorem rat_sub_self_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem rat_sub_self_zero (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_le_sub_of_add_le {a b c : Rat} (h : a + c ≤ b) : a ≤ b - c := by
  have h1 := rat_sub_le_sub_right h c
  rwa [rat_sub_self_cancel] at h1

private theorem rat_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - c ≤ b := by
  have h1 := rat_sub_le_sub_right h c
  rwa [rat_sub_self_cancel] at h1

private theorem rat_mul_nat_eq (a b c : Nat) (h : a * b = c) :
    (a : Rat) * (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_mul, h]

private theorem rat_add_nat_eq (a b c : Nat) (h : a + b = c) :
    (a : Rat) + (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_add, h]

private theorem rat_three_halves_sub_one : (3 : Rat) / 2 - 1 = (1 : Rat) / 2 := by
  have h2_ne : (2 : Rat) ≠ 0 := by decide
  have h22 : (2 : Rat) / 2 = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ h2_ne]
  have hadd : (1 : Rat) / 2 + 1 = (3 : Rat) / 2 := by
    calc (1 : Rat) / 2 + 1 = (1 : Rat) / 2 + (2 : Rat) / 2 := by rw [h22]
      _ = ((1 : Rat) + 2) / 2 := (rat_add_div 1 2 2).symm
      _ = (3 : Rat) / 2 := by congr 1; exact rat_add_nat_eq 1 2 3 (by omega)
  rw [← hadd, rat_sub_self_cancel]

private theorem rat_one_le_three_mul_half : (1 : Rat) ≤ 3 * ((1 : Rat) / 2) := by
  have h2_pos : (0 : Rat) < 2 := by decide
  have h2_ne : (2 : Rat) ≠ 0 := by decide
  apply rat_le_of_mul_le_mul_right h2_pos
  rw [Rat.one_mul, Rat.mul_assoc, rat_div_mul_cancel h2_ne, Rat.mul_one]
  exact rat_natCast_le (by omega : 2 ≤ 3)

private theorem rat_three_mul_half_eq :
    3 * ((3 : Rat) / 2) = 1 + (1 : Rat) / 2 + 3 := by
  have h2_ne : (2 : Rat) ≠ 0 := by decide
  have h22 : (2 : Rat) / 2 = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ h2_ne]
  have h9 : (3 : Rat) * 3 = 9 := rat_mul_nat_eq 3 3 9 (by omega)
  have h13 : (1 : Rat) + (1 : Rat) / 2 + 3 = (9 : Rat) / 2 := by
    have h4 : (1 : Rat) + 3 = 4 := rat_add_nat_eq 1 3 4 (by omega)
    have h82 : (4 : Rat) = (8 : Rat) / 2 := by
      have hm := rat_nat_div_mul (a := 8) (b := 2) (c := 1) (d := 4) (by omega) (by omega)
      simpa [Rat.mul_one] using hm.symm
    calc (1 : Rat) + (1 : Rat) / 2 + 3
        = (1 : Rat) + 3 + (1 : Rat) / 2 := by
          rw [Rat.add_assoc 1 ((1 : Rat) / 2) 3, Rat.add_comm ((1 : Rat) / 2) 3, ← Rat.add_assoc]
      _ = (8 : Rat) / 2 + (1 : Rat) / 2 := by rw [h4, h82]
      _ = ((8 : Rat) + 1) / 2 := (rat_add_div 8 1 2).symm
      _ = (9 : Rat) / 2 := by congr 1; exact rat_add_nat_eq 8 1 9 (by omega)
  rw [rat_mul_div_assoc, h9, h13]

private theorem rat_half_mul_six : (1 : Rat) / 2 * 6 = 3 :=
  rat_nat_div_mul (by omega : 0 < 2) (by omega : 1 * 6 = 3 * 2)

private theorem rat_three_mul_two_thirds : (3 : Rat) * ((2 : Rat) / 3) = 2 :=
  rat_mul_div_cancel (by decide : (3 : Rat) ≠ 0)

private theorem rat_three_sub_two : (3 : Rat) - 2 = 1 := by
  have h : (1 : Rat) + 2 = 3 := rat_add_nat_eq 1 2 3 (by omega)
  rw [← h, rat_sub_self_cancel]

namespace ReducedInput

/-! ## 1. Structural parameter bounds for `a < 2t`, `P > 0` -/

private theorem u_add_H_le_G (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) :
    I.u + I.H ≤ I.G := by
  have huGM := I.u_le_G_sub_M ha
  have hMG := I.M_le_G
  have heq6 := I.M_ge_eq6 ha hP
  have hbq_nn : (0 : Rat) ≤ 3 * I.beta * (I.q : Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) I.beta_nonneg) Rat.natCast_nonneg
  have hHM_rat : (I.H : Rat) ≤ (I.M : Rat) := by
    have h0 := (Rat.add_le_add_left (c := (I.H : Rat))).mpr hbq_nn
    rw [Rat.add_zero] at h0
    exact Rat.le_trans h0 heq6
  have hHM : I.H ≤ I.M := by exact_mod_cast hHM_rat
  omega

private theorem g_le_a (I : ReducedInput) : I.g ≤ I.a := by
  unfold g H
  omega

private theorem two_LHg_le_three_a (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) :
    2 * (I.L + I.H + I.g) ≤ 3 * I.a := by
  have hLP : I.L ≤ I.P := Nat.min_le_left I.P I.M
  have hCw := I.C_ge_w
  have hCH := I.C_add_H_le_t ha
  by_cases hta : I.t ≤ I.a
  · dsimp only [P, H, g, w] at *
    omega
  · have hH : 0 < I.H := by unfold H; omega
    have hP2H := I.P_add_two_H_le_a_of_P_pos ha hP hH
    dsimp only [P, H, g, w] at *
    omega

private theorem Y_le_two_a (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {X : Nat} (hX : 1 ≤ X) (hN : I.G + X ≤ I.A) :
    (I.A - (I.G + X)) + I.g + I.H ≤ 2 * I.a := by
  have hA := I.A_eq ha
  have hCw := I.C_ge_w
  have hC := I.C_le_t ha
  have hCH := I.C_add_H_le_t ha
  by_cases hta : I.t ≤ I.a
  · dsimp only [P, H, g, w] at *
    omega
  · have hH : 0 < I.H := by unfold H; omega
    have hP2H := I.P_add_two_H_le_a_of_P_pos ha hP hH
    dsimp only [P, H, g, w] at *
    omega

private theorem B4_struct (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {X : Nat} (hX : 1 ≤ X) (hN : I.G + X ≤ I.A) :
    let V := I.A - (I.G + X)
    let B4 := 4 * I.G + 3 * X - 4 * I.u - I.H
    0 < B4 ∧
    B4 + 4 * I.u + I.H = 4 * I.G + 3 * X ∧
    B4 + (X + I.H) = 4 * (I.G + X - I.u) ∧
    B4 + 3 * V + 4 * I.u + 6 * I.H ≤ 6 * I.a := by
  have huHG := I.u_add_H_le_G ha hP
  have hA := I.A_eq ha
  have hPm := I.P_le_m ha
  have hbound : 4 * I.G + 6 * I.P + 8 * I.H ≤ 6 * I.a := by
    by_cases hw : 0 < I.w
    · have h2wP := I.two_w_add_P_le_a ha hw
      dsimp only [G, m, w, H] at *
      omega
    · by_cases hH : 0 < I.H
      · have hP2H := I.P_add_two_H_le_a_of_P_pos ha hP hH
        dsimp only [G, m, w, H] at *
        omega
      · dsimp only [G, m, w, H] at *
        omega
  dsimp only
  omega

/-! ## 2. Cost and error bounds for eq. (8) -/

private theorem three_mul_LcostAt_ge_of_lt_N (I : ReducedInput) (ha : I.a < 2 * I.t)
    {N : Nat} (hN_pos : 0 < N) (hN_le_A : N ≤ I.A)
    (hs_lt : I.sAt (N - 1) < I.D) (hs_ge : I.D ≤ 2 * I.sAt (N - 1))
    {j : Nat} (hj : j < N) :
    1 - (4 * ((2 * I.sAt (N - 1) - I.D : Nat) : Rat)) /
        ((3 * I.D + (2 * I.sAt (N - 1) - I.D) : Nat) : Rat) ≤
      3 * I.LcostAt j := by
  let Δ : Nat := 2 * I.sAt (N - 1) - I.D
  change 1 - (4 * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat) ≤ 3 * I.LcostAt j
  have hA_le_at := I.A_le_at ha
  have hj_at : j < I.a + I.t := by omega
  have hN1_at : N - 1 < I.a + I.t := by omega
  have hD_pos : 0 < I.D := I.hD_pos
  have hden_pos : (0 : Rat) < ((3 * I.D + Δ : Nat) : Rat) := rat_natCast_pos (by omega)
  have hden_ne : ((3 * I.D + Δ : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  have hL_eq : I.LcostAt j = I.Lcost ⟨j, hj_at⟩ := by
    unfold LcostAt; rw [dite_eq_left hj_at]
  rw [hL_eq]
  by_cases hded : j < I.dedLen
  · have h32 := I.adjCost_ded_ge_three_halves ⟨j, hj_at⟩ hded
    have hL_ge : (1 : Rat) / 2 ≤ I.Lcost ⟨j, hj_at⟩ := by
      have hsub := rat_sub_le_sub_right h32 1
      rw [rat_three_halves_sub_one] at hsub
      exact Rat.le_trans hsub (I.Lcost_ge_sub_one _)
    have h3L : (1 : Rat) ≤ 3 * I.Lcost ⟨j, hj_at⟩ := by
      have hm := Rat.mul_le_mul_of_nonneg_left hL_ge (by decide : (0 : Rat) ≤ 3)
      exact Rat.le_trans rat_one_le_three_mul_half hm
    have hnn : (0 : Rat) ≤ (4 * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat) :=
      rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) hden_pos
    have hle1 : 1 - (4 * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat) ≤ 1 := by
      have h := rat_sub_le_sub_left hnn 1
      have h10 : (1 : Rat) - 0 = 1 := by
        calc (1 : Rat) - 0 = (1 + 0) - 0 := by rw [Rat.add_zero]
          _ = 1 := rat_sub_self_cancel 1 0
      rwa [h10] at h
    exact Rat.le_trans hle1 h3L
  · have hratio := I.adjCost_ge_ratio ⟨j, hj_at⟩ (by dsimp only; omega)
    have hL_ge : (2 * (I.D : Rat)) / (I.dVal ⟨j, hj_at⟩ : Rat) - 1 ≤ I.Lcost ⟨j, hj_at⟩ :=
      Rat.le_trans (rat_sub_le_sub_right hratio 1) (I.Lcost_ge_sub_one _)
    have h3L := Rat.mul_le_mul_of_nonneg_left hL_ge (by decide : (0 : Rat) ≤ 3)
    rw [rat_mul_sub, Rat.mul_one, rat_mul_div_assoc] at h3L
    have hsN_eq : I.sAt (N - 1) = I.s ⟨N - 1, hN1_at⟩ := by
      unfold sAt; rw [dite_eq_left hN1_at]
    have hdN_eq : I.dVal ⟨N - 1, hN1_at⟩ = I.D + I.s ⟨N - 1, hN1_at⟩ :=
      I.hs_eq_sub_of_lt ⟨N - 1, hN1_at⟩ (by omega)
    have hdj_le : 2 * I.dVal ⟨j, hj_at⟩ ≤ 3 * I.D + Δ := by
      have hsort := I.hd_sorted ⟨j, hj_at⟩ ⟨N - 1, hN1_at⟩ (by dsimp only; omega)
      dsimp only [Δ]
      omega
    have hstep : 1 - (4 * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat) ≤
        (3 * (2 * (I.D : Rat))) / (I.dVal ⟨j, hj_at⟩ : Rat) - 3 := by
      have hdj_pos : (0 : Rat) < (I.dVal ⟨j, hj_at⟩ : Rat) := rat_natCast_pos (I.hd_pos _)
      have hdj_ne : (I.dVal ⟨j, hj_at⟩ : Rat) ≠ 0 := rat_ne_zero_of_pos hdj_pos
      have hM_pos : (0 : Rat) < ((3 * I.D + Δ : Nat) : Rat) * (I.dVal ⟨j, hj_at⟩ : Rat) :=
        Rat.mul_pos hden_pos hdj_pos
      apply rat_le_of_mul_le_mul_right hM_pos
      rw [rat_sub_mul, Rat.one_mul, rat_sub_mul]
      have hl2 : (4 * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat) *
          (((3 * I.D + Δ : Nat) : Rat) * (I.dVal ⟨j, hj_at⟩ : Rat)) =
          4 * (Δ : Rat) * (I.dVal ⟨j, hj_at⟩ : Rat) := by
        rw [← Rat.mul_assoc, rat_div_mul_cancel hden_ne]
      have hr1 : (3 * (2 * (I.D : Rat))) / (I.dVal ⟨j, hj_at⟩ : Rat) *
          (((3 * I.D + Δ : Nat) : Rat) * (I.dVal ⟨j, hj_at⟩ : Rat)) =
          6 * (I.D : Rat) * ((3 * I.D + Δ : Nat) : Rat) := by
        have h32 : (3 : Rat) * 2 = 6 := rat_mul_nat_eq 3 2 6 (by omega)
        rw [Rat.mul_comm ((3 * I.D + Δ : Nat) : Rat), ← Rat.mul_assoc,
            rat_div_mul_cancel hdj_ne, ← Rat.mul_assoc 3 2 (I.D : Rat), h32]
      rw [hl2, hr1]
      apply rat_sub_le_of_le_add
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-(3 * (((3 * I.D + Δ : Nat) : Rat) * (I.dVal ⟨j, hj_at⟩ : Rat)))),
          ← Rat.add_assoc, ← Rat.sub_eq_add_neg]
      apply rat_le_sub_of_add_le
      have hnat : (3 * I.D + Δ) * I.dVal ⟨j, hj_at⟩ + 3 * ((3 * I.D + Δ) * I.dVal ⟨j, hj_at⟩) ≤
          6 * I.D * (3 * I.D + Δ) + 4 * Δ * I.dVal ⟨j, hj_at⟩ := by
        have h1 : 4 * (3 * I.D + Δ) * I.dVal ⟨j, hj_at⟩ =
            12 * I.D * I.dVal ⟨j, hj_at⟩ + 4 * Δ * I.dVal ⟨j, hj_at⟩ := by
          rw [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc 4 3 I.D]
        have h2 : 12 * I.D * I.dVal ⟨j, hj_at⟩ ≤ 6 * I.D * (3 * I.D + Δ) := by
          have hmul := Nat.mul_le_mul_left (6 * I.D) hdj_le
          have hrew : 6 * I.D * (2 * I.dVal ⟨j, hj_at⟩) = 12 * I.D * I.dVal ⟨j, hj_at⟩ := by
            rw [← Nat.mul_assoc, Nat.mul_comm (6 * I.D) 2, ← Nat.mul_assoc]
          rwa [hrew] at hmul
        have h3 : (3 * I.D + Δ) * I.dVal ⟨j, hj_at⟩ + 3 * ((3 * I.D + Δ) * I.dVal ⟨j, hj_at⟩) =
            4 * (3 * I.D + Δ) * I.dVal ⟨j, hj_at⟩ := by
          rw [Nat.mul_assoc 4]
          omega
        omega
      have hcast : (((3 * I.D + Δ) * I.dVal ⟨j, hj_at⟩ +
          3 * ((3 * I.D + Δ) * I.dVal ⟨j, hj_at⟩) : Nat) : Rat) ≤
          ((6 * I.D * (3 * I.D + Δ) + 4 * Δ * I.dVal ⟨j, hj_at⟩ : Nat) : Rat) :=
        rat_natCast_le hnat
      simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
    exact Rat.le_trans hstep h3L

private theorem three_mul_LcostAt_ge_urgent (I : ReducedInput) {j : Nat} (hj : j < I.u) :
    1 + ((1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat))) ≤
      3 * I.LcostAt j := by
  have hu_lt := I.u_lt_a
  have hj_at : j < I.a + I.t := by omega
  have hL_eq : I.LcostAt j = I.Lcost ⟨j, hj_at⟩ := by
    unfold LcostAt; rw [dite_eq_left hj_at]
  rw [hL_eq]
  have hex := I.urgent_cost_ge_exact ⟨j, hj_at⟩ hj
  have hsub := Rat.le_trans (rat_sub_le_sub_right hex 1) (I.Lcost_ge_sub_one _)
  have hmul := Rat.mul_le_mul_of_nonneg_left hsub (by decide : (0 : Rat) ≤ 3)
  have hlhs : 3 * ((3 : Rat) / 2 + (I.a : Rat) / (2 * ((I.D + I.a : Nat) : Rat)) - 1) =
      1 + ((1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat))) := by
    rw [rat_mul_sub, Rat.mul_add, Rat.mul_one, rat_three_mul_half_eq,
        rat_mul_div_assoc 3 (I.a : Rat),
        Rat.add_assoc (1 + (1 : Rat) / 2) 3, Rat.add_comm 3,
        ← Rat.add_assoc (1 + (1 : Rat) / 2), rat_sub_self_cancel, Rat.add_assoc]
  rwa [hlhs] at hmul

private theorem three_mul_Lsum_ge (I : ReducedInput) (ha : I.a < 2 * I.t)
    {N : Nat} (hN_pos : 0 < N) (hG_le_N : I.G ≤ N) (hN_le_A : N ≤ I.A)
    (hs_lt : I.sAt (N - 1) < I.D) (hs_ge : I.D ≤ 2 * I.sAt (N - 1)) :
    (N : Rat) +
      (I.u : Rat) * ((1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat))) -
      (4 * ((N - I.u : Nat) : Rat) * ((2 * I.sAt (N - 1) - I.D : Nat) : Rat)) /
        ((3 * I.D + (2 * I.sAt (N - 1) - I.D) : Nat) : Rat) ≤
      3 * finSum (fun i : Fin I.A => I.LcostAt i.val) := by
  let Δ : Nat := 2 * I.sAt (N - 1) - I.D
  change (N : Rat) +
      (I.u : Rat) * ((1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat))) -
      (4 * ((N - I.u : Nat) : Rat) * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat) ≤
      3 * finSum (fun i : Fin I.A => I.LcostAt i.val)
  have hu_le_N : I.u ≤ N := Nat.le_trans (I.u_le_G ha) hG_le_N
  rw [← finSum_mul_left]
  have hsp1 := finSum_split hN_le_A (fun i : Fin I.A => 3 * I.LcostAt i.val)
  have hsp2 := finSum_split hu_le_N (fun i : Fin N => 3 * I.LcostAt i.val)
  have hp1 : (I.u : Rat) * (1 + ((1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat)))) ≤
      finSum (fun i : Fin I.u => 3 * I.LcostAt i.val) := by
    rw [← finSum_const]
    exact finSum_le (fun i => I.three_mul_LcostAt_ge_urgent i.isLt)
  have hp2 : ((N - I.u : Nat) : Rat) *
        (1 - (4 * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat)) ≤
      finSum (fun i : Fin (N - I.u) => 3 * I.LcostAt (I.u + i.val)) := by
    rw [← finSum_const]
    exact finSum_le (fun i =>
      I.three_mul_LcostAt_ge_of_lt_N ha hN_pos hN_le_A hs_lt hs_ge (by omega))
  have hp3 : (0 : Rat) ≤ finSum (fun i : Fin (I.A - N) => 3 * I.LcostAt (N + i.val)) :=
    finSum_nonneg (fun i => Rat.mul_nonneg (by decide) (I.LcostAt_nonneg _))
  have hcomb := rat_add_le_add (rat_add_le_add hp1 hp2) hp3
  rw [← hsp2, ← hsp1] at hcomb
  have hre : (I.u : Rat) * (1 + ((1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat)))) +
      ((N - I.u : Nat) : Rat) * (1 - (4 * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat)) + 0 =
      (N : Rat) +
        (I.u : Rat) * ((1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat))) -
        (4 * ((N - I.u : Nat) : Rat) * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat) := by
    rw [Rat.add_zero, Rat.mul_add, Rat.mul_one, rat_mul_sub, Rat.mul_one,
        rat_mul_div_assoc, rat_mul_left_comm ((N - I.u : Nat) : Rat) 4 (Δ : Rat),
        ← Rat.mul_assoc 4 ((N - I.u : Nat) : Rat) (Δ : Rat)]
    let c1 : Rat := (I.u : Rat) * ((1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat)))
    let c2 : Rat := (4 * ((N - I.u : Nat) : Rat) * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat)
    change (I.u : Rat) + c1 + (((N - I.u : Nat) : Rat) - c2) = (N : Rat) + c1 - c2
    have hNcast : (I.u : Rat) + ((N - I.u : Nat) : Rat) = (N : Rat) := by
      rw [← Rat.natCast_add, Nat.add_sub_of_le hu_le_N]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc ((I.u : Rat) + c1),
        Rat.add_assoc (I.u : Rat) c1 ((N - I.u : Nat) : Rat),
        Rat.add_comm c1 ((N - I.u : Nat) : Rat),
        ← Rat.add_assoc (I.u : Rat) ((N - I.u : Nat) : Rat) c1, hNcast]
  rwa [hre] at hcomb

private theorem three_mul_tailSum_ge (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {y : Nat} (_hy : y ≤ I.t - I.C) :
    ((I.z - y : Nat) : Rat) *
      (1 - (3 * ((I.u + I.L + I.H + I.g : Nat) : Rat)) /
        ((2 * I.D + I.u + I.L + I.H + I.g : Nat) : Rat)) ≤
      3 * finSum (fun i : Fin (I.t - I.C - y) =>
        I.adjCost ⟨I.A + y + i.val, by have := I.C_le_t ha; unfold A; omega⟩ - (2 : Rat) / 3) := by
  let S : Nat := I.u + I.L + I.H + I.g
  have hden_nat : 2 * I.D + I.u + I.L + I.H + I.g = 2 * I.D + S := by dsimp only [S]; omega
  have hS_eq : ((I.z - y : Nat) : Rat) *
      (1 - (3 * ((I.u + I.L + I.H + I.g : Nat) : Rat)) /
        ((2 * I.D + I.u + I.L + I.H + I.g : Nat) : Rat)) =
      ((I.z - y : Nat) : Rat) * (1 - (3 * (S : Rat)) / ((2 * I.D + S : Nat) : Rat)) := by
    rw [hden_nat]
  rw [hS_eq]
  have hC_le_t := I.C_le_t ha
  have hCH := I.C_add_H_le_t ha
  have hAgH := I.A_add_g_add_H_eq ha
  have hz_le_g := I.z_le_g
  have htail_nn : ∀ i : Fin (I.t - I.C - y),
      (0 : Rat) ≤ 3 * (I.adjCost ⟨I.A + y + i.val, by unfold A; omega⟩ - (2 : Rat) / 3) := by
    intro i
    apply Rat.mul_nonneg (by decide)
    have h := rat_sub_le_sub_right (I.adjCost_ge_two_thirds ⟨I.A + y + i.val, by unfold A; omega⟩) ((2 : Rat) / 3)
    rwa [rat_sub_self_zero] at h
  rw [← finSum_mul_left]
  by_cases hyz : y < I.z
  · have hz_pos : 0 < I.z := by omega
    have hzwit := I.z_witness hz_pos
    have hzy_le : I.z - y ≤ I.t - I.C - y := by dsimp only [g] at hz_le_g; omega
    have hsp := finSum_split hzy_le (fun i : Fin (I.t - I.C - y) =>
      3 * (I.adjCost ⟨I.A + y + i.val, by unfold A; omega⟩ - (2 : Rat) / 3))
    have hD_pos : 0 < I.D := I.hD_pos
    have hden_pos : (0 : Rat) < ((2 * I.D + S : Nat) : Rat) := rat_natCast_pos (by omega)
    have hden_ne : ((2 * I.D + S : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
    have hp1 : ((I.z - y : Nat) : Rat) *
        (1 - (3 * (S : Rat)) / ((2 * I.D + S : Nat) : Rat)) ≤
        finSum (fun i : Fin (I.z - y) =>
          3 * (I.adjCost ⟨I.A + y + i.val, by unfold A; omega⟩ - (2 : Rat) / 3)) := by
      rw [← finSum_const]
      apply finSum_le
      intro i
      have hidx_lt : I.A + y + i.val < I.a + I.t := by unfold A; omega
      have hded_le : I.dedLen ≤ I.A + y + i.val := by
        have h1 := I.dedLen_le_G_of_P_pos ha hP
        have h2 := I.A_eq ha
        omega
      have hratio := I.adjCost_ge_ratio ⟨I.A + y + i.val, hidx_lt⟩ hded_le
      have hd_le : I.dVal ⟨I.A + y + i.val, hidx_lt⟩ ≤ 2 * I.D + S := by
        have hsort := I.dAt_sorted (by omega : I.A + y + i.val ≤ I.A + I.z - 1) (by omega)
        have heq : I.dAt (I.A + y + i.val) = I.dVal ⟨I.A + y + i.val, hidx_lt⟩ := by
          unfold dAt; rw [dite_eq_left hidx_lt]
        rw [heq] at hsort
        dsimp only [S]
        omega
      have hdiv : (2 * (I.D : Rat)) / ((2 * I.D + S : Nat) : Rat) ≤
          (2 * (I.D : Rat)) / (I.dVal ⟨I.A + y + i.val, hidx_lt⟩ : Rat) :=
        rat_div_le_div_of_le_right
          (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
          (rat_natCast_pos (I.hd_pos _))
          (rat_natCast_le hd_le)
      have hcost : (2 * (I.D : Rat)) / ((2 * I.D + S : Nat) : Rat) ≤
          I.adjCost ⟨I.A + y + i.val, hidx_lt⟩ := Rat.le_trans hdiv hratio
      have hsub := Rat.mul_le_mul_of_nonneg_left (rat_sub_le_sub_right hcost ((2 : Rat) / 3))
        (by decide : (0 : Rat) ≤ 3)
      have hid : 3 * ((2 * (I.D : Rat)) / ((2 * I.D + S : Nat) : Rat) - (2 : Rat) / 3) =
          1 - (3 * (S : Rat)) / ((2 * I.D + S : Nat) : Rat) := by
        have h32 : (3 : Rat) * 2 = 6 := rat_mul_nat_eq 3 2 6 (by omega)
        rw [rat_mul_sub, rat_three_mul_two_thirds, rat_mul_div_assoc, ← Rat.mul_assoc, h32]
        have hsum : (6 * (I.D : Rat)) / ((2 * I.D + S : Nat) : Rat) - 2 +
            (3 * (S : Rat)) / ((2 * I.D + S : Nat) : Rat) = 1 := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-2), ← Rat.add_assoc,
              ← rat_add_div, ← Rat.sub_eq_add_neg]
          have hnum : 6 * (I.D : Rat) + 3 * (S : Rat) = 3 * ((2 * I.D + S : Nat) : Rat) := by
            have hnat : 6 * I.D + 3 * S = 3 * (2 * I.D + S) := by omega
            have hcast : ((6 * I.D + 3 * S : Nat) : Rat) = ((3 * (2 * I.D + S) : Nat) : Rat) := by
              rw [hnat]
            simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
          rw [hnum, rat_mul_div_cancel_right hden_ne]
          exact rat_three_sub_two
        rw [← hsum, rat_sub_self_cancel]
      rwa [hid] at hsub
    have hp2 : (0 : Rat) ≤ finSum (fun i : Fin (I.t - I.C - y - (I.z - y)) =>
        3 * (I.adjCost ⟨I.A + y + ((I.z - y) + i.val), by unfold A; omega⟩ - (2 : Rat) / 3)) :=
      finSum_nonneg (fun i => htail_nn ⟨(I.z - y) + i.val, by omega⟩)
    rw [hsp]
    have h0 := rat_add_le_add hp1 hp2
    rwa [Rat.add_zero] at h0
  · have hzero : I.z - y = 0 := by omega
    rw [hzero]
    change (0 : Rat) * _ ≤ _
    rw [Rat.zero_mul]
    exact finSum_nonneg htail_nn

private theorem error_split_le (I : ReducedInput) (ha : I.a < 2 * I.t)
    {N y : Nat} (hN_le_nPlus : N ≤ I.nPlus) (hy : y ≤ I.t - I.C) :
    let V := I.A - N
    let Y := V + I.g + I.H
    3 * ((((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
        ((2 * I.D + I.u + y : Nat) : Rat)) ≤
      (3 * (V : Rat) * (I.u : Rat)) / (2 * (I.D : Rat)) +
      (3 * (y : Rat) * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat) := by
  dsimp only
  let V : Nat := I.A - N
  let Y : Nat := V + I.g + I.H
  change 3 * ((((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
      ((2 * I.D + I.u + y : Nat) : Rat)) ≤
    (3 * (V : Rat) * (I.u : Rat)) / (2 * (I.D : Rat)) +
    (3 * (y : Rat) * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat)
  have hD_pos : 0 < I.D := I.hD_pos
  have hCH := I.C_add_H_le_t ha
  have hnP_le_A := I.nPlus_le_A
  have hAnP_le : I.A + y - I.nPlus ≤ V + y := by dsimp only [V]; omega
  have hVy_le_Y : V + y ≤ Y := by dsimp only [Y, g]; omega
  have hden1_pos : (0 : Rat) < ((2 * I.D + I.u + y : Nat) : Rat) := rat_natCast_pos (by omega)
  have hden2_pos : (0 : Rat) < 2 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)
  have hden3_pos : (0 : Rat) < ((2 * I.D + I.u : Nat) : Rat) := rat_natCast_pos (by omega)
  have h1 : (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
      ((2 * I.D + I.u + y : Nat) : Rat) ≤
      (((V + y : Nat) : Rat) * ((I.u + y : Nat) : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) :=
    rat_div_le_div_of_le_left hden1_pos
      (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le hAnP_le) Rat.natCast_nonneg)
  have hsplit : (((V + y : Nat) : Rat) * ((I.u + y : Nat) : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) =
      ((V : Rat) * (I.u : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) +
      ((y : Rat) * ((V + I.u + y : Nat) : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) := by
    rw [← rat_add_div]
    congr 1
    have hnat : (V + y) * (I.u + y) = V * I.u + y * (V + I.u + y) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have hcomm : y * V = V * y := Nat.mul_comm y V
      omega
    have hcast : (((V + y) * (I.u + y) : Nat) : Rat) = ((V * I.u + y * (V + I.u + y) : Nat) : Rat) := by
      rw [hnat]
    simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
  have hterm1 : ((V : Rat) * (I.u : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) ≤
      ((V : Rat) * (I.u : Rat)) / (2 * (I.D : Rat)) := by
    have hle : 2 * (I.D : Rat) ≤ ((2 * I.D + I.u + y : Nat) : Rat) := by
      have hc := rat_natCast_le (by omega : 2 * I.D ≤ 2 * I.D + I.u + y)
      simpa [Rat.natCast_mul] using hc
    exact rat_div_le_div_of_le_right (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) hden2_pos hle
  have hterm2 : ((y : Rat) * ((V + I.u + y : Nat) : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) ≤
      ((y : Rat) * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat) := by
    have hden1_ne : ((2 * I.D + I.u + y : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden1_pos
    have hden3_ne : ((2 * I.D + I.u : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden3_pos
    apply rat_le_of_mul_le_mul_right (Rat.mul_pos hden1_pos hden3_pos)
    have hl : ((y : Rat) * ((V + I.u + y : Nat) : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) *
        (((2 * I.D + I.u + y : Nat) : Rat) * ((2 * I.D + I.u : Nat) : Rat)) =
        (y : Rat) * ((V + I.u + y : Nat) : Rat) * ((2 * I.D + I.u : Nat) : Rat) := by
      rw [← Rat.mul_assoc, rat_div_mul_cancel hden1_ne]
    have hr : ((y : Rat) * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat) *
        (((2 * I.D + I.u + y : Nat) : Rat) * ((2 * I.D + I.u : Nat) : Rat)) =
        (y : Rat) * ((Y + I.u : Nat) : Rat) * ((2 * I.D + I.u + y : Nat) : Rat) := by
      rw [Rat.mul_comm ((2 * I.D + I.u + y : Nat) : Rat), ← Rat.mul_assoc,
          rat_div_mul_cancel hden3_ne]
    rw [hl, hr]
    have hnat : y * (V + I.u + y) * (2 * I.D + I.u) ≤ y * (Y + I.u) * (2 * I.D + I.u + y) := by
      have hsub1 : V + I.u + y ≤ Y + I.u := by omega
      have hsub2 : 2 * I.D + I.u ≤ 2 * I.D + I.u + y := by omega
      have hm1 := Nat.mul_le_mul_left y hsub1
      exact Nat.mul_le_mul hm1 hsub2
    have hcast : ((y * (V + I.u + y) * (2 * I.D + I.u) : Nat) : Rat) ≤
        ((y * (Y + I.u) * (2 * I.D + I.u + y) : Nat) : Rat) := rat_natCast_le hnat
    simpa [Rat.natCast_mul] using hcast
  have hcomb := Rat.le_trans h1 (by rw [hsplit]; exact rat_add_le_add hterm1 hterm2)
  have hmul3 := Rat.mul_le_mul_of_nonneg_left hcomb (by decide : (0 : Rat) ≤ 3)
  rw [Rat.mul_add, rat_mul_div_assoc 3 ((V : Rat) * (I.u : Rat)),
      rat_mul_div_assoc 3 ((y : Rat) * ((Y + I.u : Nat) : Rat)),
      ← Rat.mul_assoc 3 (V : Rat), ← Rat.mul_assoc 3 (y : Rat)] at hmul3
  exact hmul3

/-! ## 3. Coefficient lower bounds for eq. (9) -/

private theorem coeff_gamma_bound (I : ReducedInput) {B4 V : Nat}
    (hBV : B4 + 3 * V ≤ 6 * I.a) (hV : V ≤ 2 * I.a) :
    (B4 : Rat) / (3 * (I.D : Rat)) ≤
      (1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat)) -
        (3 * (V : Rat)) / (2 * (I.D : Rat)) := by
  have hD_pos : 0 < I.D := I.hD_pos
  have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have hDa_rpos : (0 : Rat) < ((I.D + I.a : Nat) : Rat) := rat_natCast_pos (by omega)
  have hM_pos : (0 : Rat) < 6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat) :=
    Rat.mul_pos (Rat.mul_pos (by decide) hD_rpos) hDa_rpos
  have h3D_ne : 3 * (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos (by decide) hD_rpos)
  have h2D_ne : 2 * (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos (by decide) hD_rpos)
  have h2Da_ne : 2 * ((I.D + I.a : Nat) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.mul_pos (by decide) hDa_rpos)
  have h6_32 : (6 : Rat) = 3 * 2 := (rat_mul_nat_eq 3 2 6 (by omega)).symm
  have h6_23 : (6 : Rat) = 2 * 3 := (rat_mul_nat_eq 2 3 6 (by omega)).symm
  have h33 : (3 : Rat) * 3 = 9 := rat_mul_nat_eq 3 3 9 (by omega)
  apply rat_le_of_mul_le_mul_right hM_pos
  rw [rat_sub_mul, Rat.add_mul]
  have hl : (B4 : Rat) / (3 * (I.D : Rat)) * (6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat)) =
      2 * (B4 : Rat) * ((I.D + I.a : Nat) : Rat) := by
    have hre : 6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat) =
        (3 * (I.D : Rat)) * (2 * ((I.D + I.a : Nat) : Rat)) := by
      rw [h6_32, Rat.mul_assoc 3 2 (I.D : Rat), Rat.mul_comm 2 (I.D : Rat),
          ← Rat.mul_assoc 3 (I.D : Rat) 2, Rat.mul_assoc (3 * (I.D : Rat)) 2]
    rw [hre, ← Rat.mul_assoc, rat_div_mul_cancel h3D_ne, ← Rat.mul_assoc, Rat.mul_comm (B4 : Rat) 2]
  have hr1 : (1 : Rat) / 2 * (6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat)) =
      3 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat) := by
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, rat_half_mul_six]
  have hr2 : (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat)) *
      (6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat)) =
      9 * (I.D : Rat) * (I.a : Rat) := by
    have hre : 6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat) =
        (2 * ((I.D + I.a : Nat) : Rat)) * (3 * (I.D : Rat)) := by
      rw [h6_32, Rat.mul_assoc 3 2 (I.D : Rat), Rat.mul_comm 2 (I.D : Rat),
          ← Rat.mul_assoc 3 (I.D : Rat) 2, Rat.mul_assoc (3 * (I.D : Rat)) 2,
          Rat.mul_comm (3 * (I.D : Rat))]
    rw [hre, ← Rat.mul_assoc, rat_div_mul_cancel h2Da_ne,
        Rat.mul_comm (3 * (I.a : Rat)) (3 * (I.D : Rat)),
        ← Rat.mul_assoc (3 * (I.D : Rat)) 3 (I.a : Rat),
        rat_mul_right_comm 3 (I.D : Rat) 3, h33]
  have hr3 : (3 * (V : Rat)) / (2 * (I.D : Rat)) *
      (6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat)) =
      9 * (V : Rat) * ((I.D + I.a : Nat) : Rat) := by
    have hre : 6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat) =
        (2 * (I.D : Rat)) * (3 * ((I.D + I.a : Nat) : Rat)) := by
      rw [h6_23, Rat.mul_assoc 2 3 (I.D : Rat), Rat.mul_comm 3 (I.D : Rat),
          ← Rat.mul_assoc 2 (I.D : Rat) 3, Rat.mul_assoc (2 * (I.D : Rat)) 3]
    rw [hre, ← Rat.mul_assoc, rat_div_mul_cancel h2D_ne,
        ← Rat.mul_assoc, rat_mul_right_comm 3 (V : Rat) 3, h33]
  rw [hl, hr1, hr2, hr3]
  apply rat_le_sub_of_add_le
  have hnat : 2 * B4 * (I.D + I.a) + 9 * V * (I.D + I.a) ≤
      3 * I.D * (I.D + I.a) + 9 * I.D * I.a := by
    have h1 : 2 * B4 + 9 * V ≤ 12 * I.a + 3 * V := by omega
    have h2 : (2 * B4 + 9 * V) * (I.D + I.a) ≤ (12 * I.a + 3 * V) * (I.D + I.a) :=
      Nat.mul_le_mul_right (I.D + I.a) h1
    have hVD : V * I.D ≤ 2 * I.a * I.D := Nat.mul_le_mul_right I.D hV
    have hVa : V * I.a ≤ 2 * I.a * I.a := Nat.mul_le_mul_right I.a hV
    have h4aD : 4 * I.a * I.D ≤ I.D * I.D := Nat.mul_le_mul_right I.D h4a
    have h4aa : 4 * I.a * I.a ≤ I.a * I.D := by
      have hm := Nat.mul_le_mul_left I.a h4a
      rw [← Nat.mul_assoc, Nat.mul_comm I.a 4] at hm
      exact hm
    have he1 : (12 * I.a + 3 * V) * (I.D + I.a) =
        12 * (I.a * I.D) + 12 * (I.a * I.a) + 3 * (V * I.D) + 3 * (V * I.a) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add,
          Nat.mul_assoc 12 I.a I.D, Nat.mul_assoc 12 I.a I.a,
          Nat.mul_assoc 3 V I.D, Nat.mul_assoc 3 V I.a]
      omega
    have he2 : 3 * I.D * (I.D + I.a) + 9 * I.D * I.a =
        3 * (I.D * I.D) + 12 * (I.a * I.D) := by
      rw [Nat.mul_add, Nat.mul_assoc 3 I.D I.D, Nat.mul_assoc 3 I.D I.a,
          Nat.mul_assoc 9 I.D I.a, Nat.mul_comm I.D I.a]
      omega
    have he3 : (2 * B4 + 9 * V) * (I.D + I.a) = 2 * B4 * (I.D + I.a) + 9 * V * (I.D + I.a) :=
      Nat.add_mul _ _ _
    have hrew1 : 2 * I.a * I.D = 2 * (I.a * I.D) := Nat.mul_assoc 2 I.a I.D
    have hrew2 : 2 * I.a * I.a = 2 * (I.a * I.a) := Nat.mul_assoc 2 I.a I.a
    have hrew3 : 4 * I.a * I.D = 4 * (I.a * I.D) := Nat.mul_assoc 4 I.a I.D
    have hrew4 : 4 * I.a * I.a = 4 * (I.a * I.a) := Nat.mul_assoc 4 I.a I.a
    omega
  have hcast : ((2 * B4 * (I.D + I.a) + 9 * V * (I.D + I.a) : Nat) : Rat) ≤
      ((3 * I.D * (I.D + I.a) + 9 * I.D * I.a : Nat) : Rat) := rat_natCast_le hnat
  simpa [Rat.natCast_add, Rat.natCast_mul] using hcast

private theorem coeff_eta_bound (I : ReducedInput) {B4 V : Nat}
    (hY : V + I.g + I.H ≤ 2 * I.a)
    (hB4 : B4 + 3 * V + 4 * I.u + 6 * I.H ≤ 6 * I.a) :
    let Y := V + I.g + I.H
    (B4 : Rat) / (3 * (I.D : Rat)) ≤
      1 - (3 * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat) := by
  dsimp only
  let Y : Nat := V + I.g + I.H
  change (B4 : Rat) / (3 * (I.D : Rat)) ≤
    1 - (3 * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat)
  have hD_pos : 0 < I.D := I.hD_pos
  have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
  have hg : I.g ≤ I.a := I.g_le_a
  have h3D_pos : (0 : Rat) < 3 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)
  have hden_pos : (0 : Rat) < ((2 * I.D + I.u : Nat) : Rat) := rat_natCast_pos (by omega)
  have h3D_ne : 3 * (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos h3D_pos
  have hden_ne : ((2 * I.D + I.u : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos h3D_pos hden_pos)
  rw [rat_sub_mul, Rat.one_mul]
  have hl : (B4 : Rat) / (3 * (I.D : Rat)) * (3 * (I.D : Rat) * ((2 * I.D + I.u : Nat) : Rat)) =
      (B4 : Rat) * ((2 * I.D + I.u : Nat) : Rat) := by
    rw [← Rat.mul_assoc, rat_div_mul_cancel h3D_ne]
  have hr2 : (3 * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat) *
      (3 * (I.D : Rat) * ((2 * I.D + I.u : Nat) : Rat)) =
      9 * (I.D : Rat) * ((Y + I.u : Nat) : Rat) := by
    have h33 : (3 : Rat) * 3 = 9 := rat_mul_nat_eq 3 3 9 (by omega)
    rw [Rat.mul_comm (3 * (I.D : Rat)), ← Rat.mul_assoc, rat_div_mul_cancel hden_ne,
        Rat.mul_comm (3 * ((Y + I.u : Nat) : Rat)) (3 * (I.D : Rat)),
        ← Rat.mul_assoc (3 * (I.D : Rat)) 3, rat_mul_right_comm 3 (I.D : Rat) 3, h33]
  rw [hl, hr2]
  apply rat_le_sub_of_add_le
  have hnat : B4 * (2 * I.D + I.u) + 9 * I.D * (Y + I.u) ≤ 3 * I.D * (2 * I.D + I.u) := by
    have hD_part : 4 * I.a + 3 * Y ≤ 2 * I.D + 2 * V + 4 * I.H := by
      dsimp only [Y]; omega
    have hD_mul : 3 * I.D * (4 * I.a + 3 * Y) ≤ 3 * I.D * (2 * I.D + 2 * V + 4 * I.H) :=
      Nat.mul_le_mul_left (3 * I.D) hD_part
    have hu_part : 6 * I.a * I.u ≤ 2 * I.D * I.u := Nat.mul_le_mul_right I.u (by omega : 6 * I.a ≤ 2 * I.D)
    have haug : 6 * I.a * (2 * I.D + I.u) + 9 * I.D * (Y + I.u) ≤
        3 * I.D * (2 * I.D + I.u) + (3 * V + 4 * I.u + 6 * I.H) * (2 * I.D + I.u) := by
      have he1 : 6 * I.a * (2 * I.D + I.u) + 9 * I.D * (Y + I.u) =
          3 * I.D * (4 * I.a + 3 * Y) + 6 * I.a * I.u + 9 * (I.D * I.u) := by
        rw [Nat.mul_add (6 * I.a) (2 * I.D) I.u, Nat.mul_add (9 * I.D) Y I.u,
            Nat.mul_add (3 * I.D) (4 * I.a) (3 * Y)]
        have h12 : 6 * I.a * (2 * I.D) = 3 * I.D * (4 * I.a) := by
          calc 6 * I.a * (2 * I.D) = (6 * I.a * 2) * I.D := by rw [← Nat.mul_assoc]
            _ = (12 * I.a) * I.D := by congr 1; omega
            _ = (3 * (4 * I.a)) * I.D := by congr 1; omega
            _ = 3 * ((4 * I.a) * I.D) := by rw [Nat.mul_assoc]
            _ = 3 * (I.D * (4 * I.a)) := by rw [Nat.mul_comm (4 * I.a) I.D]
            _ = 3 * I.D * (4 * I.a) := by rw [← Nat.mul_assoc]
        have h9 : 9 * I.D * Y = 3 * I.D * (3 * Y) := by
          calc 9 * I.D * Y = (3 * 3) * I.D * Y := rfl
            _ = 3 * (3 * I.D) * Y := by rw [Nat.mul_assoc 3 3 I.D]
            _ = 3 * (I.D * 3) * Y := by rw [Nat.mul_comm 3 I.D]
            _ = 3 * I.D * (3 * Y) := by rw [← Nat.mul_assoc 3 I.D 3, Nat.mul_assoc (3 * I.D) 3 Y]
        have h9u : 9 * I.D * I.u = 9 * (I.D * I.u) := Nat.mul_assoc 9 I.D I.u
        omega
      have he2 : 3 * I.D * (2 * I.D + 2 * V + 4 * I.H) + 2 * I.D * I.u + 9 * (I.D * I.u) ≤
          3 * I.D * (2 * I.D + I.u) + (3 * V + 4 * I.u + 6 * I.H) * (2 * I.D + I.u) := by
        rw [Nat.mul_add (3 * I.D) (2 * I.D + 2 * V) (4 * I.H),
            Nat.mul_add (3 * I.D) (2 * I.D) (2 * V),
            Nat.mul_add (3 * I.D) (2 * I.D) I.u,
            Nat.add_mul (3 * V + 4 * I.u) (6 * I.H) (2 * I.D + I.u),
            Nat.add_mul (3 * V) (4 * I.u) (2 * I.D + I.u),
            Nat.mul_add (3 * V) (2 * I.D) I.u,
            Nat.mul_add (4 * I.u) (2 * I.D) I.u,
            Nat.mul_add (6 * I.H) (2 * I.D) I.u]
        have hVeq : 3 * I.D * (2 * V) = 3 * V * (2 * I.D) := by
          calc 3 * I.D * (2 * V) = 3 * (I.D * 2) * V := by
                rw [← Nat.mul_assoc (3 * I.D) 2 V, Nat.mul_assoc 3 I.D 2]
            _ = 3 * (2 * I.D) * V := by rw [Nat.mul_comm I.D 2]
            _ = 3 * V * (2 * I.D) := by rw [Nat.mul_assoc 3 (2 * I.D) V, Nat.mul_comm (2 * I.D) V, ← Nat.mul_assoc]
        have hHeq : 3 * I.D * (4 * I.H) = 6 * I.H * (2 * I.D) := by
          calc 3 * I.D * (4 * I.H) = 3 * (2 * 2) * (I.D * I.H) := by
                rw [Nat.mul_assoc 3 I.D (4 * I.H), ← Nat.mul_assoc I.D 4 I.H,
                    Nat.mul_comm I.D 4, Nat.mul_assoc 4 I.D I.H, ← Nat.mul_assoc 3 4 (I.D * I.H)]
            _ = 6 * I.H * (2 * I.D) := by
                have h1 : 3 * (2 * 2) = 6 * 2 := by omega
                rw [h1, Nat.mul_assoc 6 2 (I.D * I.H), ← Nat.mul_assoc 2 I.D I.H,
                    Nat.mul_comm (2 * I.D) I.H, ← Nat.mul_assoc 6 I.H (2 * I.D)]
        have hu1 : 2 * I.D * I.u = 2 * (I.D * I.u) := Nat.mul_assoc 2 I.D I.u
        have hu2 : 3 * I.D * I.u = 3 * (I.D * I.u) := Nat.mul_assoc 3 I.D I.u
        have hu3 : 4 * I.u * (2 * I.D) = 8 * (I.D * I.u) := by
          calc 4 * I.u * (2 * I.D) = 4 * (I.u * 2) * I.D := by
                rw [← Nat.mul_assoc (4 * I.u) 2 I.D, Nat.mul_assoc 4 I.u 2]
            _ = 4 * (2 * I.u) * I.D := by rw [Nat.mul_comm I.u 2]
            _ = 8 * (I.D * I.u) := by
                rw [← Nat.mul_assoc 4 2 I.u, Nat.mul_assoc 8 I.u I.D, Nat.mul_comm I.u I.D]
        omega
      omega
    have hB_mul : (B4 + (3 * V + 4 * I.u + 6 * I.H)) * (2 * I.D + I.u) ≤ 6 * I.a * (2 * I.D + I.u) :=
      Nat.mul_le_mul_right (2 * I.D + I.u) (by omega)
    rw [Nat.add_mul] at hB_mul
    omega
  have hcast : ((B4 * (2 * I.D + I.u) + 9 * I.D * (Y + I.u) : Nat) : Rat) ≤
      ((3 * I.D * (2 * I.D + I.u) : Nat) : Rat) := rat_natCast_le hnat
  simpa [Rat.natCast_add, Rat.natCast_mul] using hcast

private theorem coeff_theta_bound (I : ReducedInput) {B4 : Nat}
    (hS : 2 * (I.L + I.H + I.g) ≤ 3 * I.a)
    (hBu : B4 + 4 * I.u ≤ 6 * I.a) :
    let S := I.L + I.H + I.g
    (B4 : Rat) / (3 * (I.D : Rat)) ≤
      1 - (3 * ((I.u + S : Nat) : Rat)) / ((2 * I.D + I.u + S : Nat) : Rat) := by
  dsimp only
  let S : Nat := I.L + I.H + I.g
  change (B4 : Rat) / (3 * (I.D : Rat)) ≤
    1 - (3 * ((I.u + S : Nat) : Rat)) / ((2 * I.D + I.u + S : Nat) : Rat)
  have hD_pos : 0 < I.D := I.hD_pos
  have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
  have h3D_pos : (0 : Rat) < 3 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)
  have hden_pos : (0 : Rat) < ((2 * I.D + I.u + S : Nat) : Rat) := rat_natCast_pos (by omega)
  have h3D_ne : 3 * (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos h3D_pos
  have hden_ne : ((2 * I.D + I.u + S : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos h3D_pos hden_pos)
  rw [rat_sub_mul, Rat.one_mul]
  have hl : (B4 : Rat) / (3 * (I.D : Rat)) * (3 * (I.D : Rat) * ((2 * I.D + I.u + S : Nat) : Rat)) =
      (B4 : Rat) * ((2 * I.D + I.u + S : Nat) : Rat) := by
    rw [← Rat.mul_assoc, rat_div_mul_cancel h3D_ne]
  have hr2 : (3 * ((I.u + S : Nat) : Rat)) / ((2 * I.D + I.u + S : Nat) : Rat) *
      (3 * (I.D : Rat) * ((2 * I.D + I.u + S : Nat) : Rat)) =
      9 * (I.D : Rat) * ((I.u + S : Nat) : Rat) := by
    have h33 : (3 : Rat) * 3 = 9 := rat_mul_nat_eq 3 3 9 (by omega)
    rw [Rat.mul_comm (3 * (I.D : Rat)), ← Rat.mul_assoc, rat_div_mul_cancel hden_ne,
        Rat.mul_comm (3 * ((I.u + S : Nat) : Rat)) (3 * (I.D : Rat)),
        ← Rat.mul_assoc (3 * (I.D : Rat)) 3, rat_mul_right_comm 3 (I.D : Rat) 3, h33]
  rw [hl, hr2]
  apply rat_le_sub_of_add_le
  have hnat : B4 * (2 * I.D + I.u + S) + 9 * I.D * (I.u + S) ≤ 3 * I.D * (2 * I.D + I.u + S) := by
    have h6DS : 6 * (I.D * S) ≤ 9 * (I.a * I.D) := by
      have hm := Nat.mul_le_mul_left (3 * I.D) hS
      have h1 : 3 * I.D * (2 * S) = 6 * (I.D * S) := by
        calc 3 * I.D * (2 * S) = 3 * (I.D * 2) * S := by
              rw [← Nat.mul_assoc (3 * I.D) 2 S, Nat.mul_assoc 3 I.D 2]
          _ = 3 * (2 * I.D) * S := by rw [Nat.mul_comm I.D 2]
          _ = 6 * (I.D * S) := by rw [← Nat.mul_assoc 3 2 I.D, Nat.mul_assoc 6 I.D S]
      have h2 : 3 * I.D * (3 * I.a) = 9 * (I.a * I.D) := by
        calc 3 * I.D * (3 * I.a) = 3 * (I.D * 3) * I.a := by
              rw [← Nat.mul_assoc (3 * I.D) 3 I.a, Nat.mul_assoc 3 I.D 3]
          _ = 3 * (3 * I.D) * I.a := by rw [Nat.mul_comm I.D 3]
          _ = 9 * (I.a * I.D) := by rw [← Nat.mul_assoc 3 3 I.D, Nat.mul_assoc 9 I.D I.a, Nat.mul_comm I.D I.a]
      rwa [h1, h2] at hm
    have h6aS : 6 * (I.a * S) ≤ 9 * (I.a * I.a) := by
      have hm := Nat.mul_le_mul_left (3 * I.a) hS
      have h1 : 3 * I.a * (2 * S) = 6 * (I.a * S) := by
        calc 3 * I.a * (2 * S) = 3 * (I.a * 2) * S := by
              rw [← Nat.mul_assoc (3 * I.a) 2 S, Nat.mul_assoc 3 I.a 2]
          _ = 3 * (2 * I.a) * S := by rw [Nat.mul_comm I.a 2]
          _ = 6 * (I.a * S) := by rw [← Nat.mul_assoc 3 2 I.a, Nat.mul_assoc 6 I.a S]
      have h2 : 3 * I.a * (3 * I.a) = 9 * (I.a * I.a) := by
        calc 3 * I.a * (3 * I.a) = 3 * (I.a * 3) * I.a := by
              rw [← Nat.mul_assoc (3 * I.a) 3 I.a, Nat.mul_assoc 3 I.a 3]
          _ = 3 * (3 * I.a) * I.a := by rw [Nat.mul_comm I.a 3]
          _ = 9 * (I.a * I.a) := by rw [← Nat.mul_assoc 3 3 I.a, Nat.mul_assoc 9 I.a I.a]
      rwa [h1, h2] at hm
    have h4aa : 4 * (I.a * I.a) ≤ I.a * I.D := by
      have hm := Nat.mul_le_mul_left I.a h4a
      rw [← Nat.mul_assoc, Nat.mul_comm I.a 4, Nat.mul_assoc 4 I.a I.a] at hm
      exact hm
    have h4aD : 4 * (I.a * I.D) ≤ I.D * I.D := by
      have hm := Nat.mul_le_mul_right I.D h4a
      rwa [Nat.mul_assoc 4 I.a I.D] at hm
    have hu_part : 6 * (I.a * I.u) ≤ 2 * (I.D * I.u) := by
      have hm := Nat.mul_le_mul_right I.u (by omega : 6 * I.a ≤ 2 * I.D)
      rwa [Nat.mul_assoc 6 I.a I.u, Nat.mul_assoc 2 I.D I.u] at hm
    have haug : 6 * I.a * (2 * I.D + I.u + S) + 9 * I.D * (I.u + S) ≤
        3 * I.D * (2 * I.D + I.u + S) + 4 * I.u * (2 * I.D + I.u + S) := by
      have he1 : 6 * I.a * (2 * I.D + I.u + S) + 9 * I.D * (I.u + S) =
          12 * (I.a * I.D) + 6 * (I.a * I.u) + 6 * (I.a * S) + 9 * (I.D * I.u) + 9 * (I.D * S) := by
        rw [Nat.mul_add (6 * I.a) (2 * I.D + I.u) S, Nat.mul_add (6 * I.a) (2 * I.D) I.u,
            Nat.mul_add (9 * I.D) I.u S,
            Nat.mul_assoc 6 I.a I.u, Nat.mul_assoc 6 I.a S,
            Nat.mul_assoc 9 I.D I.u, Nat.mul_assoc 9 I.D S]
        have h12 : 6 * I.a * (2 * I.D) = 12 * (I.a * I.D) := by
          calc 6 * I.a * (2 * I.D) = 6 * (I.a * 2) * I.D := by
                rw [← Nat.mul_assoc (6 * I.a) 2 I.D, Nat.mul_assoc 6 I.a 2]
            _ = 6 * (2 * I.a) * I.D := by rw [Nat.mul_comm I.a 2]
            _ = 12 * (I.a * I.D) := by rw [← Nat.mul_assoc 6 2 I.a, Nat.mul_assoc 12 I.a I.D]
        omega
      have he2 : 3 * I.D * (2 * I.D + I.u + S) + 4 * I.u * (2 * I.D + I.u + S) =
          6 * (I.D * I.D) + 11 * (I.D * I.u) + 3 * (I.D * S) + 4 * I.u * I.u + 4 * I.u * S := by
        rw [Nat.mul_add (3 * I.D) (2 * I.D + I.u) S, Nat.mul_add (3 * I.D) (2 * I.D) I.u,
            Nat.mul_add (4 * I.u) (2 * I.D + I.u) S, Nat.mul_add (4 * I.u) (2 * I.D) I.u,
            Nat.mul_assoc 3 I.D I.u, Nat.mul_assoc 3 I.D S]
        have h6DD : 3 * I.D * (2 * I.D) = 6 * (I.D * I.D) := by
          calc 3 * I.D * (2 * I.D) = 3 * (I.D * 2) * I.D := by
                rw [← Nat.mul_assoc (3 * I.D) 2 I.D, Nat.mul_assoc 3 I.D 2]
            _ = 3 * (2 * I.D) * I.D := by rw [Nat.mul_comm I.D 2]
            _ = 6 * (I.D * I.D) := by rw [← Nat.mul_assoc 3 2 I.D, Nat.mul_assoc 6 I.D I.D]
        have h8Du : 4 * I.u * (2 * I.D) = 8 * (I.D * I.u) := by
          calc 4 * I.u * (2 * I.D) = 4 * (I.u * 2) * I.D := by
                rw [← Nat.mul_assoc (4 * I.u) 2 I.D, Nat.mul_assoc 4 I.u 2]
            _ = 4 * (2 * I.u) * I.D := by rw [Nat.mul_comm I.u 2]
            _ = 8 * (I.D * I.u) := by
                rw [← Nat.mul_assoc 4 2 I.u, Nat.mul_assoc 8 I.u I.D, Nat.mul_comm I.u I.D]
        omega
      omega
    have hB_mul : (B4 + 4 * I.u) * (2 * I.D + I.u + S) ≤ 6 * I.a * (2 * I.D + I.u + S) :=
      Nat.mul_le_mul_right (2 * I.D + I.u + S) hBu
    rw [Nat.add_mul] at hB_mul
    omega
  have hcast : ((B4 * (2 * I.D + I.u + S) + 9 * I.D * (I.u + S) : Nat) : Rat) ≤
      ((3 * I.D * (2 * I.D + I.u + S) : Nat) : Rat) := rat_natCast_le hnat
  simpa [Rat.natCast_add, Rat.natCast_mul] using hcast

/-! ## 4. Unified derivation of eq. (8) and eq. (7) -/

private theorem margin_eq8 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {X y : Nat} (hX : 1 ≤ X) (hN_le_A : I.G + X ≤ I.A)
    (hs_lt : I.sAt (I.G + X - 1) < I.D) (hs_ge : I.D ≤ 2 * I.sAt (I.G + X - 1))
    (hN_le_nPlus : I.G + X ≤ I.nPlus)
    (hy : y ≤ I.t - I.C) (hwit : I.dAt (I.A + y - 1) ≤ 2 * I.D + I.u + y) :
    let N := I.G + X
    let V := I.A - N
    let Y := V + I.g + I.H
    let Δ := 2 * I.sAt (N - 1) - I.D
    let γ : Rat := (1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat)) -
      (3 * (V : Rat)) / (2 * (I.D : Rat))
    let η : Rat := 1 - (3 * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat)
    let θ : Rat := 1 - (3 * ((I.u + I.L + I.H + I.g : Nat) : Rat)) /
      ((2 * I.D + I.u + I.L + I.H + I.g : Nat) : Rat)
    (X : Rat) + (I.H : Rat) + 3 * I.beta * (I.q : Rat) +
      γ * (I.u : Rat) + η * (y : Rat) + θ * ((I.z - y : Nat) : Rat) ≤
      (4 * ((N - I.u : Nat) : Rat) * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat) := by
  dsimp only
  let N : Nat := I.G + X
  let V : Nat := I.A - N
  let Y : Nat := V + I.g + I.H
  let Δ : Nat := 2 * I.sAt (N - 1) - I.D
  let γ : Rat := (1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat)) -
    (3 * (V : Rat)) / (2 * (I.D : Rat))
  let η : Rat := 1 - (3 * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat)
  let θ : Rat := 1 - (3 * ((I.u + I.L + I.H + I.g : Nat) : Rat)) /
    ((2 * I.D + I.u + I.L + I.H + I.g : Nat) : Rat)
  change (X : Rat) + (I.H : Rat) + 3 * I.beta * (I.q : Rat) +
      γ * (I.u : Rat) + η * (y : Rat) + θ * ((I.z - y : Nat) : Rat) ≤
      (4 * ((N - I.u : Nat) : Rat) * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat)
  have h5 := I.master_ineq_eq5_full ha hP hy hwit
  have h5_3 := Rat.mul_le_mul_of_nonneg_left h5 (by decide : (0 : Rat) ≤ 3)
  have h3_ne : (3 : Rat) ≠ 0 := by decide
  rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add,
      rat_mul_div_cancel h3_ne, rat_mul_div_cancel h3_ne,
      ← Rat.mul_assoc 3 I.beta (I.q : Rat)] at h5_3
  have hL := I.three_mul_Lsum_ge ha (N := N) (by omega) (by omega) hN_le_A hs_lt hs_ge
  have hT := I.three_mul_tailSum_ge ha hP hy
  have hE := I.error_split_le ha (N := N) hN_le_nPlus hy
  let EΔ : Rat := (4 * ((N - I.u : Nat) : Rat) * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat)
  let cU : Rat := (1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat))
  let e1 : Rat := (3 * (V : Rat) * (I.u : Rat)) / (2 * (I.D : Rat))
  let e2 : Rat := (3 * (y : Rat) * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat)
  have hcomb :
      ((N : Rat) + (I.u : Rat) * cU - EΔ) +
      ((I.z - y : Nat) : Rat) * θ + 3 * I.beta * (I.q : Rat) + ((I.H + y : Nat) : Rat) ≤
      (I.G : Rat) + (e1 + e2) := by
    have h1 := rat_add_le_add hL hT
    have h2 := (Rat.add_le_add_right (c := 3 * I.beta * (I.q : Rat))).mpr h1
    have h3 := (Rat.add_le_add_right (c := ((I.H + y : Nat) : Rat))).mpr h2
    have h4 := (Rat.add_le_add_left (c := (I.G : Rat))).mpr hE
    exact Rat.le_trans h3 (Rat.le_trans h5_3 h4)
  have hN_cast : (N : Rat) = (I.G : Rat) + (X : Rat) := Rat.natCast_add I.G X
  have hHy_cast : ((I.H + y : Nat) : Rat) = (I.H : Rat) + (y : Rat) := Rat.natCast_add I.H y
  have hγu : γ * (I.u : Rat) = (I.u : Rat) * cU - e1 := by
    dsimp only [γ, cU, e1]
    rw [rat_sub_mul, Rat.mul_comm _ (I.u : Rat),
        Rat.mul_comm ((3 * (V : Rat)) / (2 * (I.D : Rat))) (I.u : Rat),
        rat_mul_div_assoc, Rat.mul_comm (I.u : Rat) (3 * (V : Rat))]
  have hηy : η * (y : Rat) = (y : Rat) - e2 := by
    dsimp only [η, e2]
    rw [rat_sub_mul, Rat.one_mul, Rat.mul_comm ((3 * ((Y + I.u : Nat) : Rat)) / _) (y : Rat),
        rat_mul_div_assoc, ← Rat.mul_assoc, Rat.mul_comm (y : Rat) 3]
  have hadd := (Rat.add_le_add_right (c := EΔ)).mpr hcomb
  have hre_lhs :
      ((N : Rat) + (I.u : Rat) * cU - EΔ) + ((I.z - y : Nat) : Rat) * θ +
        3 * I.beta * (I.q : Rat) + ((I.H + y : Nat) : Rat) + EΔ =
      (I.G : Rat) + ((X : Rat) + (I.H : Rat) + 3 * I.beta * (I.q : Rat) +
        γ * (I.u : Rat) + η * (y : Rat) + θ * ((I.z - y : Nat) : Rat)) + (e1 + e2) := by
    rw [hN_cast, hHy_cast, hγu, hηy, Rat.mul_comm θ ((I.z - y : Nat) : Rat)]
    have halg : ∀ G X uC eD tz bq H y e1 e2 : Rat,
        (G + X + uC - eD) + tz + bq + (H + y) + eD =
        G + (X + H + bq + (uC - e1) + (y - e2) + tz) + (e1 + e2) := by
      intro G X uC eD tz bq H y e1 e2
      have step1 : (G + X + uC - eD) + tz + bq + (H + y) + eD =
          G + X + uC + tz + bq + H + y := by
        rw [Rat.sub_eq_add_neg, Rat.add_assoc (G + X + uC) (-eD) tz, Rat.add_comm (-eD) tz,
            ← Rat.add_assoc (G + X + uC) tz (-eD),
            Rat.add_assoc (G + X + uC + tz) (-eD) bq, Rat.add_comm (-eD) bq,
            ← Rat.add_assoc (G + X + uC + tz) bq (-eD),
            Rat.add_assoc (G + X + uC + tz + bq) (-eD) (H + y), Rat.add_comm (-eD) (H + y),
            ← Rat.add_assoc (G + X + uC + tz + bq) (H + y) (-eD),
            Rat.add_assoc _ (-eD) eD, Rat.neg_add_cancel, Rat.add_zero, ← Rat.add_assoc]
      have step2 : G + (X + H + bq + (uC - e1) + (y - e2) + tz) + (e1 + e2) =
          G + X + uC + tz + bq + H + y := by
        have hce : (X + H + bq + (uC - e1) + (y - e2) + tz) + (e1 + e2) =
            X + H + bq + uC + y + tz := by
          rw [Rat.sub_eq_add_neg uC e1, Rat.sub_eq_add_neg y e2,
              ← Rat.add_assoc (X + H + bq) uC (-e1),
              Rat.add_assoc (X + H + bq + uC) (-e1) (y + -e2),
              Rat.add_comm (-e1) (y + -e2),
              ← Rat.add_assoc (X + H + bq + uC) (y + -e2) (-e1),
              ← Rat.add_assoc (X + H + bq + uC) y (-e2),
              Rat.add_assoc (X + H + bq + uC + y) (-e2) (-e1),
              Rat.add_assoc (X + H + bq + uC + y) (-e2 + -e1) tz,
              Rat.add_comm (-e2 + -e1) tz,
              ← Rat.add_assoc (X + H + bq + uC + y) tz (-e2 + -e1),
              Rat.add_assoc (X + H + bq + uC + y + tz) (-e2 + -e1) (e1 + e2),
              Rat.add_comm (-e2) (-e1), Rat.add_assoc (-e1) (-e2) (e1 + e2),
              Rat.add_comm e1 e2, ← Rat.add_assoc (-e2) e2 e1, Rat.neg_add_cancel, Rat.zero_add,
              Rat.neg_add_cancel, Rat.add_zero]
        rw [Rat.add_assoc G, hce,
            ← Rat.add_assoc G (X + H + bq + uC + y) tz,
            ← Rat.add_assoc G (X + H + bq + uC) y,
            ← Rat.add_assoc G (X + H + bq) uC,
            ← Rat.add_assoc G (X + H) bq,
            ← Rat.add_assoc G X H]
        have hperm : ∀ a H bq uC y tz : Rat,
            a + H + bq + uC + y + tz = a + uC + tz + bq + H + y := by
          intro a H bq uC y tz
          rw [Rat.add_assoc a H bq, Rat.add_assoc a (H + bq) uC, Rat.add_comm (H + bq) uC,
              ← Rat.add_assoc a uC (H + bq), Rat.add_assoc (a + uC) (H + bq) y,
              Rat.add_assoc (a + uC) (H + bq + y) tz, Rat.add_comm (H + bq + y) tz,
              ← Rat.add_assoc (a + uC) tz (H + bq + y),
              ← Rat.add_assoc (a + uC + tz) (H + bq) y,
              Rat.add_comm H bq, ← Rat.add_assoc (a + uC + tz) bq H]
        exact hperm (G + X) H bq uC y tz
      rw [step1, step2]
    exact halg _ _ _ _ _ _ _ _ _ _
  have hre_rhs : (I.G : Rat) + (e1 + e2) + EΔ = (I.G : Rat) + EΔ + (e1 + e2) := by
    rw [Rat.add_assoc (I.G : Rat) (e1 + e2) EΔ, Rat.add_comm (e1 + e2) EΔ, ← Rat.add_assoc]
  rw [hre_lhs, hre_rhs] at hadd
  have h1 := (Rat.add_le_add_right (c := e1 + e2)).mp hadd
  exact (Rat.add_le_add_left (c := (I.G : Rat))).mp h1

private theorem margin_eq7_core (I : ReducedInput)
    (ha : I.a < 2 * I.t) (hP : 0 < I.P) {i1 : Nat} (hi1 : 1 ≤ i1)
    (hN_le_A : I.G + (2 * i1 - 1) ≤ I.A)
    (hs_lt : I.sAt (I.G + (2 * i1 - 1) - 1) < I.D) :
    2 * (I.D - I.sAt (I.G + (2 * i1 - 1) - 1)) + 2 * i1 + I.U + 2 * I.q + 2 * I.H ≤ I.D := by
  let X : Nat := 2 * i1 - 1
  let N : Nat := I.G + X
  let V : Nat := I.A - N
  let Y : Nat := V + I.g + I.H
  let B4 : Nat := 4 * I.G + 3 * X - 4 * I.u - I.H
  have hX_pos : 1 ≤ X := by dsimp only [X]; omega
  have hi1_le_X : i1 ≤ X := by dsimp only [X]; omega
  have hA_le_at := I.A_le_at ha
  have hN1_at : N - 1 < I.a + I.t := by dsimp only [N, X] at *; omega
  have hs_ge : I.D ≤ 2 * I.sAt (N - 1) :=
    I.sAt_ge_half_D_after_G ha hP (by dsimp only [N, X]; omega) hN1_at
  let Δ : Nat := 2 * I.sAt (N - 1) - I.D
  have hN_le_nPlus : N ≤ I.nPlus := by
    have hs_eq : I.sAt (N - 1) = I.s ⟨N - 1, hN1_at⟩ := by unfold sAt; rw [dite_eq_left hN1_at]
    have hd_eq : I.dVal ⟨N - 1, hN1_at⟩ = I.D + I.s ⟨N - 1, hN1_at⟩ :=
      I.hs_eq_sub_of_lt ⟨N - 1, hN1_at⟩ (by dsimp only [N, X] at *; omega)
    have hd_le : I.dAt (N - 1) ≤ 2 * I.D := by
      unfold dAt; rw [dite_eq_left hN1_at]; dsimp only [N, X] at *; omega
    have hlt := (I.nPlus_iff ha (N - 1) (by dsimp only [N, X] at *; omega)).mp hd_le
    omega
  -- Structural bounds
  have hB4s := I.B4_struct ha hP hX_pos hN_le_A
  have hB4_pos : 0 < B4 := hB4s.1
  have hB4_Nu : B4 + (X + I.H) = 4 * (N - I.u) := hB4s.2.2.1
  have hB4_6a : B4 + 3 * V + 4 * I.u + 6 * I.H ≤ 6 * I.a := hB4s.2.2.2
  have hY_2a : Y ≤ 2 * I.a := I.Y_le_two_a ha hP hX_pos hN_le_A
  have hLHg := I.two_LHg_le_three_a ha hP
  -- Witness `y` and eq. (8)
  rcases I.exists_C_witness ha hP with ⟨y, hy, _, _, hwit⟩
  have heq8 := I.margin_eq8 ha hP hX_pos hN_le_A hs_lt hs_ge hN_le_nPlus hy hwit
  -- Coefficient bounds (eq. (9))
  have hγ := I.coeff_gamma_bound (B4 := B4) (V := V) (by omega) (by dsimp only [Y] at hY_2a; omega)
  have hη := I.coeff_eta_bound (B4 := B4) (V := V) hY_2a hB4_6a
  have hθ := I.coeff_theta_bound (B4 := B4) hLHg (by omega)
  have hU_le : I.U ≤ I.u + y + (I.z - y) := by unfold U; omega
  have hU_term : (B4 : Rat) / (3 * (I.D : Rat)) * (I.U : Rat) ≤
      ((1 : Rat) / 2 + (3 * (I.a : Rat)) / (2 * ((I.D + I.a : Nat) : Rat)) -
          (3 * (V : Rat)) / (2 * (I.D : Rat))) * (I.u : Rat) +
        (1 - (3 * ((Y + I.u : Nat) : Rat)) / ((2 * I.D + I.u : Nat) : Rat)) * (y : Rat) +
        (1 - (3 * ((I.u + I.L + I.H + I.g : Nat) : Rat)) /
          ((2 * I.D + I.u + I.L + I.H + I.g : Nat) : Rat)) * ((I.z - y : Nat) : Rat) := by
    have hD_pos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
    have hcoeff_nn : (0 : Rat) ≤ (B4 : Rat) / (3 * (I.D : Rat)) :=
      rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) hD_pos)
    have h1 := Rat.mul_le_mul_of_nonneg_left (rat_natCast_le hU_le) hcoeff_nn
    rw [Rat.natCast_add, Rat.natCast_add, Rat.mul_add, Rat.mul_add] at h1
    have ht1 := Rat.mul_le_mul_of_nonneg_right hγ (Rat.natCast_nonneg (a := I.u))
    have ht2 := Rat.mul_le_mul_of_nonneg_right hη (Rat.natCast_nonneg (a := y))
    have ht3 := Rat.mul_le_mul_of_nonneg_right hθ (Rat.natCast_nonneg (a := I.z - y))
    have hadd_eq : ((I.u + (I.L + I.H + I.g) : Nat) : Rat) = ((I.u + I.L + I.H + I.g : Nat) : Rat) := by
      congr 1; omega
    have hden_eq : ((2 * I.D + I.u + (I.L + I.H + I.g) : Nat) : Rat) =
        ((2 * I.D + I.u + I.L + I.H + I.g : Nat) : Rat) := by
      congr 1; omega
    rw [hadd_eq, hden_eq] at ht3
    exact Rat.le_trans h1 (rat_add_le_add (rat_add_le_add ht1 ht2) ht3)
  -- Substitute `hU_term` into `heq8`
  have hmain : (X : Rat) + (I.H : Rat) + 3 * I.beta * (I.q : Rat) +
      (B4 : Rat) / (3 * (I.D : Rat)) * (I.U : Rat) ≤
      (4 * ((N - I.u : Nat) : Rat) * (Δ : Rat)) / ((3 * I.D + Δ : Nat) : Rat) := by
    have hstep := (Rat.add_le_add_left (c := (X : Rat) + (I.H : Rat) + 3 * I.beta * (I.q : Rat))).mpr hU_term
    rw [← Rat.add_assoc ((X : Rat) + (I.H : Rat) + 3 * I.beta * (I.q : Rat)),
        ← Rat.add_assoc ((X : Rat) + (I.H : Rat) + 3 * I.beta * (I.q : Rat))] at hstep
    exact Rat.le_trans hstep heq8
  -- Multiply by `3 * D + Δ > 0`
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have hden_pos : (0 : Rat) < ((3 * I.D + Δ : Nat) : Rat) := rat_natCast_pos (by omega)
  have hden_ne : ((3 * I.D + Δ : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  have h3D_ne : 3 * (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos (by decide) hD_rpos)
  have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
  have hmul := Rat.mul_le_mul_of_nonneg_right hmain (Rat.le_of_lt hden_pos)
  rw [rat_div_mul_cancel hden_ne] at hmul
  have h3D_le_den : 3 * (I.D : Rat) ≤ ((3 * I.D + Δ : Nat) : Rat) := by
    have hc := rat_natCast_le (by omega : 3 * I.D ≤ 3 * I.D + Δ)
    simpa [Rat.natCast_mul] using hc
  -- Lower bound each term on LHS * (3D + Δ)
  have hbq_ge : 18 * (I.a : Rat) * (I.q : Rat) ≤
      3 * I.beta * (I.q : Rat) * ((3 * I.D + Δ : Nat) : Rat) := by
    have hbq_nn : (0 : Rat) ≤ 3 * I.beta * (I.q : Rat) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) I.beta_nonneg) Rat.natCast_nonneg
    have h1 := Rat.mul_le_mul_of_nonneg_left h3D_le_den hbq_nn
    have hbeta := I.beta_ge
    have h2 : 3 * ((2 * (I.a : Rat)) / (I.D : Rat)) * (I.q : Rat) * (3 * (I.D : Rat)) ≤
        3 * I.beta * (I.q : Rat) * (3 * (I.D : Rat)) := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hbeta (by decide : (0 : Rat) ≤ 3)
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 (Rat.natCast_nonneg (a := I.q))
      exact Rat.mul_le_mul_of_nonneg_right hm2 (Rat.le_of_lt (Rat.mul_pos (by decide) hD_rpos))
    have heq : 3 * ((2 * (I.a : Rat)) / (I.D : Rat)) * (I.q : Rat) * (3 * (I.D : Rat)) =
        18 * (I.a : Rat) * (I.q : Rat) := by
      have h32 : (3 : Rat) * 2 = 6 := rat_mul_nat_eq 3 2 6 (by omega)
      have h63 : (6 : Rat) * 3 = 18 := rat_mul_nat_eq 6 3 18 (by omega)
      rw [Rat.mul_comm 3 (I.D : Rat),
          rat_mul_right_comm (3 * ((2 * (I.a : Rat)) / (I.D : Rat))) (I.q : Rat) ((I.D : Rat) * 3),
          ← Rat.mul_assoc (3 * ((2 * (I.a : Rat)) / (I.D : Rat))) (I.D : Rat) 3,
          Rat.mul_assoc 3 ((2 * (I.a : Rat)) / (I.D : Rat)) (I.D : Rat),
          rat_div_mul_cancel hD_ne, ← Rat.mul_assoc 3 2 (I.a : Rat), h32,
          rat_mul_right_comm 6 (I.a : Rat) 3, h63]
    rw [heq] at h2
    exact Rat.le_trans h2 h1
  have hU_ge : (B4 : Rat) * (I.U : Rat) ≤
      (B4 : Rat) / (3 * (I.D : Rat)) * (I.U : Rat) * ((3 * I.D + Δ : Nat) : Rat) := by
    have hnn : (0 : Rat) ≤ (B4 : Rat) / (3 * (I.D : Rat)) * (I.U : Rat) :=
      Rat.mul_nonneg (rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) hD_rpos)) Rat.natCast_nonneg
    have h1 := Rat.mul_le_mul_of_nonneg_left h3D_le_den hnn
    have heq : (B4 : Rat) / (3 * (I.D : Rat)) * (I.U : Rat) * (3 * (I.D : Rat)) =
        (B4 : Rat) * (I.U : Rat) := by
      rw [rat_mul_right_comm, rat_div_mul_cancel h3D_ne]
    rwa [heq] at h1
  have hXH_eq : ((X : Rat) + (I.H : Rat)) * ((3 * I.D + Δ : Nat) : Rat) =
      3 * (I.D : Rat) * ((X + I.H : Nat) : Rat) + ((X + I.H : Nat) : Rat) * (Δ : Rat) := by
    have h3D : ((3 * I.D : Nat) : Rat) = 3 * (I.D : Rat) := by simp [Rat.natCast_mul]
    rw [← Rat.natCast_add X I.H, Rat.natCast_add (3 * I.D) Δ, h3D,
        Rat.mul_add, Rat.mul_comm ((X + I.H : Nat) : Rat) (3 * (I.D : Rat))]
  rw [Rat.add_mul, Rat.add_mul, hXH_eq] at hmul
  have hcomb2 : 3 * (I.D : Rat) * ((X + I.H : Nat) : Rat) +
      ((X + I.H : Nat) : Rat) * (Δ : Rat) +
      18 * (I.a : Rat) * (I.q : Rat) + (B4 : Rat) * (I.U : Rat) ≤
      4 * ((N - I.u : Nat) : Rat) * (Δ : Rat) := by
    have h1 := (Rat.add_le_add_left (c := 3 * (I.D : Rat) * ((X + I.H : Nat) : Rat) +
      ((X + I.H : Nat) : Rat) * (Δ : Rat))).mpr hbq_ge
    have h2 := rat_add_le_add h1 hU_ge
    exact Rat.le_trans h2 hmul
  -- Convert directly to Nat!
  have hnat_main : 3 * I.D * (X + I.H) + (X + I.H) * Δ + 18 * I.a * I.q + B4 * I.U ≤
      4 * (N - I.u) * Δ := by
    have hcast : ((3 * I.D * (X + I.H) + (X + I.H) * Δ + 18 * I.a * I.q + B4 * I.U : Nat) : Rat) ≤
        ((4 * (N - I.u) * Δ : Nat) : Rat) := by
      simpa [Rat.natCast_add, Rat.natCast_mul] using hcomb2
    exact_mod_cast hcast
  -- Cancel `(X + H) * Δ` using `4 * (N - u) = B4 + (X + H)`
  have h4Nu : 4 * (N - I.u) * Δ = B4 * Δ + (X + I.H) * Δ := by
    rw [← hB4_Nu, Nat.add_mul]
  have hB4_Delta : 3 * I.D * (X + I.H) + 18 * I.a * I.q + B4 * I.U ≤ B4 * Δ := by
    rw [h4Nu] at hnat_main; omega
  -- Compare `B4 * (2 * i1 + U + 2 * q + 2 * H)` with `3 * D * (X + H) + 18 * a * q + B4 * U`
  have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
  have h2B4_le_12a : 2 * B4 ≤ 12 * I.a := by omega
  have h2B4_le_3D : 2 * B4 ≤ 3 * I.D := by omega
  have hterm_iH : B4 * (2 * i1 + 2 * I.H) ≤ 3 * I.D * (X + I.H) := by
    have h1 : B4 * (2 * i1 + 2 * I.H) ≤ B4 * (2 * (X + I.H)) :=
      Nat.mul_le_mul_left B4 (by omega)
    have h2 : B4 * (2 * (X + I.H)) = (2 * B4) * (X + I.H) := by
      rw [← Nat.mul_assoc, Nat.mul_comm B4 2]
    have h3 : (2 * B4) * (X + I.H) ≤ (3 * I.D) * (X + I.H) :=
      Nat.mul_le_mul_right (X + I.H) h2B4_le_3D
    omega
  have hterm_q : B4 * (2 * I.q) ≤ 18 * I.a * I.q := by
    have h1 : B4 * (2 * I.q) = (2 * B4) * I.q := by
      rw [← Nat.mul_assoc, Nat.mul_comm B4 2]
    have h2 : (2 * B4) * I.q ≤ (18 * I.a) * I.q :=
      Nat.mul_le_mul_right I.q (by omega)
    omega
  have hB4_final : B4 * (2 * i1 + I.U + 2 * I.q + 2 * I.H) ≤ B4 * Δ := by
    have hexp : B4 * (2 * i1 + I.U + 2 * I.q + 2 * I.H) =
        B4 * (2 * i1 + 2 * I.H) + B4 * (2 * I.q) + B4 * I.U := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      congr 1; omega
    omega
  have hle_Delta : 2 * i1 + I.U + 2 * I.q + 2 * I.H ≤ Δ :=
    Nat.le_of_mul_le_mul_left hB4_final hB4_pos
  dsimp only [Δ, N, X] at hle_Delta hs_ge
  omega

/-! ## 5. Exported margin theorems (eq. (7)) -/

/-- Eq. (7) for every positive pair `i < I.P` (`0 < I.pairA i`):
`2 * A_i + 2 * (i + 1) + U + 2 * q + 2 * H ≤ D`, i.e., `D/2 - A_i ≥ (i + 1) + U/2 + q + H`. -/
theorem margin_eq7_pair (I : ReducedInput)
    (ha : I.a < 2 * I.t) (hP : 0 < I.P) {i : Nat} (hi : i < I.P) (hpos : 0 < I.pairA i) :
    2 * I.pairA i + 2 * (i + 1) + I.U + 2 * I.q + 2 * I.H ≤ I.D := by
  have hA := I.A_eq ha
  have hidx : I.G + (2 * (i + 1) - 1) - 1 = I.G + 2 * i := by omega
  have hN : I.G + (2 * (i + 1) - 1) ≤ I.A := by omega
  have hs : I.sAt (I.G + (2 * (i + 1) - 1) - 1) < I.D := by
    rw [hidx]; unfold pairA at hpos; omega
  have hcore := I.margin_eq7_core ha hP (i1 := i + 1) (by omega) hN hs
  rw [hidx] at hcore
  exact hcore

/-- Eq. (7) for `i = P + 1` when `H > 0` and `s_{A - H} < D` (0-indexed `A - H` = 1-indexed `A - H + 1`):
`2 * (D - s_{A - H}) + 2 * (P + 1) + U + 2 * q + 2 * H ≤ D`. -/
theorem margin_eq7_cross_head (I : ReducedInput)
    (ha : I.a < 2 * I.t) (hP : 0 < I.P) (hH : 0 < I.H) (hs : I.sAt (I.A - I.H) < I.D) :
    2 * (I.D - I.sAt (I.A - I.H)) + 2 * (I.P + 1) + I.U + 2 * I.q + 2 * I.H ≤ I.D := by
  have hA := I.A_eq ha
  have hidx : I.G + (2 * (I.P + 1) - 1) - 1 = I.A - I.H := by omega
  have hN : I.G + (2 * (I.P + 1) - 1) ≤ I.A := by omega
  have hs' : I.sAt (I.G + (2 * (I.P + 1) - 1) - 1) < I.D := by rwa [hidx]
  have hcore := I.margin_eq7_core ha hP (i1 := I.P + 1) (by omega) hN hs'
  rwa [hidx] at hcore

/-- Corollary of `margin_eq7_cross_head` for any positive crossing `j < H` (`0 < crossB j`):
`2 * crossB j + 2 * (P + 1) + U + 2 * q + 2 * H ≤ D`. -/
theorem margin_eq7_crossB (I : ReducedInput)
    (ha : I.a < 2 * I.t) (hP : 0 < I.P) {j : Nat} (hj : j < I.H) (hpos : 0 < I.crossB j) :
    2 * I.crossB j + 2 * (I.P + 1) + I.U + 2 * I.q + 2 * I.H ≤ I.D := by
  have hH : 0 < I.H := by omega
  have hA := I.A_eq ha
  have hle_idx : I.A - I.H ≤ I.A - 1 - j := by omega
  have hsort : I.sAt (I.A - I.H) ≤ I.sAt (I.A - 1 - j) := I.sAt_sorted hle_idx
  unfold crossB at hpos ⊢
  have hs : I.sAt (I.A - I.H) < I.D := by omega
  have hhead := I.margin_eq7_cross_head ha hP hH hs
  omega

end ReducedInput

end Pinwheel.ThreeVisits.ShiftedGuards
