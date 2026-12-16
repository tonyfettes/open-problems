import Pinwheel.ThreeVisits.ShiftedGuards.Margins
import Pinwheel.ThreeVisits.ShiftedGuards.CrossingsP0

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Crossing columns for `P > 0` and unified crossing bounds

Completes Section 5 ("The crossing columns") of `shifted_guards.md`:
- Explicit formula `crossX_eq_max_pos`, upper bounds `crossX_le_half_pos` and
  `crossX_le_sub_pos`, and long first-wait bound `cross_long_wait_pos` for `P > 0`.
- Unified crossing bounds `crossX_le_sub`, `crossX_le_D`, `crossX_pos`, and
  `cross_long_wait` valid for all `P`.
-/

/-! ## Private `Rat` helpers -/

private theorem rat_sub_self_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_sub_self_zero (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_not_le_of_lt {a b : Rat} (h : a < b) : ¬ (b ≤ a) := by
  intro hle
  exact Rat.lt_irrefl (rat_lt_of_lt_of_le h hle)

private theorem rat_div_lt_iff {a b c : Rat} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have hne : b ≠ 0 := rat_ne_zero_of_pos hb
  constructor
  · intro h
    have hm := Rat.mul_lt_mul_of_pos_right h hb
    rwa [rat_div_mul_cancel hne] at hm
  · intro h
    have hm := Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr hb)
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one, ← Rat.div_def] at hm

private theorem rat_frac_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  rw [rat_div_le_iff (rat_natCast_pos hb), Rat.mul_comm ((c : Rat) / (d : Rat)),
      rat_mul_div_assoc, rat_le_div_iff (rat_natCast_pos hd)]
  have hcast : ((a * d : Nat) : Rat) ≤ ((c * b : Nat) : Rat) := rat_natCast_le h
  rw [Rat.mul_comm (b : Rat) (c : Rat)]
  simpa [Rat.natCast_mul] using hcast

private theorem rat_one_sub_frac {a b c : Nat} (hb : 0 < b) (h : a + c = b) :
    (1 : Rat) - (a : Rat) / (b : Rat) = (c : Rat) / (b : Rat) := by
  have hbne : (b : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hb)
  have hadd : (c : Rat) / (b : Rat) + (a : Rat) / (b : Rat) = 1 := by
    rw [← rat_add_div, ← Rat.natCast_add, Nat.add_comm c a, h, Rat.div_def, Rat.mul_inv_cancel _ hbne]
  rw [← hadd, rat_sub_self_cancel]

private theorem rat_frac_sub_eq {a b c d e f : Nat} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (e * d + c * f) * b = a * (d * f)) :
    (a : Rat) / (b : Rat) - (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat) := by
  have hbd : (0 : Rat) < (f : Rat) * (d : Rat) * (b : Rat) :=
    Rat.mul_pos (Rat.mul_pos (rat_natCast_pos hf) (rat_natCast_pos hd)) (rat_natCast_pos hb)
  have hbdne : (f : Rat) * (d : Rat) * (b : Rat) ≠ 0 := rat_ne_zero_of_pos hbd
  have hfne : (f : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hf)
  have hdne : (d : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hd)
  have hbne : (b : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hb)
  have hmul : ((e : Rat) / (f : Rat) + (c : Rat) / (d : Rat)) * ((f : Rat) * (d : Rat) * (b : Rat)) =
      ((a : Rat) / (b : Rat)) * ((f : Rat) * (d : Rat) * (b : Rat)) := by
    rw [Rat.add_mul]
    have h1 : (e : Rat) / (f : Rat) * ((f : Rat) * (d : Rat) * (b : Rat)) =
        ((e * d * b : Nat) : Rat) := by
      rw [Rat.mul_assoc (f : Rat), ← Rat.mul_assoc ((e : Rat) / (f : Rat)) (f : Rat),
          rat_div_mul_cancel hfne, ← Rat.mul_assoc, Rat.natCast_mul, Rat.natCast_mul]
    have h2 : (c : Rat) / (d : Rat) * ((f : Rat) * (d : Rat) * (b : Rat)) =
        ((c * f * b : Nat) : Rat) := by
      rw [Rat.mul_comm (f : Rat) (d : Rat), Rat.mul_assoc (d : Rat),
          ← Rat.mul_assoc ((c : Rat) / (d : Rat)) (d : Rat),
          rat_div_mul_cancel hdne, ← Rat.mul_assoc, Rat.natCast_mul, Rat.natCast_mul]
    have h3 : (a : Rat) / (b : Rat) * ((f : Rat) * (d : Rat) * (b : Rat)) =
        ((a * (d * f) : Nat) : Rat) := by
      rw [Rat.mul_comm ((f : Rat) * (d : Rat)) (b : Rat), ← Rat.mul_assoc,
          rat_div_mul_cancel hbne, Rat.mul_comm (f : Rat) (d : Rat),
          Rat.natCast_mul, Rat.natCast_mul]
    rw [h1, h2, h3, ← Rat.natCast_add, ← Nat.add_mul, h]
  have hadd : (e : Rat) / (f : Rat) + (c : Rat) / (d : Rat) = (a : Rat) / (b : Rat) := by
    have hinv := congrArg (· * ((f : Rat) * (d : Rat) * (b : Rat))⁻¹) hmul
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hbdne, Rat.mul_one,
         Rat.mul_assoc, Rat.mul_inv_cancel _ hbdne, Rat.mul_one] at hinv
  rw [← hadd, rat_sub_self_cancel]

private theorem rat_sub_lt_sub_left {a b : Rat} (h : a < b) (c : Rat) : c - b < c - a := by
  have h1 := (Rat.add_lt_add_right (c := c - b - a)).mpr h
  have hl : a + (c - b - a) = c - b := by
    rw [Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  have hr : b + (c - b - a) = c - a := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc b (c + -b) (-a),
        Rat.add_comm c (-b), ← Rat.add_assoc b (-b) c, Rat.add_neg_cancel, Rat.zero_add,
        ← Rat.sub_eq_add_neg]
  rwa [hl, hr] at h1

namespace ReducedInput

/-! ## Private `ReducedInput` helpers -/

private theorem H_pos_identities_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hH : 0 < I.H) :
    I.w = 0 ∧ I.C = I.P ∧ I.A = I.a + I.P ∧ I.g = I.a - I.P ∧
    I.G = I.a - I.H - I.P ∧ I.P < I.a ∧ I.H ≤ I.a := by
  have hCH := I.C_add_H_le_t ha
  have hCw := I.C_ge_w
  have hPm := I.P_le_m ha
  have ht := I.ht_le
  dsimp only [H, w, P, A, g, G, m] at *
  omega

private theorem two_crossB_le_D_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {j : Nat} (hj : j < I.H) : 2 * I.crossB j ≤ I.D := by
  have hA := I.A_eq ha
  have hA_at := I.A_le_at ha
  have hge := I.sAt_ge_half_D_after_G ha hP (k := I.A - 1 - j) (by omega) (by omega)
  unfold crossB
  omega

private theorem cross_long_wait_pos_coeffs (I : ReducedInput) (hPa : I.P < I.a)
    {E : Nat} (hE_ge : 2 * I.D ≤ E) (hE_lt : 4 * I.a * E < (11 * I.a - I.P) * I.D) :
    let δ : Rat := 1 - (2 * (I.D : Rat)) / (E : Rat)
    let c : Rat := ((I.a + I.P : Nat) : Rat) / (2 * (I.D : Rat))
    (0 : Rat) ≤ δ ∧ c < 1 - 3 * δ ∧ c ≤ (1 : Rat) / 2 - δ ∧ c ≤ I.beta := by
  intro δ c
  have hD_pos : 0 < I.D := I.hD_pos
  have ha_pos : 0 < I.a := I.ha_pos
  have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have h2D_rpos : (0 : Rat) < 2 * (I.D : Rat) := Rat.mul_pos (by decide) hD_rpos
  have hE_rpos : (0 : Rat) < (E : Rat) := rat_natCast_pos (by omega)
  have hden_pos : 0 < 11 * I.a - I.P := by omega
  have hδ_nn : (0 : Rat) ≤ δ := by
    have hle1 : (2 * (I.D : Rat)) / (E : Rat) ≤ 1 := by
      rw [rat_div_le_iff hE_rpos, Rat.one_mul]
      have hcast : ((2 * I.D : Nat) : Rat) ≤ (E : Rat) := rat_natCast_le hE_ge
      simpa [Rat.natCast_mul] using hcast
    have hsub := rat_sub_le_sub_left hle1 1
    rwa [rat_sub_self_zero] at hsub
  have hδ_lt : δ < ((3 * I.a - I.P : Nat) : Rat) / ((11 * I.a - I.P : Nat) : Rat) := by
    have hrat_lt : ((8 * I.a : Nat) : Rat) / ((11 * I.a - I.P : Nat) : Rat) <
        (2 * (I.D : Rat)) / (E : Rat) := by
      rw [rat_lt_div_iff hE_rpos, Rat.mul_comm (((8 * I.a : Nat) : Rat) / _),
          rat_mul_div_assoc, rat_div_lt_iff (rat_natCast_pos hden_pos)]
      have hnat : 8 * I.a * E < 2 * I.D * (11 * I.a - I.P) := by
        have h1 : 8 * I.a * E = 2 * (4 * I.a * E) := by
          rw [← Nat.mul_assoc 2 (4 * I.a) E, ← Nat.mul_assoc 2 4 I.a]
        have h2 : 2 * I.D * (11 * I.a - I.P) = 2 * ((11 * I.a - I.P) * I.D) := by
          rw [Nat.mul_assoc 2 I.D, Nat.mul_comm I.D]
        rw [h1, h2]; omega
      have hcast : ((8 * I.a * E : Nat) : Rat) < ((2 * I.D * (11 * I.a - I.P) : Nat) : Rat) :=
        rat_natCast_lt hnat
      have hl : (E : Rat) * ((8 * I.a : Nat) : Rat) = ((8 * I.a * E : Nat) : Rat) := by
        rw [Rat.mul_comm, ← Rat.natCast_mul]
      have hr : 2 * (I.D : Rat) * ((11 * I.a - I.P : Nat) : Rat) =
          ((2 * I.D * (11 * I.a - I.P) : Nat) : Rat) := by
        simp [Rat.natCast_mul]
      rwa [hl, hr]
    have hsub := rat_sub_lt_sub_left hrat_lt 1
    have h1sub : (1 : Rat) - ((8 * I.a : Nat) : Rat) / ((11 * I.a - I.P : Nat) : Rat) =
        ((3 * I.a - I.P : Nat) : Rat) / ((11 * I.a - I.P : Nat) : Rat) :=
      rat_one_sub_frac hden_pos (by omega)
    rwa [h1sub] at hsub
  have hc_le_8a : c ≤ ((I.a + I.P : Nat) : Rat) / ((8 * I.a : Nat) : Rat) := by
    have h2D_cast : 2 * (I.D : Rat) = ((2 * I.D : Nat) : Rat) := by simp [Rat.natCast_mul]
    dsimp only [c]; rw [h2D_cast]
    apply rat_frac_le (by omega) (by omega)
    exact Nat.mul_le_mul_left (I.a + I.P) (by omega : 8 * I.a ≤ 2 * I.D)
  have hc_k : c < 1 - 3 * δ := by
    have h3δ : 3 * δ < ((3 * (3 * I.a - I.P) : Nat) : Rat) / ((11 * I.a - I.P : Nat) : Rat) := by
      have hm := Rat.mul_lt_mul_of_pos_left hδ_lt (by decide : (0 : Rat) < 3)
      rw [rat_mul_div_assoc] at hm
      simpa [Rat.natCast_mul] using hm
    have hsub := rat_sub_lt_sub_left h3δ 1
    have h1sub : (1 : Rat) - ((3 * (3 * I.a - I.P) : Nat) : Rat) / ((11 * I.a - I.P : Nat) : Rat) =
        ((2 * (I.a + I.P) : Nat) : Rat) / ((11 * I.a - I.P : Nat) : Rat) :=
      rat_one_sub_frac hden_pos (by omega)
    rw [h1sub] at hsub
    have hfrac : ((I.a + I.P : Nat) : Rat) / ((8 * I.a : Nat) : Rat) ≤
        ((2 * (I.a + I.P) : Nat) : Rat) / ((11 * I.a - I.P : Nat) : Rat) := by
      apply rat_frac_le (by omega) hden_pos
      have h1 : 2 * (I.a + I.P) * (8 * I.a) = (I.a + I.P) * (16 * I.a) := by
        calc 2 * (I.a + I.P) * (8 * I.a) = (I.a + I.P) * 2 * (8 * I.a) := by rw [Nat.mul_comm 2]
          _ = (I.a + I.P) * (2 * (8 * I.a)) := Nat.mul_assoc _ _ _
          _ = (I.a + I.P) * (16 * I.a) := by congr 1; omega
      rw [h1]
      exact Nat.mul_le_mul_left (I.a + I.P) (by omega)
    exact rat_lt_of_le_of_lt (Rat.le_trans hc_le_8a hfrac) hsub
  have hc_u : c ≤ (1 : Rat) / 2 - δ := by
    have hsub := rat_sub_le_sub_left (Rat.le_of_lt hδ_lt) ((1 : Rat) / 2)
    have hhalf_sub : (1 : Rat) / 2 - ((3 * I.a - I.P : Nat) : Rat) / ((11 * I.a - I.P : Nat) : Rat) =
        ((5 * I.a + I.P : Nat) : Rat) / ((2 * (11 * I.a - I.P) : Nat) : Rat) := by
      apply rat_frac_sub_eq (a := 1) (b := 2) (by omega) hden_pos (by omega)
      have h1 : (5 * I.a + I.P) * (11 * I.a - I.P) + (3 * I.a - I.P) * (2 * (11 * I.a - I.P)) =
          (5 * I.a + I.P + 2 * (3 * I.a - I.P)) * (11 * I.a - I.P) := by
        rw [← Nat.mul_assoc (3 * I.a - I.P) 2 (11 * I.a - I.P),
            Nat.mul_comm (3 * I.a - I.P) 2, ← Nat.add_mul]
      rw [h1]
      have h2 : 5 * I.a + I.P + 2 * (3 * I.a - I.P) = 11 * I.a - I.P := by omega
      rw [h2, Nat.one_mul, Nat.mul_assoc (11 * I.a - I.P) (11 * I.a - I.P) 2,
          Nat.mul_comm (11 * I.a - I.P) 2]
    rw [hhalf_sub] at hsub
    have hfrac : ((I.a + I.P : Nat) : Rat) / ((8 * I.a : Nat) : Rat) ≤
        ((5 * I.a + I.P : Nat) : Rat) / ((2 * (11 * I.a - I.P) : Nat) : Rat) := by
      apply rat_frac_le (by omega) (by omega)
      have h1 : (I.a + I.P) * (2 * (11 * I.a - I.P)) ≤ (I.a + I.P) * (22 * I.a) :=
        Nat.mul_le_mul_left (I.a + I.P) (by omega)
      have h2 : (I.a + I.P) * (22 * I.a) = (22 * I.a + 22 * I.P) * I.a := by
        rw [← Nat.mul_assoc (I.a + I.P) 22 I.a, Nat.mul_comm (I.a + I.P) 22, Nat.mul_add]
      have h3 : (5 * I.a + I.P) * (8 * I.a) = (40 * I.a + 8 * I.P) * I.a := by
        rw [← Nat.mul_assoc (5 * I.a + I.P) 8 I.a, Nat.mul_comm (5 * I.a + I.P) 8, Nat.mul_add,
            ← Nat.mul_assoc 8 5 I.a]
      have h4 : (22 * I.a + 22 * I.P) * I.a ≤ (40 * I.a + 8 * I.P) * I.a :=
        Nat.mul_le_mul_right I.a (by omega)
      omega
    exact Rat.le_trans hc_le_8a (Rat.le_trans hfrac hsub)
  have hc_q : c ≤ I.beta := by
    have hle : c ≤ (2 * (I.a : Rat)) / (I.D : Rat) := by
      have h2D_cast : 2 * (I.D : Rat) = ((2 * I.D : Nat) : Rat) := by simp [Rat.natCast_mul]
      have h2a_cast : 2 * (I.a : Rat) = ((2 * I.a : Nat) : Rat) := by simp [Rat.natCast_mul]
      dsimp only [c]; rw [h2D_cast, h2a_cast]
      apply rat_frac_le (by omega) hD_pos
      have hrew : 2 * I.a * (2 * I.D) = (4 * I.a) * I.D := by
        rw [← Nat.mul_assoc (2 * I.a) 2 I.D, Nat.mul_assoc 2 I.a 2, Nat.mul_comm I.a 2,
            ← Nat.mul_assoc 2 2 I.a]
      rw [hrew]
      exact Nat.mul_le_mul_right I.D (by omega)
    exact Rat.le_trans hle I.beta_ge
  exact ⟨hδ_nn, hc_k, hc_u, hc_q⟩

/-! ## 1. `P > 0` crossing bounds -/

/-- For `P > 0`, `crossX (j + 1) = max (g + u + (j + 1)) (crossB j + q + u + (j + 1))`. -/
theorem crossX_eq_max_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {j : Nat} (hj : j < I.H) :
    I.crossX (j + 1) = max (I.g + I.u + (j + 1)) (I.crossB j + I.q + I.u + (j + 1)) := by
  induction j with
  | zero =>
    have htau : I.crossTau 0 = I.q + I.u + 1 := by
      unfold crossTau; rw [ite_eq_left hP]
    simp only [crossX, htau]
    omega
  | succ k ih =>
    have ih' := ih (by omega)
    have htau : I.crossTau (k + 1) = I.q + I.u + (k + 2) := by
      unfold crossTau; rw [ite_eq_left hP]
    have hbm := I.crossB_mono ha (by omega : k ≤ k + 1) hj
    change max (I.crossX (k + 1) + 1) (I.crossB (k + 1) + I.crossTau (k + 1)) = _
    rw [ih', htau]
    omega

/-- For `P > 0`, `2 * crossX (j + 1) ≤ D + U` (i.e., `crossX (j + 1) ≤ ⌊(D + U) / 2⌋`). -/
theorem crossX_le_half_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {j : Nat} (hj : j < I.H) :
    2 * I.crossX (j + 1) ≤ I.D + I.U := by
  rw [I.crossX_eq_max_pos ha hP hj]
  rcases I.H_pos_identities_pos ha (by omega) with ⟨_, _, _, hg_eq, hG_eq, _, _⟩
  have huG := I.u_le_G ha
  have h4a := I.h4a_le_D
  have h4q := I.four_q_le_D_of_P_pos ha hP
  have hgu : I.g + I.u + (j + 1) ≤ 2 * I.a := by omega
  by_cases hb0 : I.crossB j = 0
  · rw [hb0]
    have huH : I.u + I.H ≤ I.a := by omega
    omega
  · have hm := I.margin_eq7_crossB ha hP hj (by omega)
    have huU : I.u ≤ I.U := by unfold U; omega
    omega

/-- For `P > 0`, `crossX (j + 1) ≤ D - crossB j`. -/
theorem crossX_le_sub_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {j : Nat} (hj : j < I.H) :
    I.crossX (j + 1) ≤ I.D - I.crossB j := by
  rw [I.crossX_eq_max_pos ha hP hj]
  rcases I.H_pos_identities_pos ha (by omega) with ⟨_, _, _, hg_eq, hG_eq, _, _⟩
  have huG := I.u_le_G ha
  have h4a := I.h4a_le_D
  have h4q := I.four_q_le_D_of_P_pos ha hP
  have h2b := I.two_crossB_le_D_pos ha hP hj
  have hgu : I.g + I.u + (j + 1) ≤ 2 * I.a := by omega
  by_cases hb0 : I.crossB j = 0
  · rw [hb0]
    have huH : I.u + I.H ≤ I.a := by omega
    omega
  · have hm := I.margin_eq7_crossB ha hP hj (by omega)
    have huU : I.u ≤ I.U := by unfold U; omega
    omega

/-- For `P > 0`, `2 * D + crossX (j + 1) ≤ dAt (A + g + j)`. -/
theorem cross_long_wait_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {j : Nat} (hj : j < I.H) :
    2 * I.D + I.crossX (j + 1) ≤ I.dAt (I.A + I.g + j) := by
  by_cases hok : 2 * I.D + I.crossX (j + 1) ≤ I.dAt (I.A + I.g + j)
  · exact hok
  · exfalso
    have hlt_x : I.dAt (I.A + I.g + j) < 2 * I.D + I.crossX (j + 1) := by omega
    rcases I.H_pos_identities_pos ha (by omega) with ⟨_, _, _, hg_eq, hG_eq, hPa, _⟩
    have hCH := I.C_add_H_le_t ha
    have hE_base : 2 * I.D + I.u + (I.g + j + 1) ≤ I.dAt (I.A + I.g + j) := by
      have h := I.dAt_ge_of_ge_A (I.g + j) (by unfold g; omega)
      have heq : I.A + (I.g + j) = I.A + I.g + j := by omega
      rw [heq] at h; omega
    have hE_2H := I.long_ge_q_u_2H ha hj
    have hmax := I.crossX_eq_max_pos ha hP hj
    have hE : I.dAt (I.A + I.g + j) < 2 * I.D + I.crossB j + I.q + I.u + (j + 1) := by omega
    have hb : 0 < I.crossB j := by omega
    have hex := I.crossing_harmonic_excess ha hj hb hE
    dsimp only at hex
    let E : Nat := I.dAt (I.A + I.g + j)
    let δ : Rat := 1 - (2 * (I.D : Rat)) / (E : Rat)
    let ε : Rat := ((I.q + I.u + (j + 1) : Nat) : Rat) / (2 * (I.D : Rat))
    let c : Rat := ((I.a + I.P : Nat) : Rat) / (2 * (I.D : Rat))
    have hE_lt : 4 * I.a * E < (11 * I.a - I.P) * I.D := by
      have h2x := I.crossX_le_half_pos ha hP hj
      have huG := I.u_le_G ha
      have hzg := I.z_le_g
      have hU_le : I.U ≤ 2 * (I.a - I.P) := by unfold U; omega
      have h2E : 2 * E < 5 * I.D + 2 * (I.a - I.P) := by dsimp only [E]; omega
      have ha_pos : 0 < I.a := I.ha_pos
      have h4a := I.h4a_le_D
      have hmul := Nat.mul_lt_mul_of_pos_left h2E (by omega : 0 < 2 * I.a)
      have hl : 2 * I.a * (2 * E) = 4 * I.a * E := by
        rw [← Nat.mul_assoc (2 * I.a) 2 E, Nat.mul_assoc 2 I.a 2, Nat.mul_comm I.a 2,
            ← Nat.mul_assoc 2 2 I.a]
      have hr : 2 * I.a * (5 * I.D + 2 * (I.a - I.P)) =
          10 * I.a * I.D + 4 * I.a * (I.a - I.P) := by
        rw [Nat.mul_add]
        have h1 : 2 * I.a * (5 * I.D) = 10 * I.a * I.D := by
          rw [← Nat.mul_assoc (2 * I.a) 5 I.D, Nat.mul_assoc 2 I.a 5, Nat.mul_comm I.a 5,
              ← Nat.mul_assoc 2 5 I.a]
        have h2 : 2 * I.a * (2 * (I.a - I.P)) = 4 * I.a * (I.a - I.P) := by
          rw [← Nat.mul_assoc (2 * I.a) 2 (I.a - I.P), Nat.mul_assoc 2 I.a 2, Nat.mul_comm I.a 2,
              ← Nat.mul_assoc 2 2 I.a]
        rw [h1, h2]
      have h4a_sub : 4 * I.a * (I.a - I.P) ≤ I.D * (I.a - I.P) :=
        Nat.mul_le_mul_right (I.a - I.P) h4a
      have hsum : 10 * I.a * I.D + I.D * (I.a - I.P) = (11 * I.a - I.P) * I.D := by
        rw [Nat.mul_comm I.D (I.a - I.P), ← Nat.add_mul]
        congr 1; omega
      omega
    rcases I.cross_long_wait_pos_coeffs hPa (by dsimp only [E]; omega) hE_lt with
      ⟨hδ_nn, hc_k, hc_u, hc_q⟩
    have ht_k : c * ((j + 1 : Nat) : Rat) < (1 - 3 * δ) * ((j + 1 : Nat) : Rat) :=
      Rat.mul_lt_mul_of_pos_right hc_k (rat_natCast_pos (by omega : 0 < j + 1))
    have ht_q : c * (I.q : Rat) ≤ I.beta * (I.q : Rat) :=
      Rat.mul_le_mul_of_nonneg_right hc_q Rat.natCast_nonneg
    have ht_u : c * (I.u : Rat) ≤ ((1 : Rat) / 2 - δ) * (I.u : Rat) :=
      Rat.mul_le_mul_of_nonneg_right hc_u Rat.natCast_nonneg
    have hnn_extra : (0 : Rat) ≤
        ((2 * I.P + 2 : Nat) : Rat) * δ + (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 := by
      have h1 : (0 : Rat) ≤ ((2 * I.P + 2 : Nat) : Rat) * δ :=
        Rat.mul_nonneg Rat.natCast_nonneg hδ_nn
      have h2 : (0 : Rat) ≤ (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 :=
        rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by decide)
      have h := rat_add_le_add h1 h2
      rwa [Rat.zero_add] at h
    have hrhs_eq : ((I.a + I.P : Nat) : Rat) * ε =
        c * ((j + 1 : Nat) : Rat) + c * (I.q : Rat) + c * (I.u : Rat) := by
      dsimp only [ε, c]
      calc ((I.a + I.P : Nat) : Rat) * (((I.q + I.u + (j + 1) : Nat) : Rat) / (2 * (I.D : Rat)))
          = (((I.a + I.P : Nat) : Rat) * ((I.q + I.u + (j + 1) : Nat) : Rat)) / (2 * (I.D : Rat)) :=
            rat_mul_div_assoc _ _ _
        _ = (((I.a + I.P : Nat) : Rat) / (2 * (I.D : Rat))) * ((I.q + I.u + (j + 1) : Nat) : Rat) := by
            rw [Rat.mul_comm ((I.a + I.P : Nat) : Rat), ← rat_mul_div_assoc, Rat.mul_comm]
        _ = (((I.a + I.P : Nat) : Rat) / (2 * (I.D : Rat))) * ((j + 1 : Nat) : Rat) +
            (((I.a + I.P : Nat) : Rat) / (2 * (I.D : Rat))) * (I.q : Rat) +
            (((I.a + I.P : Nat) : Rat) / (2 * (I.D : Rat))) * (I.u : Rat) := by
            rw [Rat.natCast_add (I.q + I.u) (j + 1), Rat.natCast_add I.q I.u,
                Rat.mul_add, Rat.mul_add,
                Rat.add_comm _ ((((I.a + I.P : Nat) : Rat) / (2 * (I.D : Rat))) * ((j + 1 : Nat) : Rat)),
                ← Rat.add_assoc]
    have hlhs_eq : ((j + 1 : Nat) : Rat) + ((2 * I.P + 2 : Nat) : Rat) * δ -
        3 * ((j + 1 : Nat) : Rat) * δ +
        (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 +
        I.beta * (I.q : Rat) + ((1 : Rat) / 2 - δ) * (I.u : Rat) =
        ((1 - 3 * δ) * ((j + 1 : Nat) : Rat) + I.beta * (I.q : Rat) +
          ((1 : Rat) / 2 - δ) * (I.u : Rat)) +
        (((2 * I.P + 2 : Nat) : Rat) * δ + (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3) := by
      have hk : (1 - 3 * δ) * ((j + 1 : Nat) : Rat) =
          ((j + 1 : Nat) : Rat) - 3 * ((j + 1 : Nat) : Rat) * δ := by
        rw [rat_sub_mul, Rat.one_mul, Rat.mul_assoc 3 δ, Rat.mul_comm δ, ← Rat.mul_assoc 3]
      rw [hk]
      have hre : ∀ A B C H Q U : Rat,
          (A + B - C) + H + Q + U = ((A - C) + Q + U) + (B + H) := by
        intro A B C H Q U
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_assoc A B (-C), Rat.add_comm B (-C), ← Rat.add_assoc A (-C) B,
            Rat.add_assoc (A + -C) B H, Rat.add_assoc (A + -C) (B + H) Q,
            Rat.add_comm (B + H) Q, ← Rat.add_assoc (A + -C) Q (B + H),
            Rat.add_assoc (A + -C + Q) (B + H) U, Rat.add_comm (B + H) U,
            ← Rat.add_assoc (A + -C + Q) U (B + H)]
      exact hre _ _ _ _ _ _
    have hlt_core : c * ((j + 1 : Nat) : Rat) + c * (I.q : Rat) + c * (I.u : Rat) <
        (1 - 3 * δ) * ((j + 1 : Nat) : Rat) + I.beta * (I.q : Rat) +
        ((1 : Rat) / 2 - δ) * (I.u : Rat) :=
      rat_add_lt_add_of_lt_of_le (rat_add_lt_add_of_lt_of_le ht_k ht_q) ht_u
    have hlt_full : ((I.a + I.P : Nat) : Rat) * ε <
        ((j + 1 : Nat) : Rat) + ((2 * I.P + 2 : Nat) : Rat) * δ -
        3 * ((j + 1 : Nat) : Rat) * δ +
        (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 +
        I.beta * (I.q : Rat) + ((1 : Rat) / 2 - δ) * (I.u : Rat) := by
      rw [hrhs_eq, hlhs_eq]
      have hle := (Rat.add_le_add_left (c := (1 - 3 * δ) * ((j + 1 : Nat) : Rat) +
          I.beta * (I.q : Rat) + ((1 : Rat) / 2 - δ) * (I.u : Rat))).mpr hnn_extra
      rw [Rat.add_zero] at hle
      exact rat_lt_of_lt_of_le hlt_core hle
    exact rat_not_le_of_lt hlt_full hex

/-! ## 2. Unified crossing bounds (all `P`) -/

/-- Unified crossing first-wait bound for ALL `P`: `crossX (j + 1) ≤ D - crossB j`. -/
theorem crossX_le_sub (I : ReducedInput) (ha : I.a < 2 * I.t)
    {j : Nat} (hj : j < I.H) :
    I.crossX (j + 1) ≤ I.D - I.crossB j := by
  by_cases hP : 0 < I.P
  · exact I.crossX_le_sub_pos ha hP hj
  · exact I.crossX_le_sub_P0 ha (by omega) hj

/-- Unified crossing column upper bound: `crossX (j + 1) ≤ D`. -/
theorem crossX_le_D (I : ReducedInput) (ha : I.a < 2 * I.t)
    {j : Nat} (hj : j < I.H) :
    I.crossX (j + 1) ≤ I.D := by
  have h := I.crossX_le_sub ha hj
  omega

/-- Unified crossing column positive bound: `1 ≤ crossX (j + 1)`. -/
theorem crossX_pos (I : ReducedInput) {j : Nat} :
    1 ≤ I.crossX (j + 1) := by
  have h := I.crossX_ge_base (j + 1)
  omega

/-- Unified long first-wait bound for ALL `P`: `2 * D + crossX (j + 1) ≤ dAt (A + g + j)`. -/
theorem cross_long_wait (I : ReducedInput) (ha : I.a < 2 * I.t)
    {j : Nat} (hj : j < I.H) :
    2 * I.D + I.crossX (j + 1) ≤ I.dAt (I.A + I.g + j) := by
  by_cases hP : 0 < I.P
  · exact I.cross_long_wait_pos ha hP hj
  · exact I.cross_long_wait_P0 ha (by omega) hj

end ReducedInput

end Pinwheel.ThreeVisits.ShiftedGuards
