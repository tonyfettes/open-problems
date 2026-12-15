import Pinwheel.ThreeVisits.MixedPaths.Costs

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Full Eq. (5) and count identities (`mixed_paths.md`, end of Section 3)

From `eq6_core` (when `C = C0`) proves `I_ded ≤ 2a`, `G ≥ u`, `g ≥ H`, all exact `Nat` count
identities (in both `C > C0` and `C = C0`), defines `z` and `U = u + z`, and proves full Eq. (5).
-/

namespace MixedInput

/-- Helper: `min a b ≤ a` in `Rat`. -/
private theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact Rat.le_refl
  · simp only [h, ↓reduceIte]; exact Rat.le_of_lt (Rat.not_le.mp h)

/-- Helper: `min a b ≤ b` in `Rat`. -/
private theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact Rat.le_refl

/-- Helper: `c ≤ a → c ≤ b → c ≤ min a b` in `Rat`. -/
private theorem rat_le_min {a b c : Rat} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ min a b := by
  change c ≤ (if a ≤ b then a else b)
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact h1
  · simp only [h, ↓reduceIte]; exact h2

/-- Deducted term lower bound: if `I_ded ≤ a + t`, `S ≤ I_ded`, then
`(D - S)/(D + S) - 2 * dOff / (D + I_ded) ≥ 9/19`. -/
private theorem ded_term_ge_9_19 (I : MixedInput) {I_ded Sval : Nat}
    (hI_le : I_ded ≤ I.a + I.t) (hS_le : Sval ≤ I_ded) :
    (9 : Rat) / 19 ≤ ((I.D - Sval : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) -
      (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
  have hDpos := I.hD_pos
  have h2t := I.two_t_le_three_a
  have hda := I.dOff_add_a
  have hDr := I.hDr
  have hI_lt_D : I_ded < I.D := by omega
  have hDS_pos : (0 : Rat) < ((I.D + Sval : Nat) : Rat) := rat_natCast_pos (by omega)
  have hDI_pos : (0 : Rat) < ((I.D + I_ded : Nat) : Rat) := rat_natCast_pos (by omega)
  have hmono : ((I.D - I_ded : Nat) : Rat) / ((I.D + I_ded : Nat) : Rat) ≤
      ((I.D - Sval : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) := by
    have h1 : ((I.D - I_ded : Nat) : Rat) / ((I.D + I_ded : Nat) : Rat) ≤
        ((I.D - I_ded : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) :=
      rat_div_le_div_of_le_right Rat.natCast_nonneg hDS_pos (by exact_mod_cast (by omega : I.D + Sval ≤ I.D + I_ded))
    have h2 : ((I.D - I_ded : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) ≤
        ((I.D - Sval : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) :=
      rat_div_le_div_of_le_left hDS_pos (by exact_mod_cast (by omega : I.D - I_ded ≤ I.D - Sval))
    exact Rat.le_trans h1 h2
  have hstep : (9 : Rat) / 19 ≤ ((I.D - I_ded : Nat) : Rat) / ((I.D + I_ded : Nat) : Rat) -
      (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
    apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 19) hDI_pos)
    rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide), rat_sub_mul,
        Rat.mul_comm (19 : Rat), ← Rat.mul_assoc _ ((I.D + I_ded : Nat) : Rat),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDI_pos),
        ← Rat.mul_assoc _ ((I.D + I_ded : Nat) : Rat),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDI_pos)]
    -- `9 * (D + I_ded) ≤ (D - I_ded) * 19 - 2 * dOff * 19`
    have hnat : 9 * (I.D + I_ded) + 2 * I.dOff * 19 ≤ (I.D - I_ded) * 19 := by omega
    have hcast : ((9 * (I.D + I_ded) + 2 * I.dOff * 19 : Nat) : Rat) ≤ (((I.D - I_ded) * 19 : Nat) : Rat) := by
      exact_mod_cast hnat
    rw [Rat.natCast_add, Rat.natCast_mul 9, Rat.natCast_mul (2 * I.dOff), Rat.natCast_mul 2 I.dOff,
        Rat.natCast_mul (I.D - I_ded)] at hcast
    have hsub := rat_sub_le_sub_right hcast (((2 : Nat) : Rat) * (I.dOff : Rat) * ((19 : Nat) : Rat))
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
    exact hsub
  exact Rat.le_trans hstep (rat_sub_le_sub_right hmono _)

/-- Deducted term lower bound when `I_ded ≤ 2 * a`: `≥ 5/9`. -/
private theorem ded_term_ge_5_9 (I : MixedInput) {I_ded Sval : Nat}
    (hI_le : I_ded ≤ 2 * I.a) (hS_le : Sval ≤ I_ded) :
    (5 : Rat) / 9 ≤ ((I.D - Sval : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) -
      (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
  have hDpos := I.hD_pos
  have hda := I.dOff_add_a
  have hDr := I.hDr
  have hI_lt_D : I_ded < I.D := by omega
  have hDS_pos : (0 : Rat) < ((I.D + Sval : Nat) : Rat) := rat_natCast_pos (by omega)
  have hDI_pos : (0 : Rat) < ((I.D + I_ded : Nat) : Rat) := rat_natCast_pos (by omega)
  have hmono : ((I.D - I_ded : Nat) : Rat) / ((I.D + I_ded : Nat) : Rat) ≤
      ((I.D - Sval : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) := by
    have h1 : ((I.D - I_ded : Nat) : Rat) / ((I.D + I_ded : Nat) : Rat) ≤
        ((I.D - I_ded : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) :=
      rat_div_le_div_of_le_right Rat.natCast_nonneg hDS_pos (by exact_mod_cast (by omega : I.D + Sval ≤ I.D + I_ded))
    have h2 : ((I.D - I_ded : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) ≤
        ((I.D - Sval : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) :=
      rat_div_le_div_of_le_left hDS_pos (by exact_mod_cast (by omega : I.D - I_ded ≤ I.D - Sval))
    exact Rat.le_trans h1 h2
  have hstep : (5 : Rat) / 9 ≤ ((I.D - I_ded : Nat) : Rat) / ((I.D + I_ded : Nat) : Rat) -
      (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
    apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 9) hDI_pos)
    rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide), rat_sub_mul,
        Rat.mul_comm (9 : Rat), ← Rat.mul_assoc _ ((I.D + I_ded : Nat) : Rat),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDI_pos),
        ← Rat.mul_assoc _ ((I.D + I_ded : Nat) : Rat),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDI_pos)]
    have hnat : 5 * (I.D + I_ded) + 2 * I.dOff * 9 ≤ (I.D - I_ded) * 9 := by omega
    have hcast : ((5 * (I.D + I_ded) + 2 * I.dOff * 9 : Nat) : Rat) ≤ (((I.D - I_ded) * 9 : Nat) : Rat) := by
      exact_mod_cast hnat
    rw [Rat.natCast_add, Rat.natCast_mul 5, Rat.natCast_mul (2 * I.dOff), Rat.natCast_mul 2 I.dOff,
        Rat.natCast_mul (I.D - I_ded)] at hcast
    have hsub := rat_sub_le_sub_right hcast (((2 : Nat) : Rat) * (I.dOff : Rat) * ((9 : Nat) : Rat))
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
    exact hsub
  exact Rat.le_trans hstep (rat_sub_le_sub_right hmono _)

/-- Urgent undeducted term lower bound: if `Sval < 2 * a`, then `(D - Sval)/(D + Sval) ≥ 5/9`. -/
private theorem urgent_term_ge_5_9 (I : MixedInput) {Sval : Nat} (hS : Sval < 2 * I.a) :
    (5 : Rat) / 9 ≤ ((I.D - Sval : Nat) : Rat) / ((I.D + Sval : Nat) : Rat) := by
  have hDpos := I.hD_pos
  have hda := I.dOff_add_a
  have hDr := I.hDr
  have hDS_pos : (0 : Rat) < ((I.D + Sval : Nat) : Rat) := rat_natCast_pos (by omega)
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 9) hDS_pos)
  rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide), Rat.mul_comm (9 : Rat),
      ← Rat.mul_assoc _ ((I.D + Sval : Nat) : Rat), rat_div_mul_cancel (rat_ne_zero_of_pos hDS_pos)]
  have hnat : 5 * (I.D + Sval) ≤ (I.D - Sval) * 9 := by omega
  have hcast : ((5 * (I.D + Sval) : Nat) : Rat) ≤ (((I.D - Sval) * 9 : Nat) : Rat) := by exact_mod_cast hnat
  rwa [Rat.natCast_mul 5, Rat.natCast_mul (I.D - Sval)] at hcast

/-- From `eq6_core` (for any `z_ext`, `extra_gain ≥ 0`), deduce `I_ded ≤ 2a` and replace `L_i`
by `min((D - S_i)/(D + S_i), 1/3)` + `(1/9) * u`! -/
private theorem eq5_of_eq6_core (I : MixedInput) (ha : I.a < 2 * I.t) (hC0 : I.C = I.C0)
    (z_ext : Nat) (hz_le : I.C + z_ext ≤ I.t)
    (extra_gain : Rat) (hextra_nn : 0 ≤ extra_gain)
    (hextra : ∀ j : Nat, (hj : I.C + j < I.t) → j < z_ext →
      extra_gain ≤ (2 * (I.D : Rat)) / (I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3) :
    ∃ y0 : Nat, I.C + y0 ≤ I.t ∧
      finSum (fun i : Fin (I.a + I.C) =>
        min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
        (I.u : Rat) / 9 + I.beta * (I.q : Rat) +
        ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
        ((z_ext - y0 : Nat) : Rat) * extra_gain ≤
      (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 := by
  rcases I.eq6_core ha hC0 z_ext hz_le extra_gain hextra with
    ⟨I_ded, y0, hIded_le_aC, hIded_cases, hCy_le, heq6⟩
  have hDpos := I.hD_pos
  have h2t := I.two_t_le_three_a
  have hapos := I.a_pos
  -- Step 1: every term `L_i` in `heq6` is nonnegative; if `i < I_ded`, `L_i ≥ 9/19`.
  have hL_nn : ∀ i : Fin (I.a + I.C),
      (0 : Rat) ≤ ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
        (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0) := by
    intro i
    by_cases hi : i.val < I_ded
    · simp only [hi, ↓reduceIte]
      rcases hIded_cases with rfl | ⟨_, _, hIded_le_at, hle_Di⟩
      · omega
      · have hS_le : I.S i ha ≤ I_ded := by
          unfold S s; dsimp only
          have h := hle_Di ⟨I.dOff + i.val, by have := I.dOff_add_a; have := I.C_le_t ha; have := I.t_le_n; omega⟩
            (by dsimp only; omega)
          omega
        exact Rat.le_trans (rat_div_nonneg (by decide : (0 : Rat) ≤ 9) (by decide : (0 : Rat) < 19))
          (I.ded_term_ge_9_19 hIded_le_at hS_le)
    · simp only [hi, ↓reduceIte, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
      exact rat_div_nonneg Rat.natCast_nonneg (rat_natCast_pos (by omega))
  -- Step 2: prove `I_ded ≤ 2 * a`.
  have hIded_le_2a : I_ded ≤ 2 * I.a := by
    apply Classical.byContradiction
    intro hgt
    rcases hIded_cases with rfl | ⟨_, _, hIded_le_at, hle_Di⟩
    · omega
    · -- `2 * a < I_ded ≤ a + t`, so `t > a`, hence `3a - 2t - C < a`.
      -- LHS ≥ `I_ded * (9/19) ≥ 2a * (9/19) = 18a/19`.
      have hlhs : ((2 * I.a : Nat) : Rat) * ((9 : Rat) / 19) ≤
          finSum (fun i : Fin (I.a + I.C) =>
            ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
              (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) := by
        rw [finSum_split hIded_le_aC]
        have h1 : (I_ded : Rat) * ((9 : Rat) / 19) ≤
            finSum (fun i : Fin I_ded =>
              ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) -
                (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) := by
          rw [← finSum_const]; apply finSum_le; intro i
          simp only [i.isLt, ↓reduceIte]
          have hS_le : I.S ⟨i.val, by omega⟩ ha ≤ I_ded := by
            unfold S s; dsimp only
            have h := hle_Di ⟨I.dOff + i.val, by have := I.dOff_add_a; have := I.C_le_t ha; have := I.t_le_n; omega⟩
              (by dsimp only; omega)
            omega
          exact I.ded_term_ge_9_19 hIded_le_at hS_le
        have h2 : (0 : Rat) ≤ finSum (fun i : Fin (I.a + I.C - I_ded) =>
            ((I.D - I.S ⟨I_ded + i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I_ded + i.val, by omega⟩ ha : Nat) : Rat) -
              (if I_ded + i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) :=
          finSum_nonneg (fun i => hL_nn ⟨I_ded + i.val, by omega⟩)
        have hle_2a : ((2 * I.a : Nat) : Rat) * ((9 : Rat) / 19) ≤ (I_ded : Rat) * ((9 : Rat) / 19) :=
          Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 * I.a ≤ I_ded))
            (rat_div_nonneg (by decide) (by decide))
        have hadd := rat_add_le_add (Rat.le_trans hle_2a h1) h2
        rwa [Rat.add_zero] at hadd
      -- Remaining terms on LHS of `heq6` are ≥ 0.
      have hbeta_nn : (0 : Rat) ≤ I.beta :=
        Rat.le_trans (rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) (rat_natCast_pos I.hr)))
          I.beta_bounds.2
      have hc_nn : (0 : Rat) ≤ (1 : Rat) / 3 - (3 : Rat) / 28 := by
        have hle : (3 : Rat) / 28 ≤ (1 : Rat) / 3 := by
          apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 84)
          rw [rat_div_mul_eq (by decide) (by
                change ((3 : Nat) : Rat) * ((84 : Nat) : Rat) = ((9 : Nat) : Rat) * ((28 : Nat) : Rat)
                rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
              rat_div_mul_eq (by decide) (by
                change ((1 : Nat) : Rat) * ((84 : Nat) : Rat) = ((28 : Nat) : Rat) * ((3 : Nat) : Rat)
                rw [← Rat.natCast_mul, ← Rat.natCast_mul])]
          exact_mod_cast (by omega : 9 ≤ 28)
        have := rat_sub_le_sub_right hle ((3 : Rat) / 28)
        rwa [Rat.sub_self] at this
      have hrest_nn : (0 : Rat) ≤ I.beta * (I.q : Rat) + ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
          ((z_ext - y0 : Nat) : Rat) * extra_gain :=
        rat_add_le_add (rat_add_le_add (Rat.mul_nonneg hbeta_nn Rat.natCast_nonneg)
          (Rat.mul_nonneg hc_nn Rat.natCast_nonneg)) (Rat.mul_nonneg Rat.natCast_nonneg hextra_nn) |> fun h => by
            rwa [Rat.add_zero, Rat.add_zero] at h
      have hcomb : ((2 * I.a : Nat) : Rat) * ((9 : Rat) / 19) ≤
          (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 + (3 * (I.u : Rat)) / 28 := by
        have h := rat_add_le_add hlhs hrest_nn
        rw [Rat.add_zero] at h
        have hre : (finSum (fun i : Fin (I.a + I.C) =>
              ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
                (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
            (I.beta * (I.q : Rat) + ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
              ((z_ext - y0 : Nat) : Rat) * extra_gain)) =
            finSum (fun i : Fin (I.a + I.C) =>
              ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
                (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
            I.beta * (I.q : Rat) + ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
            ((z_ext - y0 : Nat) : Rat) * extra_gain := by ac_rfl
        rw [hre] at h
        exact Rat.le_trans h heq6
      -- RHS ≤ `a/3 + 15a/56` since `t > a` (`3a - 2t - C ≤ a`) and `2u ≤ 5a`.
      have h3a_le : (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 ≤ (I.a : Rat) / 3 := by
        apply rat_div_le_div_of_le_left (by decide)
        have hnat : I.a + 2 * I.t + I.C ≤ 3 * I.a → False := by omega
        -- Actually `2 * t + C ≥ 2 * a`, so `3a - 2t - C ≤ a`!
        have h2tC : 2 * I.a ≤ 2 * I.t + I.C := by omega
        have hcast : ((2 * I.a : Nat) : Rat) ≤ ((2 * I.t + I.C : Nat) : Rat) := by exact_mod_cast h2tC
        rw [Rat.natCast_mul 2 I.a, Rat.natCast_add, Rat.natCast_mul 2 I.t] at hcast
        have hsub := rat_sub_le_sub_left hcast (3 * (I.a : Rat))
        have hl : 3 * (I.a : Rat) - (((2 : Nat) : Rat) * (I.t : Rat) + (I.C : Rat)) =
            3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat) := by
          change 3 * (I.a : Rat) - (2 * (I.t : Rat) + (I.C : Rat)) = _
          rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
        have hr : 3 * (I.a : Rat) - ((2 : Nat) : Rat) * (I.a : Rat) = (I.a : Rat) := by
          have h3 : (3 : Rat) = 1 + 2 := by
            change ((3 : Nat) : Rat) = ((1 : Nat) : Rat) + ((2 : Nat) : Rat); rw [← Rat.natCast_add]
          change 3 * (I.a : Rat) - 2 * (I.a : Rat) = (I.a : Rat)
          rw [h3, Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        rwa [hl, hr] at hsub
      have hu_le_5a : 2 * I.u ≤ 5 * I.a := by have := I.u_le_a_add_t; omega
      -- Clear denominator `19 * 168 = 3192`: `2a * 9 * 168 ≤ a * 19 * 56 + 3 * u * 19 * 6` -> `3024a ≤ 1064a + 342u ≤ 1919a`, impossible!
      have hmul := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcomb (rat_add_le_add h3a_le Rat.le_refl))
        (by decide : (0 : Rat) ≤ 3192)
      -- Simplify by `natCast`!
      have hl_eq : (((2 * I.a : Nat) : Rat) * ((9 : Rat) / 19)) * 3192 = ((3024 * I.a : Nat) : Rat) := by
        rw [Rat.mul_assoc, rat_div_mul_eq (by decide) (by
          change ((9 : Nat) : Rat) * ((3192 : Nat) : Rat) = ((1512 : Nat) : Rat) * ((19 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]), ← Rat.natCast_mul]
        exact congrArg Nat.cast (by omega)
      have hr_eq : ((I.a : Rat) / 3 + (3 * (I.u : Rat)) / 28) * 3192 = ((1064 * I.a + 342 * I.u : Nat) : Rat) := by
        rw [Rat.add_mul,
            rat_div_mul_eq (by decide) (by
              rw [Rat.mul_comm (I.a : Rat) 3192, rat_mul_right_comm 1064 (I.a : Rat) 3]
              apply congrArg (· * (I.a : Rat))
              change ((3192 : Nat) : Rat) = ((1064 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul]),
            rat_div_mul_eq (by decide) (by
              rw [rat_mul_right_comm 3 (I.u : Rat) 3192, rat_mul_right_comm 342 (I.u : Rat) 28]
              apply congrArg (· * (I.u : Rat))
              change ((3 : Nat) : Rat) * ((3192 : Nat) : Rat) = ((342 : Nat) : Rat) * ((28 : Nat) : Rat)
              rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
            Rat.natCast_add, Rat.natCast_mul 1064 I.a, Rat.natCast_mul 342 I.u]
        rfl
      rw [hl_eq, hr_eq] at hmul
      have hnat : 3024 * I.a ≤ 1064 * I.a + 342 * I.u := by exact_mod_cast hmul
      omega
  -- Step 3: now `I_ded ≤ 2a`, so every `i < u` has `L_i ≥ 5/9 = 1/3 + 2/9 ≥ min(..., 1/3) + 2/9`,
  -- and every `i ≥ u` has `L_i ≥ min(..., 1/3)`!
  have hL_ge : finSum (fun i : Fin (I.a + I.C) =>
        min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
      (I.u : Rat) * ((2 : Rat) / 9) ≤
      finSum (fun i : Fin (I.a + I.C) =>
        ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
          (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) := by
    have hu_le_aC := I.u_le_a_add_C
    have hu_sum : (I.u : Rat) * ((2 : Rat) / 9) =
        finSum (fun i : Fin (I.a + I.C) => if i.val < I.u then (2 : Rat) / 9 else 0) := by
      rw [finSum_split hu_le_aC]
      have h1 : finSum (fun i : Fin I.u => if i.val < I.u then (2 : Rat) / 9 else 0) = (I.u : Rat) * ((2 : Rat) / 9) := by
        have : (fun i : Fin I.u => if i.val < I.u then (2 : Rat) / 9 else 0) = (fun _ => (2 : Rat) / 9) := by
          funext i; simp only [i.isLt, ↓reduceIte]
        rw [this, finSum_const]
      have h2 : finSum (fun i : Fin (I.a + I.C - I.u) => if I.u + i.val < I.u then (2 : Rat) / 9 else 0) = 0 := by
        have : (fun i : Fin (I.a + I.C - I.u) => if I.u + i.val < I.u then (2 : Rat) / 9 else 0) = (fun _ => (0 : Rat)) := by
          funext i
          have hne : ¬ (I.u + i.val < I.u) := by omega
          simp only [hne, ↓reduceIte]
        rw [this, finSum_const, Rat.mul_zero]
      rw [h1, h2, Rat.add_zero]
    rw [hu_sum, ← finSum_add]
    apply finSum_le; intro i
    have h13_29 : (1 : Rat) / 3 + (2 : Rat) / 9 = (5 : Rat) / 9 := by
      have h13 : (1 : Rat) / 3 = (3 : Rat) / 9 := by
        apply rat_div_eq_of_eq_mul (by decide)
        rw [rat_div_mul_eq (by decide) (by
          change ((3 : Nat) : Rat) * ((3 : Nat) : Rat) = ((1 : Nat) : Rat) * ((9 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul])]
        rfl
      rw [h13, ← rat_add_div]; congr 1
      change ((3 : Nat) : Rat) + ((2 : Nat) : Rat) = ((5 : Nat) : Rat); rw [← Rat.natCast_add]
    by_cases hiu : i.val < I.u
    · simp only [hiu, ↓reduceIte]
      have hmin_le : min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3) ≤ (1 : Rat) / 3 :=
        rat_min_le_right _ _
      have h59 : (5 : Rat) / 9 ≤ ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
          (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0) := by
        by_cases hid : i.val < I_ded
        · simp only [hid, ↓reduceIte]
          rcases hIded_cases with rfl | ⟨_, _, _, hle_Di⟩
          · omega
          · have hS_le : I.S i ha ≤ I_ded := by
              unfold S s; dsimp only
              have h := hle_Di ⟨I.dOff + i.val, by have := I.dOff_add_a; have := I.C_le_t ha; have := I.t_le_n; omega⟩
                (by dsimp only; omega)
              omega
            exact I.ded_term_ge_5_9 hIded_le_2a hS_le
        · simp only [hid, ↓reduceIte, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
          have hSlt : I.S i ha < 2 * I.a :=
            (I.s_lt_two_a_iff ⟨i.val, by have := I.C_le_t ha; omega⟩).mpr hiu
          exact I.urgent_term_ge_5_9 hSlt
      exact Rat.le_trans ((Rat.add_le_add_right (c := (2 : Rat) / 9)).mpr hmin_le) (by rw [h13_29]; exact h59)
    · simp only [hiu, ↓reduceIte, Rat.add_zero]
      by_cases hid : i.val < I_ded
      · simp only [hid, ↓reduceIte]
        rcases hIded_cases with rfl | ⟨_, _, _, hle_Di⟩
        · omega
        · have hS_le : I.S i ha ≤ I_ded := by
            unfold S s; dsimp only
            have h := hle_Di ⟨I.dOff + i.val, by have := I.dOff_add_a; have := I.C_le_t ha; have := I.t_le_n; omega⟩
              (by dsimp only; omega)
            omega
          have h13_le_59 : (1 : Rat) / 3 ≤ (5 : Rat) / 9 := by
            rw [← h13_29]
            have h := (Rat.add_le_add_left (c := (1 : Rat) / 3)).mpr (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) (by decide : (0 : Rat) < 9))
            rwa [Rat.add_zero] at h
          exact Rat.le_trans (rat_min_le_right _ _) (Rat.le_trans h13_le_59 (I.ded_term_ge_5_9 hIded_le_2a hS_le))
      · simp only [hid, ↓reduceIte, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
        exact rat_min_le_left _ _
  -- Step 4: substitute `hL_ge` into `heq6` and use `2/9 - 3/28 ≥ 1/9`!
  refine ⟨y0, hCy_le, ?_⟩
  have hu_coef : (I.u : Rat) / 9 + (3 * (I.u : Rat)) / 28 ≤ (I.u : Rat) * ((2 : Rat) / 9) := by
    apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 252)
    rw [Rat.add_mul,
        rat_div_mul_eq (by decide) (by
          rw [Rat.mul_comm (I.u : Rat) 252, rat_mul_right_comm 28 (I.u : Rat) 9]
          apply congrArg (· * (I.u : Rat))
          change ((252 : Nat) : Rat) = ((28 : Nat) : Rat) * ((9 : Nat) : Rat); rw [← Rat.natCast_mul]),
        rat_div_mul_eq (by decide) (by
          rw [rat_mul_right_comm 3 (I.u : Rat) 252, rat_mul_right_comm 27 (I.u : Rat) 28]
          apply congrArg (· * (I.u : Rat))
          change ((3 : Nat) : Rat) * ((252 : Nat) : Rat) = ((27 : Nat) : Rat) * ((28 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
        Rat.mul_assoc, rat_div_mul_eq (by decide) (by
          change ((2 : Nat) : Rat) * ((252 : Nat) : Rat) = ((56 : Nat) : Rat) * ((9 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
        Rat.mul_comm (I.u : Rat) ((56 : Nat) : Rat)]
    have hnat : 28 * I.u + 27 * I.u ≤ 56 * I.u := by omega
    have hcast : ((28 * I.u + 27 * I.u : Nat) : Rat) ≤ ((56 * I.u : Nat) : Rat) := by exact_mod_cast hnat
    rwa [Rat.natCast_add, Rat.natCast_mul 28 I.u, Rat.natCast_mul 27 I.u, Rat.natCast_mul 56 I.u] at hcast
  have h1 := Rat.le_trans
    (rat_add_le_add (rat_add_le_add (rat_add_le_add hL_ge Rat.le_refl) Rat.le_refl) Rat.le_refl) heq6
  have h2 := Rat.le_trans
    (rat_add_le_add (rat_add_le_add (rat_add_le_add (rat_add_le_add Rat.le_refl hu_coef) Rat.le_refl) Rat.le_refl) Rat.le_refl) h1
  have hre : (finSum (fun i : Fin (I.a + I.C) =>
        min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
      (I.u : Rat) / 9 + I.beta * (I.q : Rat) +
      ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
      ((z_ext - y0 : Nat) : Rat) * extra_gain) + (3 * (I.u : Rat)) / 28 ≤
      (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 + (3 * (I.u : Rat)) / 28 := by
    have heq : (finSum (fun i : Fin (I.a + I.C) =>
          min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
        (I.u : Rat) / 9 + I.beta * (I.q : Rat) +
        ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
        ((z_ext - y0 : Nat) : Rat) * extra_gain) + (3 * (I.u : Rat)) / 28 =
        finSum (fun i : Fin (I.a + I.C) =>
          min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
        ((I.u : Rat) / 9 + (3 * (I.u : Rat)) / 28) + I.beta * (I.q : Rat) +
        ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
        ((z_ext - y0 : Nat) : Rat) * extra_gain := by ac_rfl
    rwa [heq]
  exact (Rat.add_le_add_right (c := (3 * (I.u : Rat)) / 28)).mp hre

/-- Key `Nat` bound when `C = C0`: `C + 2t + u ≤ 3a`! -/
theorem C_add_two_t_add_u_le_three_a (I : MixedInput) (ha : I.a < 2 * I.t) (hC0 : I.C = I.C0) :
    I.C + 2 * I.t + I.u ≤ 3 * I.a := by
  rcases I.eq5_of_eq6_core ha hC0 0 (by have := I.C_le_t ha; omega) 0 Rat.le_refl (fun _ _ hj => by omega) with
    ⟨y0, _, h5⟩
  -- The first `u` terms of `∑ min((D - S)/(D + S), 1/3)` each equal `1/3` (since `S_i < 2a` gives `≥ 5/9 > 1/3`).
  have hu_le_aC := I.u_le_a_add_C
  have hsum_ge : (I.u : Rat) / 3 ≤ finSum (fun i : Fin (I.a + I.C) =>
      min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) := by
    rw [finSum_split hu_le_aC]
    have h1 : (I.u : Rat) / 3 ≤ finSum (fun i : Fin I.u =>
        min (((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)) ((1 : Rat) / 3)) := by
      rw [show (I.u : Rat) / 3 = finSum (fun _ : Fin I.u => (1 : Rat) / 3) by
        rw [finSum_const, rat_mul_div_assoc, Rat.mul_one]]
      apply finSum_le; intro i
      have hSlt : I.S ⟨i.val, by omega⟩ ha < 2 * I.a :=
        (I.s_lt_two_a_iff ⟨i.val, by have := I.C_le_t ha; omega⟩).mpr i.isLt
      have h59 := I.urgent_term_ge_5_9 hSlt
      have h13_le_59 : (1 : Rat) / 3 ≤ (5 : Rat) / 9 := by
        apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 9)
        rw [rat_div_mul_eq (by decide) (by
              change ((1 : Nat) : Rat) * ((9 : Nat) : Rat) = ((3 : Nat) : Rat) * ((3 : Nat) : Rat)
              rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
            rat_div_mul_cancel (by decide)]
        exact_mod_cast (by omega : 3 ≤ 5)
      exact rat_le_min (Rat.le_trans h13_le_59 h59) Rat.le_refl
    have h2 : (0 : Rat) ≤ finSum (fun i : Fin (I.a + I.C - I.u) =>
        min (((I.D - I.S ⟨I.u + i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.u + i.val, by omega⟩ ha : Nat) : Rat)) ((1 : Rat) / 3)) :=
      finSum_nonneg (fun i => rat_le_min (rat_div_nonneg Rat.natCast_nonneg (rat_natCast_pos (by have := I.hD_pos; omega)))
        (rat_div_nonneg (by decide) (by decide)))
    have hadd := rat_add_le_add h1 h2
    rwa [Rat.add_zero] at hadd
  have hbeta_nn : (0 : Rat) ≤ I.beta :=
    Rat.le_trans (rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) (rat_natCast_pos I.hr)))
      I.beta_bounds.2
  have hc_nn : (0 : Rat) ≤ (1 : Rat) / 3 - (3 : Rat) / 28 := by
    have hle : (3 : Rat) / 28 ≤ (1 : Rat) / 3 := by
      apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 84)
      rw [rat_div_mul_eq (by decide) (by
            change ((3 : Nat) : Rat) * ((84 : Nat) : Rat) = ((9 : Nat) : Rat) * ((28 : Nat) : Rat)
            rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
          rat_div_mul_eq (by decide) (by
            change ((1 : Nat) : Rat) * ((84 : Nat) : Rat) = ((28 : Nat) : Rat) * ((3 : Nat) : Rat)
            rw [← Rat.natCast_mul, ← Rat.natCast_mul])]
      exact_mod_cast (by omega : 9 ≤ 28)
    have := rat_sub_le_sub_right hle ((3 : Rat) / 28); rwa [Rat.sub_self] at this
  have hrest_nn : (0 : Rat) ≤ (I.u : Rat) / 9 + I.beta * (I.q : Rat) +
      ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) + ((0 - y0 : Nat) : Rat) * 0 := by
    have h1 := rat_add_le_add (rat_div_nonneg (Rat.natCast_nonneg (a := I.u)) (by decide : (0 : Rat) < 9))
      (Rat.mul_nonneg hbeta_nn (Rat.natCast_nonneg (a := I.q)))
    have h2 := rat_add_le_add h1 (Rat.mul_nonneg hc_nn (Rat.natCast_nonneg (a := y0)))
    have h0 : (0 : Rat) ≤ ((0 - y0 : Nat) : Rat) * 0 := by rw [Rat.mul_zero]; exact Rat.le_refl
    have h3 := rat_add_le_add h2 h0
    rwa [Rat.add_zero, Rat.add_zero, Rat.add_zero] at h3
  have hu3_le : (I.u : Rat) / 3 ≤ (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 := by
    have h := rat_add_le_add hsum_ge hrest_nn
    rw [Rat.add_zero] at h
    have hre : (finSum (fun i : Fin (I.a + I.C) =>
          min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
        ((I.u : Rat) / 9 + I.beta * (I.q : Rat) +
          ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) + ((0 - y0 : Nat) : Rat) * 0)) =
        finSum (fun i : Fin (I.a + I.C) =>
          min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
        (I.u : Rat) / 9 + I.beta * (I.q : Rat) +
        ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) + ((0 - y0 : Nat) : Rat) * 0 := by ac_rfl
    rw [hre] at h
    exact Rat.le_trans h h5
  have hmul3 := Rat.mul_le_mul_of_nonneg_right hu3_le (by decide : (0 : Rat) ≤ 3)
  rw [rat_div_mul_cancel (by decide), rat_div_mul_cancel (by decide)] at hmul3
  have hadd := (Rat.add_le_add_right (c := 2 * (I.t : Rat) + (I.C : Rat))).mpr hmul3
  have hr : (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) + (2 * (I.t : Rat) + (I.C : Rat)) = 3 * (I.a : Rat) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    calc 3 * (I.a : Rat) + -(2 * (I.t : Rat)) + -(I.C : Rat) + (2 * (I.t : Rat) + (I.C : Rat))
        = 3 * (I.a : Rat) + (-(2 * (I.t : Rat)) + 2 * (I.t : Rat)) + (-(I.C : Rat) + (I.C : Rat)) := by ac_rfl
      _ = 3 * (I.a : Rat) := by rw [Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
  rw [hr] at hadd
  have hnat : I.u + 2 * I.t + I.C ≤ 3 * I.a := by
    have hcast : ((I.u + 2 * I.t + I.C : Nat) : Rat) ≤ ((3 * I.a : Nat) : Rat) := by
      rw [Rat.natCast_add (I.u + 2 * I.t), Rat.natCast_add, Rat.natCast_mul 2 I.t, Rat.natCast_mul 3 I.a]
      change (I.u : Rat) + 2 * (I.t : Rat) + (I.C : Rat) ≤ 3 * (I.a : Rat)
      rwa [Rat.add_assoc]
    exact_mod_cast hcast
  omega

/-- Exact count identities (holding in BOTH `C > C0` and `C = C0` when `a < 2t`). -/
theorem count_identities (I : MixedInput) (ha : I.a < 2 * I.t) :
    I.u ≤ I.G ∧ I.H ≤ I.g ∧ I.C + I.H ≤ I.t ∧ I.C + I.g = min I.a I.t ∧
    I.G + 2 * I.P + I.H = I.a + I.C ∧ I.G + I.P = 2 * I.a - I.t ∧
    I.R = I.a + I.g + I.w ∧ I.R + I.w + I.P = 2 * I.a ∧
    I.G + I.g + I.H = 3 * I.w + 2 * I.g ∧
    2 * I.G ≤ 3 * I.a ∧ 2 * I.H ≤ I.a ∧ I.G + I.g + I.H ≤ 2 * I.a := by
  have h2t := I.two_t_le_three_a
  have hC_pos := I.C_pos
  have hC_le_t := I.C_le_t ha
  have hu_le_aC := I.u_le_a_add_C
  by_cases hC0 : I.C = I.C0
  · have hbound := I.C_add_two_t_add_u_le_three_a ha hC0
    dsimp only [C, w, H, P, g, G, R] at *
    omega
  · dsimp only [C, w, H, P, g, G, R] at *
    omega

/-- `z = max({0} ∪ {1 ≤ i ≤ g : E_{C + i - 1} < 2D + u + G + H + i})`. -/
def z (I : MixedInput) : Nat :=
  finMax (fun i : Fin I.g =>
    if h : I.C + i.val < I.n then
      if I.E ⟨I.C + i.val, h⟩ < 2 * I.D + I.u + I.G + I.H + (i.val + 1) then i.val + 1 else 0
    else 0)

def U (I : MixedInput) : Nat := I.u + I.z

theorem z_le_g (I : MixedInput) : I.z ≤ I.g := by
  apply finMax_le; intro i
  by_cases h1 : I.C + i.val < I.n
  · rw [dite_eq_left h1]
    by_cases h2 : I.E ⟨I.C + i.val, h1⟩ < 2 * I.D + I.u + I.G + I.H + (i.val + 1)
    · simp only [h2, ↓reduceIte]; have := i.isLt; omega
    · simp only [h2, ↓reduceIte]; omega
  · rw [dite_eq_right h1]; omega

theorem E_ge_of_z (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.g) (hi : I.z ≤ i.val) :
    2 * I.D + I.u + I.G + I.H + (i.val + 1) ≤
      I.E ⟨I.C + i.val, by have := (I.count_identities ha).2.2.2.1; have := I.t_le_n; omega⟩ := by
  apply Classical.byContradiction
  intro hlt
  have hlt_n : I.C + i.val < I.n := by have := (I.count_identities ha).2.2.2.1; have := I.t_le_n; omega
  have hlt_E : I.E ⟨I.C + i.val, hlt_n⟩ < 2 * I.D + I.u + I.G + I.H + (i.val + 1) := by omega
  have hz := le_finMax (fun k : Fin I.g =>
    if h : I.C + k.val < I.n then
      if I.E ⟨I.C + k.val, h⟩ < 2 * I.D + I.u + I.G + I.H + (k.val + 1) then k.val + 1 else 0
    else 0) i
  change (if h : _ then _ else 0) ≤ I.z at hz
  rw [dite_eq_left hlt_n] at hz
  simp only [hlt_E, ↓reduceIte] at hz
  omega

theorem E_lt_of_z_pos (I : MixedInput) (ha : I.a < 2 * I.t) (hz : 0 < I.z) :
    I.E ⟨I.C + I.z - 1, by have := I.z_le_g; have := (I.count_identities ha).2.2.2.1; have := I.t_le_n; omega⟩ <
      2 * I.D + I.u + I.G + I.H + I.z := by
  rcases finMax_exists (fun k : Fin I.g =>
    if h : I.C + k.val < I.n then
      if I.E ⟨I.C + k.val, h⟩ < 2 * I.D + I.u + I.G + I.H + (k.val + 1) then k.val + 1 else 0
    else 0) hz with ⟨k0, hk0⟩
  change (if h : _ then _ else 0) = I.z at hk0
  by_cases h1 : I.C + k0.val < I.n
  · rw [dite_eq_left h1] at hk0
    by_cases h2 : I.E ⟨I.C + k0.val, h1⟩ < 2 * I.D + I.u + I.G + I.H + (k0.val + 1)
    · simp only [h2, ↓reduceIte] at hk0
      have hfin : (⟨I.C + I.z - 1, by have := I.z_le_g; have := (I.count_identities ha).2.2.2.1; have := I.t_le_n; omega⟩ : Fin I.n) =
          ⟨I.C + k0.val, h1⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]; omega
    · simp only [h2, ↓reduceIte] at hk0; omega
  · rw [dite_eq_right h1] at hk0; omega

/-- **Full Eq. (5)** when `C = C0` (and `a < 2t`):
`∑_{i < a+C} min((D - S_i)/(D + S_i), 1/3) + U/9 + β q + H/3 ≤ G/3`. -/
theorem eq5 (I : MixedInput) (ha : I.a < 2 * I.t) (hC0 : I.C = I.C0) :
    finSum (fun i : Fin (I.a + I.C) =>
      min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
      (I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 ≤
    (I.G : Rat) / 3 := by
  have hcnt := I.count_identities ha
  have hz_le := I.z_le_g
  have hCz_le_t : I.C + I.z ≤ I.t := by omega
  have hDpos := I.hD_pos
  have hda := I.dOff_add_a
  have hDr := I.hDr
  -- For `j < z`, `E_{C + j} ≤ 2D + u + G + H + g ≤ 5D/2`, so `2D / E_{C + j} - 2/3 ≥ 2/15`.
  have hextra : ∀ j : Nat, (hj : I.C + j < I.t) → j < I.z →
      (2 : Rat) / 15 ≤ (2 * (I.D : Rat)) / (I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3 := by
    intro j hj hjz
    have hz_pos : 0 < I.z := by omega
    have hEz := I.E_lt_of_z_pos ha hz_pos
    have hEj_le : I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ ≤ 2 * I.D + I.u + I.G + I.H + I.z :=
      Nat.le_trans (I.hE_sorted _ ⟨I.C + I.z - 1, by have := I.t_le_n; omega⟩ (by dsimp only; omega))
        (Nat.le_of_lt hEz)
    -- `2 * (u + G + H + z) ≤ 2 * (3a/2 + 2a) = 7a ≤ 7r ≤ D`, so `2 * E_{C+j} ≤ 5 * D`!
    have h2E_le_5D : 2 * I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ ≤ 5 * I.D := by omega
    have hEj_pos : (0 : Rat) < (I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ : Rat) := rat_natCast_pos (I.hd_pos _)
    have h45 : (4 : Rat) / 5 ≤ (2 * (I.D : Rat)) / (I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ : Rat) := by
      apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 5) hEj_pos)
      rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide), Rat.mul_comm (5 : Rat),
          ← Rat.mul_assoc _ (I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ : Rat),
          rat_div_mul_cancel (rat_ne_zero_of_pos hEj_pos)]
      have hnat : 4 * I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ ≤ 2 * I.D * 5 := by omega
      have hcast : ((4 * I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ : Nat) : Rat) ≤ ((2 * I.D * 5 : Nat) : Rat) := by
        exact_mod_cast hnat
      rwa [Rat.natCast_mul 4, Rat.natCast_mul (2 * I.D), Rat.natCast_mul 2 I.D] at hcast
    have hsub := rat_sub_le_sub_right h45 ((2 : Rat) / 3)
    have h215 : (4 : Rat) / 5 - (2 : Rat) / 3 = (2 : Rat) / 15 := by
      have heq : ((4 : Rat) / 5 - (2 : Rat) / 3) * 15 = ((2 : Rat) / 15) * 15 := by
        rw [rat_sub_mul,
            rat_div_mul_eq (by decide) (by
              change ((4 : Nat) : Rat) * ((15 : Nat) : Rat) = ((12 : Nat) : Rat) * ((5 : Nat) : Rat)
              rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
            rat_div_mul_eq (by decide) (by
              change ((2 : Nat) : Rat) * ((15 : Nat) : Rat) = ((10 : Nat) : Rat) * ((3 : Nat) : Rat)
              rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
            rat_div_mul_cancel (by decide)]
        change ((12 : Nat) : Rat) - ((10 : Nat) : Rat) = ((2 : Nat) : Rat)
        have h12 : ((12 : Nat) : Rat) = ((2 : Nat) : Rat) + ((10 : Nat) : Rat) := by rw [← Rat.natCast_add]
        rw [h12, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      have hinv := congrArg (· * (15 : Rat)⁻¹) heq
      rw [Rat.mul_assoc ((4 : Rat) / 5 - _), Rat.mul_inv_cancel _ (by decide), Rat.mul_one,
          Rat.mul_assoc ((2 : Rat) / 15), Rat.mul_inv_cancel _ (by decide), Rat.mul_one] at hinv
      exact hinv
    rwa [h215] at hsub
  rcases I.eq5_of_eq6_core ha hC0 I.z hCz_le_t ((2 : Rat) / 15) (rat_div_nonneg (by decide) (by decide)) hextra with
    ⟨y0, _, h5⟩
  -- Show `(z : Rat) / 9 ≤ (1/3 - 3/28) * y0 + (z - y0) * (2/15)`.
  have hz9_le : (I.z : Rat) / 9 ≤ ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
      ((I.z - y0 : Nat) : Rat) * ((2 : Rat) / 15) := by
    have h1 : (1 : Rat) / 9 ≤ (1 : Rat) / 3 - (3 : Rat) / 28 := by
      apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 252)
      rw [rat_sub_mul,
          rat_div_mul_eq (by decide) (by
            change ((1 : Nat) : Rat) * ((252 : Nat) : Rat) = ((28 : Nat) : Rat) * ((9 : Nat) : Rat)
            rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
          rat_div_mul_eq (by decide) (by
            change ((1 : Nat) : Rat) * ((252 : Nat) : Rat) = ((84 : Nat) : Rat) * ((3 : Nat) : Rat)
            rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
          rat_div_mul_eq (by decide) (by
            change ((3 : Nat) : Rat) * ((252 : Nat) : Rat) = ((27 : Nat) : Rat) * ((28 : Nat) : Rat)
            rw [← Rat.natCast_mul, ← Rat.natCast_mul])]
      have h84 : ((84 : Nat) : Rat) = ((57 : Nat) : Rat) + ((27 : Nat) : Rat) := by rw [← Rat.natCast_add]
      rw [h84, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      exact_mod_cast (by omega : 28 ≤ 57)
    have h2 : (1 : Rat) / 9 ≤ (2 : Rat) / 15 := by
      apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 45)
      rw [rat_div_mul_eq (by decide) (by
            change ((1 : Nat) : Rat) * ((45 : Nat) : Rat) = ((5 : Nat) : Rat) * ((9 : Nat) : Rat)
            rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
          rat_div_mul_eq (by decide) (by
            change ((2 : Nat) : Rat) * ((45 : Nat) : Rat) = ((6 : Nat) : Rat) * ((15 : Nat) : Rat)
            rw [← Rat.natCast_mul, ← Rat.natCast_mul])]
      exact_mod_cast (by omega : 5 ≤ 6)
    have hsum : (I.z : Rat) / 9 ≤ (1 : Rat) / 9 * (y0 : Rat) + ((I.z - y0 : Nat) : Rat) * ((1 : Rat) / 9) := by
      rw [Rat.mul_comm ((1 : Rat) / 9) (y0 : Rat), ← Rat.add_mul, ← Rat.natCast_add,
          rat_mul_div_assoc, Rat.mul_one]
      exact rat_div_le_div_of_le_left (by decide) (by exact_mod_cast (by omega : I.z ≤ y0 + (I.z - y0)))
    exact Rat.le_trans hsum (rat_add_le_add
      (Rat.mul_le_mul_of_nonneg_right h1 Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_left h2 Rat.natCast_nonneg))
  -- Also `(3a - 2t - C) / 3 = (G - H) / 3 = G/3 - H/3`.
  have hrhs_eq : (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 + (I.H : Rat) / 3 = (I.G : Rat) / 3 := by
    rw [← rat_add_div]
    congr 1
    have hnat : I.G + 2 * I.t + I.C = 3 * I.a + I.H := by
      unfold w H P g G at *; omega
    have hcast : ((I.G + 2 * I.t + I.C : Nat) : Rat) = ((3 * I.a + I.H : Nat) : Rat) := by exact_mod_cast hnat
    rw [Rat.natCast_add (I.G + 2 * I.t), Rat.natCast_add, Rat.natCast_mul 2 I.t,
        Rat.natCast_add, Rat.natCast_mul 3 I.a] at hcast
    change (I.G : Rat) + 2 * (I.t : Rat) + (I.C : Rat) = 3 * (I.a : Rat) + (I.H : Rat) at hcast
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    calc 3 * (I.a : Rat) + -(2 * (I.t : Rat)) + -(I.C : Rat) + (I.H : Rat)
        = (3 * (I.a : Rat) + (I.H : Rat)) + -(2 * (I.t : Rat)) + -(I.C : Rat) := by ac_rfl
      _ = ((I.G : Rat) + 2 * (I.t : Rat) + (I.C : Rat)) + -(2 * (I.t : Rat)) + -(I.C : Rat) := by rw [← hcast]
      _ = (I.G : Rat) + (2 * (I.t : Rat) + -(2 * (I.t : Rat))) + ((I.C : Rat) + -(I.C : Rat)) := by ac_rfl
      _ = (I.G : Rat) := by rw [Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]
  have hU_eq : (I.U : Rat) / 9 = (I.u : Rat) / 9 + (I.z : Rat) / 9 := by
    unfold U; rw [Rat.natCast_add, rat_add_div]
  have hstep := Rat.le_trans
    (rat_add_le_add (Rat.le_refl (a := finSum (fun i : Fin (I.a + I.C) =>
      min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
      (I.u : Rat) / 9 + I.beta * (I.q : Rat))) hz9_le)
    (by rw [← Rat.add_assoc]; exact h5)
  have haddH := (Rat.add_le_add_right (c := (I.H : Rat) / 3)).mpr hstep
  rw [hrhs_eq] at haddH
  have hre : finSum (fun i : Fin (I.a + I.C) =>
        min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
      (I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 =
      (finSum (fun i : Fin (I.a + I.C) =>
        min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
      (I.u : Rat) / 9 + I.beta * (I.q : Rat) + (I.z : Rat) / 9) + (I.H : Rat) / 3 := by
    rw [hU_eq]; ac_rfl
  rwa [hre]

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
