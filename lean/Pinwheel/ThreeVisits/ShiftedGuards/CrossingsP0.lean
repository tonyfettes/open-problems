import Pinwheel.ThreeVisits.ShiftedGuards.Roles

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Crossing columns: general properties, harmonic-mean core, and `P = 0` bounds

Formalizes Section 5 ("The crossing columns") of `shifted_guards.md`:
- General crossing properties (`crossB_mono`, `crossEll_le_H`, `crossB_pos_iff`,
  `crossTau_bounds`, `crossTau_inj`, `crossX_strict_mono`, `crossX_ge_base`,
  `crossX_ge_btau`, `crossX_gt_U`, `crossX_gt_GH`).
- General long first wait lower bound (`long_ge_q_u_2H`) and the harmonic-mean
  excess inequality (`crossing_harmonic_excess`) valid for all `P`.
- Complete `P = 0` crossing bounds (`eq10_P0`, `q_u_ell_2H_le_D_P0`,
  `crossX_le_max_P0`, `crossX_le_sub_P0`, `cross_long_wait_P0`).
-/

/-! ## Private list and `Rat` helpers -/

private theorem filter_range_length_le (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter p).length ≤ n := by
  have h := List.length_filter_le p (List.range n)
  rwa [List.length_range] at h

private theorem filter_range_monotone_iff (n : Nat) (p : Nat → Bool)
    (hmono : ∀ i j, i ≤ j → j < n → p i = true → p j = true) :
    ∀ k, k < n → (p k = true ↔ n - ((List.range n).filter p).length ≤ k) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have ih' := ih (fun i j hij hj => hmono i j hij (by omega))
    have hle : ((List.range n).filter p).length ≤ n := filter_range_length_le n p
    rw [List.range_succ, List.filter_append, List.length_append]
    cases hpn : p n with
    | false =>
      have hnone : ∀ k, k < n → p k = false := by
        intro k hk
        cases hpk : p k with
        | false => rfl
        | true =>
          have := hmono k n (by omega) (by omega) hpk
          rw [hpn] at this; exact absurd this (by decide)
      have hzero : ((List.range n).filter p).length = 0 := by
        have hflt : (List.range n).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hpx
          have := hnone x (List.mem_range.mp hx)
          rw [this] at hpx; exact absurd hpx (by decide)
        rw [hflt]; rfl
      have hsing : ([n].filter p).length = 0 := by simp [hpn]
      rw [hzero, hsing, Nat.add_zero, Nat.sub_zero]
      intro k hk
      constructor
      · intro hpk
        by_cases hkn : k < n
        · have := hnone k hkn; rw [this] at hpk; exact absurd hpk (by decide)
        · have hkeq : k = n := by omega
          subst hkeq; rw [hpn] at hpk; exact absurd hpk (by decide)
      · intro hge; omega
    | true =>
      have hsing : ([n].filter p).length = 1 := by simp [hpn]
      rw [hsing]
      intro k hk
      have hsub : n + 1 - (((List.range n).filter p).length + 1) =
          n - ((List.range n).filter p).length := by omega
      rw [hsub]
      by_cases hkn : k < n
      · exact ih' k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        simp only [hpn, true_iff]
        omega

private theorem rat_sub_self_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_add_sub_assoc (a b c : Rat) : a + (b - c) = a + b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]

private theorem rat_sub_self_zero (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_sub_le_of_nonneg (a : Rat) {b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := rat_sub_le_sub_left hb a
  rwa [Rat.sub_eq_add_neg a 0, Rat.neg_zero, Rat.add_zero] at h

private theorem rat_lt_of_mul_lt_mul_right {a b c : Rat} (hc : 0 < c) (h : a * c < b * c) :
    a < b := by
  have hne : c ≠ 0 := rat_ne_zero_of_pos hc
  have hinv := Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr hc)
  rwa [Rat.mul_assoc a c c⁻¹, Rat.mul_inv_cancel _ hne, Rat.mul_one,
       Rat.mul_assoc b c c⁻¹, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hinv

private theorem rat_nat_mul_eq {a b c : Nat} (h : a * b = c) :
    (a : Rat) * (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_mul, h]

private theorem rat_nat_add_eq {a b c : Nat} (h : a + b = c) :
    (a : Rat) + (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_add, h]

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

private theorem rat_frac_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) := by
  rw [rat_div_lt_iff (rat_natCast_pos hb), Rat.mul_comm ((c : Rat) / (d : Rat)),
      rat_mul_div_assoc, rat_lt_div_iff (rat_natCast_pos hd)]
  have hcast : ((a * d : Nat) : Rat) < ((c * b : Nat) : Rat) := rat_natCast_lt h
  rw [Rat.mul_comm (b : Rat) (c : Rat)]
  simpa [Rat.natCast_mul] using hcast

private theorem rat_one_add_frac {a b c : Nat} (hb : 0 < b) (h : b + a = c) :
    (1 : Rat) + (a : Rat) / (b : Rat) = (c : Rat) / (b : Rat) := by
  have hbne : (b : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hb)
  have h1 : (1 : Rat) = (b : Rat) / (b : Rat) := by
    rw [Rat.div_def, Rat.mul_inv_cancel _ hbne]
  rw [h1, ← rat_add_div, ← Rat.natCast_add, h]

private theorem rat_one_sub_frac {a b c : Nat} (hb : 0 < b) (h : a + c = b) :
    (1 : Rat) - (a : Rat) / (b : Rat) = (c : Rat) / (b : Rat) := by
  have hbne : (b : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hb)
  have hadd : (c : Rat) / (b : Rat) + (a : Rat) / (b : Rat) = 1 := by
    rw [← rat_add_div, ← Rat.natCast_add, Nat.add_comm c a, h, Rat.div_def, Rat.mul_inv_cancel _ hbne]
  rw [← hadd, rat_sub_self_cancel]

private theorem rat_frac_add_eq {a b c d e f : Nat} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * d + c * b) * f = e * (b * d)) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat) := by
  have hbd : (0 : Rat) < (b : Rat) * (d : Rat) * (f : Rat) :=
    Rat.mul_pos (Rat.mul_pos (rat_natCast_pos hb) (rat_natCast_pos hd)) (rat_natCast_pos hf)
  have hbdne : (b : Rat) * (d : Rat) * (f : Rat) ≠ 0 := rat_ne_zero_of_pos hbd
  have hbne : (b : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hb)
  have hdne : (d : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hd)
  have hfne : (f : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hf)
  have hmul : ((a : Rat) / (b : Rat) + (c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat) * (f : Rat)) =
      ((e : Rat) / (f : Rat)) * ((b : Rat) * (d : Rat) * (f : Rat)) := by
    rw [Rat.add_mul]
    have h1 : (a : Rat) / (b : Rat) * ((b : Rat) * (d : Rat) * (f : Rat)) =
        ((a * d * f : Nat) : Rat) := by
      rw [Rat.mul_assoc (b : Rat), ← Rat.mul_assoc ((a : Rat) / (b : Rat)) (b : Rat),
          rat_div_mul_cancel hbne, ← Rat.mul_assoc, Rat.natCast_mul, Rat.natCast_mul]
    have h2 : (c : Rat) / (d : Rat) * ((b : Rat) * (d : Rat) * (f : Rat)) =
        ((c * b * f : Nat) : Rat) := by
      rw [Rat.mul_comm (b : Rat) (d : Rat), Rat.mul_assoc (d : Rat),
          ← Rat.mul_assoc ((c : Rat) / (d : Rat)) (d : Rat),
          rat_div_mul_cancel hdne, ← Rat.mul_assoc, Rat.natCast_mul, Rat.natCast_mul]
    have h3 : (e : Rat) / (f : Rat) * ((b : Rat) * (d : Rat) * (f : Rat)) =
        ((e * (b * d) : Nat) : Rat) := by
      rw [Rat.mul_comm ((b : Rat) * (d : Rat)) (f : Rat), ← Rat.mul_assoc,
          rat_div_mul_cancel hfne, Rat.natCast_mul, Rat.natCast_mul]
    rw [h1, h2, h3, ← Rat.natCast_add, ← Nat.add_mul, h]
  have hinv := congrArg (· * ((b : Rat) * (d : Rat) * (f : Rat))⁻¹) hmul
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hbdne, Rat.mul_one,
       Rat.mul_assoc, Rat.mul_inv_cancel _ hbdne, Rat.mul_one] at hinv

private theorem rat_frac_sub_eq {a b c d e f : Nat} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (e * d + c * f) * b = a * (d * f)) :
    (a : Rat) / (b : Rat) - (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat) := by
  have hadd : (e : Rat) / (f : Rat) + (c : Rat) / (d : Rat) = (a : Rat) / (b : Rat) := by
    apply rat_frac_add_eq hf hd hb
    rw [Nat.mul_comm f d]
    exact h
  rw [← hadd, rat_sub_self_cancel]

private theorem rat_mul_self_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  cases Rat.le_total (a := (0 : Rat)) (b := x) with
  | inl hx => exact Rat.mul_nonneg hx hx
  | inr hx =>
    have hnx : (0 : Rat) ≤ -x := by
      have h := rat_sub_le_sub_right hx x
      rw [rat_sub_self_zero, Rat.sub_eq_add_neg, Rat.zero_add] at h
      exact h
    have heq : (-x) * (-x) = x * x := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← heq]
    exact Rat.mul_nonneg hnx hnx

private theorem rat_sq_sub_le (A B : Rat) : (A - B) * (A + B) ≤ A * A := by
  have hsq : (0 : Rat) ≤ B * B := rat_mul_self_nonneg B
  have hexp : (A - B) * (A + B) + B * B = A * A := by
    rw [rat_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm B A,
        Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.add_assoc (A * A) (A * B) (-(A * B) + -(B * B)),
        ← Rat.add_assoc (A * B) (-(A * B)) (-(B * B)),
        Rat.add_neg_cancel, Rat.zero_add,
        Rat.add_assoc (A * A) (-(B * B)) (B * B),
        Rat.neg_add_cancel, Rat.add_zero]
  have hle := (Rat.add_le_add_left (c := (A - B) * (A + B))).mpr hsq
  rw [Rat.add_zero, hexp] at hle
  exact hle

private theorem rat_four_mul_le_sq_add (X Y : Rat) : 4 * X * Y ≤ (X + Y) * (X + Y) := by
  have hsq : (0 : Rat) ≤ (X - Y) * (X - Y) := rat_mul_self_nonneg (X - Y)
  have h4eq : (4 : Rat) = 2 + 2 := (rat_nat_add_eq (a := 2) (b := 2) (c := 4) rfl).symm
  have h2eq : (2 : Rat) = 1 + 1 := (rat_nat_add_eq (a := 1) (b := 1) (c := 2) rfl).symm
  have hexp : 4 * X * Y + (X - Y) * (X - Y) = (X + Y) * (X + Y) := by
    have h1 : (X - Y) * (X - Y) = X * X - 2 * X * Y + Y * Y := by
      rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Rat.mul_comm Y X,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
          Rat.sub_eq_add_neg,
          Rat.add_assoc (X * X) (-(X * Y)) (-(X * Y) + Y * Y),
          ← Rat.add_assoc (-(X * Y)) (-(X * Y)) (Y * Y),
          ← Rat.add_assoc (X * X) (-(X * Y) + -(X * Y)) (Y * Y)]
      congr 2
      rw [h2eq, Rat.add_mul, Rat.one_mul, Rat.add_mul, Rat.neg_add]
    have h2 : (X + Y) * (X + Y) = X * X + 2 * X * Y + Y * Y := by
      rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm Y X,
          Rat.add_assoc (X * X) (X * Y) (X * Y + Y * Y),
          ← Rat.add_assoc (X * Y) (X * Y) (Y * Y),
          ← Rat.add_assoc (X * X) (X * Y + X * Y) (Y * Y)]
      congr 2
      rw [h2eq, Rat.add_mul, Rat.one_mul, Rat.add_mul]
    rw [h1, h2]
    have h42 : 4 * X * Y + (-(2 * X * Y)) = 2 * X * Y := by
      rw [h4eq, Rat.add_mul, Rat.add_mul, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    rw [Rat.sub_eq_add_neg, ← Rat.add_assoc (4 * X * Y) (X * X + -(2 * X * Y)) (Y * Y),
        ← Rat.add_assoc (4 * X * Y) (X * X) (-(2 * X * Y)),
        Rat.add_comm (4 * X * Y) (X * X),
        Rat.add_assoc (X * X) (4 * X * Y) (-(2 * X * Y)), h42]
  have hle := (Rat.add_le_add_left (c := 4 * X * Y)).mpr hsq
  rw [Rat.add_zero, hexp] at hle
  exact hle

private theorem harmonic_mean_bound {X Y : Rat} (hX : 0 < X) (hY : 0 < Y) :
    (4 : Rat) / (X + Y) ≤ 1 / X + 1 / Y := by
  have hXY : (0 : Rat) < X + Y := rat_add_pos_of_pos_of_nonneg hX (Rat.le_of_lt hY)
  have hM : (0 : Rat) < X * Y * (X + Y) := Rat.mul_pos (Rat.mul_pos hX hY) hXY
  have hXne : X ≠ 0 := rat_ne_zero_of_pos hX
  have hYne : Y ≠ 0 := rat_ne_zero_of_pos hY
  have hXYne : X + Y ≠ 0 := rat_ne_zero_of_pos hXY
  apply rat_le_of_mul_le_mul_right hM
  have hl : (4 : Rat) / (X + Y) * (X * Y * (X + Y)) = 4 * X * Y := by
    rw [Rat.mul_comm (X * Y) (X + Y), ← Rat.mul_assoc, rat_div_mul_cancel hXYne, ← Rat.mul_assoc]
  have hr1 : (1 : Rat) / X * (X * Y * (X + Y)) = Y * (X + Y) := by
    rw [Rat.mul_assoc X Y (X + Y), ← Rat.mul_assoc, rat_div_mul_cancel hXne, Rat.one_mul]
  have hr2 : (1 : Rat) / Y * (X * Y * (X + Y)) = X * (X + Y) := by
    rw [Rat.mul_comm X Y, Rat.mul_assoc Y X (X + Y), ← Rat.mul_assoc,
        rat_div_mul_cancel hYne, Rat.one_mul]
  rw [hl, Rat.add_mul, hr1, hr2, ← Rat.add_mul, Rat.add_comm Y X]
  exact rat_four_mul_le_sq_add X Y

private theorem crossing_harmonic_step {D X Y S : Rat} (hD : 0 < D) (hX : 0 < X) (hY : 0 < Y)
    (hS : 0 ≤ S) (hsum : X + Y ≤ 4 * D + S) :
    (2 : Rat) - S / (2 * D) ≤ (2 * D) / X + (2 * D) / Y := by
  have h2D : (0 : Rat) < 2 * D := Rat.mul_pos (by decide) hD
  have h2Dne : 2 * D ≠ 0 := rat_ne_zero_of_pos h2D
  have hXY : (0 : Rat) < X + Y := rat_add_pos_of_pos_of_nonneg hX (Rat.le_of_lt hY)
  have h4DS : (0 : Rat) < 4 * D + S :=
    rat_add_pos_of_pos_of_nonneg (Rat.mul_pos (by decide) hD) hS
  have h4DSne : 4 * D + S ≠ 0 := rat_ne_zero_of_pos h4DS
  have hhm := Rat.mul_le_mul_of_nonneg_left (harmonic_mean_bound hX hY) (Rat.le_of_lt h2D)
  have hhm_l : (2 * D) * ((4 : Rat) / (X + Y)) = (8 * D) / (X + Y) := by
    have h24 : (2 : Rat) * 4 = 8 := rat_nat_mul_eq (a := 2) (b := 4) (c := 8) rfl
    rw [rat_mul_div_assoc, Rat.mul_comm (2 * D) 4, ← Rat.mul_assoc, Rat.mul_comm 4 2, h24]
  have hhm_r : (2 * D) * (1 / X + 1 / Y) = (2 * D) / X + (2 * D) / Y := by
    rw [Rat.mul_add, rat_mul_div_assoc, Rat.mul_one, rat_mul_div_assoc, Rat.mul_one]
  rw [hhm_l, hhm_r] at hhm
  have h8D_nn : (0 : Rat) ≤ 8 * D := Rat.mul_nonneg (by decide) (Rat.le_of_lt hD)
  have hmono : (8 * D) / (4 * D + S) ≤ (8 * D) / (X + Y) :=
    rat_div_le_div_of_le_right h8D_nn hXY hsum
  have hdiff : (2 : Rat) - S / (2 * D) ≤ (8 * D) / (4 * D + S) := by
    apply rat_le_of_mul_le_mul_right (Rat.mul_pos h2D h4DS)
    have hl : ((2 : Rat) - S / (2 * D)) * ((2 * D) * (4 * D + S)) = (4 * D - S) * (4 * D + S) := by
      have h22 : (2 : Rat) * 2 = 4 := rat_nat_mul_eq (a := 2) (b := 2) (c := 4) rfl
      rw [← Rat.mul_assoc, rat_sub_mul, ← Rat.mul_assoc 2 2 D, h22, rat_div_mul_cancel h2Dne]
    have hr : (8 * D) / (4 * D + S) * ((2 * D) * (4 * D + S)) = (4 * D) * (4 * D) := by
      have h82 : (8 : Rat) * 2 = 16 := rat_nat_mul_eq (a := 8) (b := 2) (c := 16) rfl
      have h44 : (4 : Rat) * 4 = 16 := rat_nat_mul_eq (a := 4) (b := 4) (c := 16) rfl
      rw [Rat.mul_comm (2 * D) (4 * D + S), ← Rat.mul_assoc, rat_div_mul_cancel h4DSne,
          ← Rat.mul_assoc (8 * D) 2 D, Rat.mul_comm (8 * D) 2, ← Rat.mul_assoc 2 8 D,
          Rat.mul_comm 2 8, h82, ← Rat.mul_assoc (4 * D) 4 D, Rat.mul_comm (4 * D) 4,
          ← Rat.mul_assoc 4 4 D, h44]
    rw [hl, hr]
    exact rat_sq_sub_le (4 * D) S
  exact Rat.le_trans hdiff (Rat.le_trans hmono hhm)

private theorem four_thirds_sub_bound {D v : Rat} (hD : 0 < D) (hv : 0 ≤ v) :
    (4 : Rat) / 3 - (4 * v) / (9 * D) ≤ (4 * D) / (3 * D + v) := by
  have h9D : (0 : Rat) < 9 * D := Rat.mul_pos (by decide) hD
  have h9Dne : 9 * D ≠ 0 := rat_ne_zero_of_pos h9D
  have h3Dv : (0 : Rat) < 3 * D + v :=
    rat_add_pos_of_pos_of_nonneg (Rat.mul_pos (by decide) hD) hv
  have h3Dvne : 3 * D + v ≠ 0 := rat_ne_zero_of_pos h3Dv
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos h9D h3Dv)
  have hl : ((4 : Rat) / 3 - (4 * v) / (9 * D)) * ((9 * D) * (3 * D + v)) =
      4 * ((3 * D - v) * (3 * D + v)) := by
    have h439 : (4 : Rat) / 3 * 9 = 12 :=
      rat_nat_div_mul (by omega : 0 < 3) (by omega : 4 * 9 = 12 * 3)
    have h43 : (4 : Rat) * 3 = 12 := rat_nat_mul_eq (a := 4) (b := 3) (c := 12) rfl
    rw [← Rat.mul_assoc, rat_sub_mul, ← Rat.mul_assoc ((4 : Rat) / 3) 9 D, h439,
        rat_div_mul_cancel h9Dne, ← h43, Rat.mul_assoc 4 3 D, ← rat_mul_sub, Rat.mul_assoc]
  have hr : (4 * D) / (3 * D + v) * ((9 * D) * (3 * D + v)) = 4 * ((3 * D) * (3 * D)) := by
    have h933 : (9 : Rat) = 3 * 3 := (rat_nat_mul_eq (a := 3) (b := 3) (c := 9) rfl).symm
    rw [Rat.mul_comm (9 * D) (3 * D + v), ← Rat.mul_assoc, rat_div_mul_cancel h3Dvne,
        h933, Rat.mul_assoc 4 D (3 * 3 * D), Rat.mul_assoc 3 3 D,
        ← Rat.mul_assoc D 3 (3 * D), Rat.mul_comm D 3, Rat.mul_assoc 3 D (3 * D)]
  rw [hl, hr]
  exact Rat.mul_le_mul_of_nonneg_left (rat_sq_sub_le (3 * D) v) (by decide)

private theorem rat_two_thirds_nonneg : (0 : Rat) ≤ (2 : Rat) / 3 :=
  rat_div_nonneg (by decide) (by decide)

private theorem rat_one_le_three_halves : (1 : Rat) ≤ (3 : Rat) / 2 := by
  rw [rat_le_div_iff (by decide : (0 : Rat) < 2), Rat.one_mul]; decide

namespace ReducedInput

/-! ## Private `ReducedInput` helpers -/

private theorem adjCost_ge_one_of_dVal_le_2D (I : ReducedInput) (i : Fin (I.a + I.t))
    (hd : I.dVal i ≤ 2 * I.D) : (1 : Rat) ≤ I.adjCost i := by
  by_cases hded : i.val < I.dedLen
  · exact Rat.le_trans rat_one_le_three_halves (I.adjCost_ded_ge_three_halves i hded)
  · have hratio := I.adjCost_ge_ratio i (by omega)
    have hd_pos : (0 : Rat) < (I.dVal i : Rat) := rat_natCast_pos (I.hd_pos i)
    have h1 : (1 : Rat) ≤ (2 * (I.D : Rat)) / (I.dVal i : Rat) := by
      rw [rat_le_div_iff hd_pos, Rat.one_mul]
      have hcast : (I.dVal i : Rat) ≤ ((2 * I.D : Nat) : Rat) := rat_natCast_le hd
      simpa [Rat.natCast_mul] using hcast
    exact Rat.le_trans h1 hratio

private theorem adjCost_ge_three_halves_of_lt_u (I : ReducedInput) (i : Fin (I.a + I.t))
    (hi : i.val < I.u) : (3 : Rat) / 2 ≤ I.adjCost i := by
  have hex := I.urgent_cost_ge_exact i hi
  have hnn : (0 : Rat) ≤ (I.a : Rat) / (2 * ((I.D + I.a : Nat) : Rat)) :=
    rat_div_nonneg Rat.natCast_nonneg
      (Rat.mul_pos (by decide) (rat_natCast_pos (by have := I.hD_pos; omega)))
  have h0 := (Rat.add_le_add_left (c := (3 : Rat) / 2)).mpr hnn
  rw [Rat.add_zero] at h0
  exact Rat.le_trans h0 hex

private theorem three_a_q_le_m_D (I : ReducedInput) : 3 * I.a * I.q ≤ I.m * I.D := by
  have h2 := I.eq2_bounds.2
  have hb := I.beta_ge
  have hstep1 : 3 * ((2 * (I.a : Rat)) / (I.D : Rat)) * (I.q : Rat) ≤ 2 * (I.m : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hb (by decide : (0 : Rat) ≤ 3)
    have h2' := Rat.mul_le_mul_of_nonneg_right h1 (Rat.natCast_nonneg (a := I.q))
    exact Rat.le_trans h2' h2
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
  have hmul := Rat.mul_le_mul_of_nonneg_right hstep1 (Rat.le_of_lt hD_rpos)
  have hl : 3 * ((2 * (I.a : Rat)) / (I.D : Rat)) * (I.q : Rat) * (I.D : Rat) =
      6 * (I.a : Rat) * (I.q : Rat) := by
    have h32 : (3 : Rat) * 2 = 6 := rat_nat_mul_eq (a := 3) (b := 2) (c := 6) rfl
    rw [rat_mul_right_comm (3 * ((2 * (I.a : Rat)) / (I.D : Rat))) (I.q : Rat) (I.D : Rat),
        Rat.mul_assoc 3 ((2 * (I.a : Rat)) / (I.D : Rat)) (I.D : Rat),
        rat_div_mul_cancel hD_ne, ← Rat.mul_assoc 3 2 (I.a : Rat), h32]
  rw [hl] at hmul
  have hnat : 6 * I.a * I.q ≤ 2 * I.m * I.D := by
    have hcast : ((6 * I.a * I.q : Nat) : Rat) ≤ ((2 * I.m * I.D : Nat) : Rat) := by
      simpa [Rat.natCast_mul] using hmul
    exact_mod_cast hcast
  have h1 : 6 * I.a * I.q = 2 * (3 * I.a * I.q) := by
    rw [← Nat.mul_assoc 2 (3 * I.a) I.q, ← Nat.mul_assoc 2 3 I.a]
  have h2' : 2 * I.m * I.D = 2 * (I.m * I.D) := Nat.mul_assoc 2 I.m I.D
  rw [h1, h2'] at hnat
  omega

private theorem H_pos_identities (I : ReducedInput) (ha : I.a < 2 * I.t) (hH : 0 < I.H) :
    I.w = 0 ∧ I.C = I.P ∧ I.A = I.a + I.P ∧ I.A + I.g = 2 * I.a ∧
    I.m = I.a - I.H ∧ I.g = I.a - I.P ∧ I.P < I.a ∧ I.H ≤ I.a := by
  have hCH := I.C_add_H_le_t ha
  have hCw := I.C_ge_w
  have hPm := I.P_le_m ha
  have ht := I.ht_le
  dsimp only [H, w, P, A, g, m] at *
  omega

/-! ## 1. General crossing properties -/

theorem crossB_mono (I : ReducedInput) (ha : I.a < 2 * I.t) {j₁ j₂ : Nat}
    (h12 : j₁ ≤ j₂) (h2 : j₂ < I.H) : I.crossB j₁ ≤ I.crossB j₂ := by
  have hA := I.A_eq ha
  unfold crossB
  have hs := I.sAt_sorted (by omega : I.A - 1 - j₂ ≤ I.A - 1 - j₁)
  omega

theorem crossEll_le_H (I : ReducedInput) : I.crossEll ≤ I.H :=
  filter_range_length_le I.H _

theorem crossB_pos_iff (I : ReducedInput) (ha : I.a < 2 * I.t) {j : Nat} (hj : j < I.H) :
    0 < I.crossB j ↔ I.H - I.crossEll ≤ j := by
  unfold crossEll
  have hmono : ∀ x y, x ≤ y → y < I.H →
      decide (0 < I.crossB x) = true → decide (0 < I.crossB y) = true := by
    intro x y hxy hy hx
    rw [decide_eq_true_eq] at hx ⊢
    have := I.crossB_mono ha hxy hy
    omega
  have h := filter_range_monotone_iff I.H (fun k => decide (0 < I.crossB k)) hmono j hj
  rwa [decide_eq_true_eq] at h

theorem crossTau_bounds (I : ReducedInput) {j : Nat} (hj : j < I.H) :
    I.q + I.u + 1 ≤ I.crossTau j ∧ I.crossTau j ≤ I.q + I.u + I.H := by
  have hell := I.crossEll_le_H
  unfold crossTau
  split
  · omega
  · split <;> omega

theorem crossTau_inj (I : ReducedInput) {j₁ j₂ : Nat} (h1 : j₁ < I.H) (h2 : j₂ < I.H)
    (heq : I.crossTau j₁ = I.crossTau j₂) : j₁ = j₂ := by
  have hell := I.crossEll_le_H
  unfold crossTau at heq
  split at heq
  · omega
  · split at heq <;> split at heq <;> omega

theorem crossX_strict_mono (I : ReducedInput) {j₁ j₂ : Nat} (h : j₁ < j₂) :
    I.crossX j₁ < I.crossX j₂ := by
  induction j₂ with
  | zero => omega
  | succ k ih =>
    have hstep : I.crossX k < I.crossX (k + 1) := by
      simp only [crossX]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    by_cases hlt : j₁ < k
    · exact Nat.lt_trans (ih hlt) hstep
    · have heq : j₁ = k := by omega
      rwa [heq]

theorem crossX_ge_base (I : ReducedInput) (j : Nat) : I.g + I.u + j ≤ I.crossX j := by
  induction j with
  | zero => simp [crossX]
  | succ k ih =>
    simp only [crossX]
    have hle := Nat.le_max_left (I.crossX k + 1) (I.crossB k + I.crossTau k)
    omega

theorem crossX_ge_btau (I : ReducedInput) (j : Nat) :
    I.crossB j + I.crossTau j ≤ I.crossX (j + 1) := by
  simp only [crossX]
  exact Nat.le_max_right _ _

theorem crossX_gt_U (I : ReducedInput) (_ha : I.a < 2 * I.t) {j : Nat} (_hj : j < I.H) :
    I.U < I.crossX (j + 1) := by
  have hzg := I.z_le_g
  have hmono : I.g + I.u < I.crossX (j + 1) := I.crossX_strict_mono (by omega : 0 < j + 1)
  unfold U
  omega

theorem crossX_gt_GH (I : ReducedInput) (ha : I.a < 2 * I.t) {j : Nat} (hj : j < I.H) :
    I.G + I.H < I.crossX (j + 1) := by
  have hw := (I.H_pos_identities ha (by omega)).1
  have hGH := I.G_add_H_eq ha
  have hmono : I.g + I.u < I.crossX (j + 1) := I.crossX_strict_mono (by omega : 0 < j + 1)
  omega

/-! ## 2. Long first waits: general bound and harmonic-mean excess core -/

private theorem long_ge_2D (I : ReducedInput) (ha : I.a < 2 * I.t) {j : Nat} (hj : j < I.H) :
    2 * I.D + I.u + (I.g + j + 1) ≤ I.dAt (I.A + I.g + j) := by
  have hCH := I.C_add_H_le_t ha
  have hhi : I.g + j < I.t - I.C := by unfold g; omega
  have h := I.dAt_ge_of_ge_A (I.g + j) hhi
  have heq : I.A + (I.g + j) = I.A + I.g + j := by omega
  rw [heq] at h
  omega

private theorem adjCost_ge_2D_div_E (I : ReducedInput) (ha : I.a < 2 * I.t)
    {j : Nat} (hj : j < I.H) (i : Fin (I.a + I.t)) (hi : i.val ≤ I.A + I.g + j) :
    (2 * (I.D : Rat)) / (I.dAt (I.A + I.g + j) : Rat) ≤ I.adjCost i := by
  have hAgH := I.A_add_g_add_H_eq ha
  have hE2D := I.long_ge_2D ha hj
  have hD_pos : 0 < I.D := I.hD_pos
  have hE_pos : (0 : Rat) < (I.dAt (I.A + I.g + j) : Rat) := rat_natCast_pos (by omega)
  by_cases hded : i.val < I.dedLen
  · have h32 := I.adjCost_ded_ge_three_halves i hded
    have hle1 : (2 * (I.D : Rat)) / (I.dAt (I.A + I.g + j) : Rat) ≤ 1 := by
      rw [rat_div_le_iff hE_pos, Rat.one_mul]
      have hcast : ((2 * I.D : Nat) : Rat) ≤ (I.dAt (I.A + I.g + j) : Rat) :=
        rat_natCast_le (by omega)
      simpa [Rat.natCast_mul] using hcast
    exact Rat.le_trans hle1 (Rat.le_trans rat_one_le_three_halves h32)
  · have hratio := I.adjCost_ge_ratio i (by omega)
    have hd_le : I.dVal i ≤ I.dAt (I.A + I.g + j) := by
      have hs := I.dAt_sorted hi (by omega)
      unfold dAt at hs
      rw [dite_eq_left i.isLt] at hs
      exact hs
    have h2D_nn : (0 : Rat) ≤ 2 * (I.D : Rat) :=
      Rat.mul_nonneg (by decide) Rat.natCast_nonneg
    have hdiv := rat_div_le_div_of_le_right h2D_nn (rat_natCast_pos (I.hd_pos i))
      (rat_natCast_le hd_le)
    exact Rat.le_trans hdiv hratio

private theorem long_ge_q_u_2H_pos_excess (I : ReducedInput) {j : Nat} (hj : j < I.H) :
    ((I.a : Rat) / (I.D : Rat)) * ((I.q + I.u + 2 * I.H : Nat) : Rat) <
      ((j + 1 : Nat) : Rat) + ((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3) +
        I.beta * (I.q : Rat) + (I.u : Rat) * ((1 : Rat) / 2) := by
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
  have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
  have h1 : ((I.a : Rat) / (I.D : Rat)) * (I.q : Rat) ≤ I.beta * (I.q : Rat) := by
    have haD : (I.a : Rat) / (I.D : Rat) ≤ (2 * (I.a : Rat)) / (I.D : Rat) := by
      apply rat_div_le_div_of_le_left hD_rpos
      have hcast : (I.a : Rat) ≤ ((2 * I.a : Nat) : Rat) := rat_natCast_le (by omega)
      simpa [Rat.natCast_mul] using hcast
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans haD I.beta_ge) Rat.natCast_nonneg
  have h2 : ((I.a : Rat) / (I.D : Rat)) * (I.u : Rat) ≤ (I.u : Rat) * ((1 : Rat) / 2) := by
    rw [Rat.mul_comm (I.u : Rat)]
    have haD : (I.a : Rat) / (I.D : Rat) ≤ (1 : Rat) / 2 := by
      rw [rat_div_le_iff hD_rpos, Rat.mul_comm ((1 : Rat) / 2), rat_mul_div_assoc,
          Rat.mul_one, rat_le_div_iff (by decide : (0 : Rat) < 2)]
      have hcast : ((I.a * 2 : Nat) : Rat) ≤ (I.D : Rat) := rat_natCast_le (by omega)
      simpa [Rat.natCast_mul] using hcast
    exact Rat.mul_le_mul_of_nonneg_right haD Rat.natCast_nonneg
  have h3 : ((I.a : Rat) / (I.D : Rat)) * ((2 * I.H : Nat) : Rat) <
      ((j + 1 : Nat) : Rat) + ((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3) := by
    have h3D : (0 : Rat) < 3 * (I.D : Rat) := Rat.mul_pos (by decide) hD_rpos
    have h3_ne : (3 : Rat) ≠ 0 := by decide
    have hlt : ((I.a : Rat) / (I.D : Rat)) * ((2 * I.H : Nat) : Rat) * (3 * (I.D : Rat)) <
        (((j + 1 : Nat) : Rat) + ((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3)) *
          (3 * (I.D : Rat)) := by
      have hl : ((I.a : Rat) / (I.D : Rat)) * ((2 * I.H : Nat) : Rat) * (3 * (I.D : Rat)) =
          ((6 * I.a * I.H : Nat) : Rat) := by
        have h23 : (2 : Rat) * 3 = 6 := rat_nat_mul_eq (a := 2) (b := 3) (c := 6) rfl
        calc ((I.a : Rat) / (I.D : Rat)) * ((2 * I.H : Nat) : Rat) * (3 * (I.D : Rat))
            = ((I.a : Rat) / (I.D : Rat)) * (I.D : Rat) * (((2 * I.H : Nat) : Rat) * 3) := by
              rw [Rat.mul_comm 3 (I.D : Rat), Rat.mul_assoc ((I.a : Rat) / (I.D : Rat)),
                  ← Rat.mul_assoc ((2 * I.H : Nat) : Rat) (I.D : Rat) 3,
                  Rat.mul_comm ((2 * I.H : Nat) : Rat) (I.D : Rat),
                  Rat.mul_assoc (I.D : Rat), ← Rat.mul_assoc]
          _ = (I.a : Rat) * ((2 * (I.H : Rat)) * 3) := by
              rw [rat_div_mul_cancel hD_ne, Rat.natCast_mul]; rfl
          _ = (I.a : Rat) * (6 * (I.H : Rat)) := by
              rw [rat_mul_right_comm 2 (I.H : Rat) 3, h23]
          _ = 6 * (I.a : Rat) * (I.H : Rat) := by
              rw [← Rat.mul_assoc, Rat.mul_comm (I.a : Rat) 6]
          _ = ((6 * I.a * I.H : Nat) : Rat) := by simp [Rat.natCast_mul]
      have hr : (((j + 1 : Nat) : Rat) + ((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3)) *
          (3 * (I.D : Rat)) = (((3 * (j + 1) + 2 * (I.H - (j + 1))) * I.D : Nat) : Rat) := by
        rw [Rat.add_mul, ← Rat.mul_assoc ((j + 1 : Nat) : Rat) 3 (I.D : Rat),
            Rat.mul_comm ((j + 1 : Nat) : Rat) 3,
            ← Rat.mul_assoc (((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3)) 3 (I.D : Rat),
            Rat.mul_assoc ((I.H - (j + 1) : Nat) : Rat) ((2 : Rat) / 3) 3,
            rat_div_mul_cancel h3_ne, Rat.mul_comm ((I.H - (j + 1) : Nat) : Rat) 2,
            ← Rat.add_mul]
        simp [Rat.natCast_add, Rat.natCast_mul]
      rw [hl, hr]
      have hnat : 6 * I.a * I.H < (3 * (j + 1) + 2 * (I.H - (j + 1))) * I.D := by
        have h6 : 6 * I.a * I.H ≤ 2 * I.H * I.D := by
          have hm := Nat.mul_le_mul_right I.H (by omega : 6 * I.a ≤ 2 * I.D)
          have hrew : 2 * I.D * I.H = 2 * I.H * I.D := by
            rw [Nat.mul_assoc, Nat.mul_comm I.D I.H, ← Nat.mul_assoc]
          rwa [hrew] at hm
        have hstrict : 2 * I.H * I.D < (2 * I.H + (j + 1)) * I.D :=
          Nat.mul_lt_mul_of_pos_right (by omega) hD_pos
        have heq : 3 * (j + 1) + 2 * (I.H - (j + 1)) = 2 * I.H + (j + 1) := by omega
        rw [heq]; omega
      exact rat_natCast_lt hnat
    have hinv := Rat.mul_lt_mul_of_pos_right hlt (Rat.inv_pos.mpr h3D)
    have h3Dne : 3 * (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos h3D
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ h3Dne, Rat.mul_one,
         Rat.mul_assoc, Rat.mul_inv_cancel _ h3Dne, Rat.mul_one] at hinv
  have hexp : ((I.a : Rat) / (I.D : Rat)) * ((I.q + I.u + 2 * I.H : Nat) : Rat) =
      ((I.a : Rat) / (I.D : Rat)) * ((2 * I.H : Nat) : Rat) +
      ((I.a : Rat) / (I.D : Rat)) * (I.q : Rat) +
      ((I.a : Rat) / (I.D : Rat)) * (I.u : Rat) := by
    rw [Rat.natCast_add (I.q + I.u) (2 * I.H), Rat.natCast_add I.q I.u,
        Rat.mul_add, Rat.mul_add, Rat.add_comm _ (((I.a : Rat) / (I.D : Rat)) * ((2 * I.H : Nat) : Rat)),
        ← Rat.add_assoc]
  rw [hexp]
  exact rat_add_lt_add_of_lt_of_le (rat_add_lt_add_of_lt_of_le h3 h1) h2

theorem long_ge_q_u_2H (I : ReducedInput) (ha : I.a < 2 * I.t) {j : Nat} (hj : j < I.H) :
    2 * I.D + I.q + I.u + 2 * I.H ≤ I.dAt (I.A + I.g + j) := by
  by_cases hle : 2 * I.D + I.q + I.u + 2 * I.H ≤ I.dAt (I.A + I.g + j)
  · exact hle
  · exfalso
    have hlt_E : I.dAt (I.A + I.g + j) < 2 * I.D + I.q + I.u + 2 * I.H := by omega
    rcases I.H_pos_identities ha (by omega) with ⟨_, _, _, hAg, _, _, _, _⟩
    have hAgH := I.A_add_g_add_H_eq ha
    have hE2D := I.long_ge_2D ha hj
    have hD_pos : 0 < I.D := I.hD_pos
    have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
    let E : Nat := I.dAt (I.A + I.g + j)
    have hE_pos : (0 : Rat) < (E : Rat) := rat_natCast_pos (by omega)
    have hE_ne : (E : Rat) ≠ 0 := rat_ne_zero_of_pos hE_pos
    let N : Nat := 2 * I.a + (j + 1)
    have hN_le : N ≤ I.a + I.t := by dsimp only [N]; omega
    have hu_le_N : I.u ≤ N := by have := I.u_lt_a; dsimp only [N]; omega
    have hsp1 := finSum_split hN_le I.adjCost
    have hsp2 := finSum_split hu_le_N (fun i : Fin N => I.adjCost ⟨i.val, by omega⟩)
    have hp1 : (I.u : Rat) * ((2 * (I.D : Rat)) / (E : Rat) + (1 : Rat) / 2) ≤
        finSum (fun i : Fin I.u => I.adjCost ⟨i.val, by omega⟩) := by
      rw [← finSum_const]
      apply finSum_le; intro i
      have h32 := I.adjCost_ge_three_halves_of_lt_u ⟨i.val, by omega⟩ i.isLt
      have hle1 : (2 * (I.D : Rat)) / (E : Rat) ≤ 1 := by
        rw [rat_div_le_iff hE_pos, Rat.one_mul]
        have hcast : ((2 * I.D : Nat) : Rat) ≤ (E : Rat) := rat_natCast_le (by omega)
        simpa [Rat.natCast_mul] using hcast
      have hadd := (Rat.add_le_add_right (c := (1 : Rat) / 2)).mpr hle1
      have h12 : (1 : Rat) + (1 : Rat) / 2 = (3 : Rat) / 2 :=
        rat_one_add_frac (a := 1) (b := 2) (c := 3) (by omega) rfl
      rw [h12] at hadd
      exact Rat.le_trans hadd h32
    have hp2 : ((N - I.u : Nat) : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) ≤
        finSum (fun i : Fin (N - I.u) => I.adjCost ⟨I.u + i.val, by omega⟩) := by
      rw [← finSum_const]
      apply finSum_le; intro i
      exact I.adjCost_ge_2D_div_E ha hj ⟨I.u + i.val, by omega⟩ (by dsimp only [N]; omega)
    have hp3 : ((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3) ≤
        finSum (fun i : Fin (I.a + I.t - N) => I.adjCost ⟨N + i.val, by omega⟩) := by
      have hlen : I.a + I.t - N = I.H - (j + 1) := by dsimp only [N]; omega
      have hcongr : finSum (fun i : Fin (I.a + I.t - N) => I.adjCost ⟨N + i.val, by omega⟩) =
          finSum (fun i : Fin (I.H - (j + 1)) => I.adjCost ⟨N + i.val, by omega⟩) :=
        finSum_congr_len hlen (fun _ => rfl)
      rw [hcongr, ← finSum_const]
      apply finSum_le; intro i
      exact I.adjCost_ge_two_thirds _
    have hsum_ge : (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) +
        (I.u : Rat) * ((1 : Rat) / 2) +
        ((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3) +
        I.beta * (I.q : Rat) ≤ 2 * (I.a : Rat) := by
      have h12 : (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) + (I.u : Rat) * ((1 : Rat) / 2) ≤
          finSum (fun i : Fin N => I.adjCost ⟨i.val, by omega⟩) := by
        rw [hsp2]
        have hcomb := rat_add_le_add hp1 hp2
        have hre : (I.u : Rat) * ((2 * (I.D : Rat)) / (E : Rat) + (1 : Rat) / 2) +
            ((N - I.u : Nat) : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) =
            (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) + (I.u : Rat) * ((1 : Rat) / 2) := by
          rw [Rat.mul_add, Rat.add_assoc, Rat.add_comm ((I.u : Rat) * ((1 : Rat) / 2)),
              ← Rat.add_assoc, ← Rat.add_mul, ← Rat.natCast_add, Nat.add_sub_of_le hu_le_N]
        rwa [hre] at hcomb
      have h123 := rat_add_le_add h12 hp3
      rw [← hsp1] at h123
      exact Rat.le_trans ((Rat.add_le_add_right (c := I.beta * (I.q : Rat))).mpr h123) I.hbudget'
    have hNE_le : (N : Rat) / (E : Rat) ≤ (I.a : Rat) / (I.D : Rat) := by
      have hnn1 : (0 : Rat) ≤ (I.u : Rat) * ((1 : Rat) / 2) :=
        Rat.mul_nonneg Rat.natCast_nonneg (rat_div_nonneg (by decide) (by decide))
      have hnn2 : (0 : Rat) ≤ ((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3) :=
        Rat.mul_nonneg Rat.natCast_nonneg rat_two_thirds_nonneg
      have hnn3 : (0 : Rat) ≤ I.beta * (I.q : Rat) :=
        Rat.mul_nonneg I.beta_nonneg Rat.natCast_nonneg
      have hN2D : (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) ≤ 2 * (I.a : Rat) := by
        have h0 := rat_add_le_add (rat_add_le_add hnn1 hnn2) hnn3
        rw [Rat.zero_add, Rat.zero_add] at h0
        have h1 := (Rat.add_le_add_left (c := (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)))).mpr h0
        rw [Rat.add_zero, ← Rat.add_assoc, ← Rat.add_assoc] at h1
        exact Rat.le_trans h1 hsum_ge
      have hm := Rat.mul_le_mul_of_nonneg_right hN2D (Rat.le_of_lt hE_pos)
      have hl : (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) * (E : Rat) =
          2 * ((N : Rat) * (I.D : Rat)) := by
        rw [Rat.mul_assoc, rat_div_mul_cancel hE_ne, ← Rat.mul_assoc,
            Rat.mul_comm (N : Rat) 2, Rat.mul_assoc]
      rw [hl, Rat.mul_assoc 2 (I.a : Rat)] at hm
      have hND : (N : Rat) * (I.D : Rat) ≤ (I.a : Rat) * (E : Rat) := by
        have h12nn : (0 : Rat) ≤ (1 : Rat) / 2 := rat_div_nonneg (by decide) (by decide)
        have h := Rat.mul_le_mul_of_nonneg_left hm h12nn
        have h12 : ((1 : Rat) / 2) * 2 = 1 := rat_div_mul_cancel (by decide : (2 : Rat) ≠ 0)
        rwa [← Rat.mul_assoc, h12, Rat.one_mul, ← Rat.mul_assoc, h12, Rat.one_mul] at h
      rw [rat_div_le_iff hE_pos, Rat.mul_comm ((I.a : Rat) / (I.D : Rat)),
          rat_mul_div_assoc, rat_le_div_iff hD_rpos]
      rwa [Rat.mul_comm (E : Rat) (I.a : Rat)]
    have hN_ge : (N : Rat) - ((I.a : Rat) / (I.D : Rat)) * ((I.q + I.u + 2 * I.H : Nat) : Rat) ≤
        (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) := by
      have hid : (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) +
          ((E - 2 * I.D : Nat) : Rat) * ((N : Rat) / (E : Rat)) = (N : Rat) := by
        have hadd : 2 * (I.D : Rat) + ((E - 2 * I.D : Nat) : Rat) = (E : Rat) := by
          have hnat : 2 * I.D + (E - 2 * I.D) = E := by omega
          have hcast : ((2 * I.D + (E - 2 * I.D) : Nat) : Rat) = (E : Rat) := by rw [hnat]
          simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
        calc (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) +
              ((E - 2 * I.D : Nat) : Rat) * ((N : Rat) / (E : Rat))
            = ((N : Rat) * (2 * (I.D : Rat))) / (E : Rat) +
              ((N : Rat) * ((E - 2 * I.D : Nat) : Rat)) / (E : Rat) := by
              rw [rat_mul_div_assoc, rat_mul_div_assoc, Rat.mul_comm ((E - 2 * I.D : Nat) : Rat)]
          _ = ((N : Rat) * (2 * (I.D : Rat)) + (N : Rat) * ((E - 2 * I.D : Nat) : Rat)) / (E : Rat) :=
              (rat_add_div _ _ _).symm
          _ = ((N : Rat) * (2 * (I.D : Rat) + ((E - 2 * I.D : Nat) : Rat))) / (E : Rat) := by
              rw [← Rat.mul_add]
          _ = (N : Rat) * (E : Rat) / (E : Rat) := by rw [hadd]
          _ = (N : Rat) := rat_mul_div_cancel_right hE_ne
      have herr1 : ((E - 2 * I.D : Nat) : Rat) * ((N : Rat) / (E : Rat)) ≤
          ((I.a : Rat) / (I.D : Rat)) * ((I.q + I.u + 2 * I.H : Nat) : Rat) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hNE_le (Rat.natCast_nonneg (a := E - 2 * I.D))
        have h2 := Rat.mul_le_mul_of_nonneg_left
          (rat_natCast_le (by omega : E - 2 * I.D ≤ I.q + I.u + 2 * I.H))
          (rat_div_nonneg (Rat.natCast_nonneg (a := I.a)) hD_rpos)
        rw [Rat.mul_comm ((E - 2 * I.D : Nat) : Rat) ((I.a : Rat) / (I.D : Rat))] at h1
        exact Rat.le_trans h1 h2
      have hsub := rat_sub_le_sub_left herr1 (N : Rat)
      have heq : (N : Rat) - ((E - 2 * I.D : Nat) : Rat) * ((N : Rat) / (E : Rat)) =
          (N : Rat) * ((2 * (I.D : Rat)) / (E : Rat)) := by
        have h := congrArg (· - ((E - 2 * I.D : Nat) : Rat) * ((N : Rat) / (E : Rat))) hid.symm
        rwa [rat_sub_self_cancel] at h
      rwa [heq] at hsub
    have hcomb := Rat.le_trans ((Rat.add_le_add_right (c := I.beta * (I.q : Rat))).mpr
      ((Rat.add_le_add_right (c := ((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3))).mpr
        ((Rat.add_le_add_right (c := (I.u : Rat) * ((1 : Rat) / 2))).mpr hN_ge))) hsum_ge
    have hNcast : (N : Rat) = 2 * (I.a : Rat) + ((j + 1 : Nat) : Rat) := by
      dsimp only [N]; simp [Rat.natCast_add, Rat.natCast_mul]
    rw [hNcast] at hcomb
    have hadd := (Rat.add_le_add_right
      (c := ((I.a : Rat) / (I.D : Rat)) * ((I.q + I.u + 2 * I.H : Nat) : Rat))).mpr hcomb
    have hre : ∀ A B E U H Q : Rat,
        (A + B - E) + U + H + Q + E = A + (B + H + Q + U) := by
      intro A B E U H Q
      rw [Rat.sub_eq_add_neg, Rat.add_assoc (A + B) (-E) U, Rat.add_comm (-E) U,
          ← Rat.add_assoc (A + B) U (-E), Rat.add_assoc (A + B + U) (-E) H,
          Rat.add_comm (-E) H, ← Rat.add_assoc (A + B + U) H (-E),
          Rat.add_assoc (A + B + U + H) (-E) Q, Rat.add_comm (-E) Q,
          ← Rat.add_assoc (A + B + U + H) Q (-E), Rat.add_assoc (A + B + U + H + Q) (-E) E,
          Rat.neg_add_cancel, Rat.add_zero]
      rw [Rat.add_assoc A B U, Rat.add_assoc A (B + U) H, Rat.add_assoc A (B + U + H) Q]
      congr 1
      rw [Rat.add_assoc B U H, Rat.add_comm U H, ← Rat.add_assoc B H U,
          Rat.add_assoc (B + H) U Q, Rat.add_comm U Q, ← Rat.add_assoc (B + H) Q U]
    rw [hre] at hadd
    have hcancel := (Rat.add_le_add_left (c := 2 * (I.a : Rat))).mp hadd
    exact rat_not_le_of_lt (I.long_ge_q_u_2H_pos_excess hj) hcancel

private theorem crossing_E_lt_4D (I : ReducedInput) (ha : I.a < 2 * I.t)
    {j : Nat} (hj : j < I.H)
    (hE : I.dAt (I.A + I.g + j) < 2 * I.D + I.crossB j + I.q + I.u + (j + 1)) :
    I.dAt (I.A + I.g + j) < 4 * I.D := by
  rcases I.H_pos_identities ha (by omega) with ⟨_, _, _, _, hm, _, _, _⟩
  have h4a := I.h4a_le_D
  have h3q := I.three_a_q_le_m_D
  have ha_pos := I.ha_pos
  have hq3 : 3 * I.q ≤ I.D := by
    have h1 : 3 * I.a * I.q ≤ I.a * I.D := Nat.le_trans h3q (Nat.mul_le_mul_right I.D (by omega))
    have h2 : I.a * (3 * I.q) ≤ I.a * I.D := by
      have hrew : 3 * I.a * I.q = I.a * (3 * I.q) := by
        rw [Nat.mul_comm 3 I.a, Nat.mul_assoc]
      rwa [hrew] at h1
    exact Nat.le_of_mul_le_mul_left h2 ha_pos
  have hu : I.u < I.a := I.u_lt_a
  have hH_le_a : I.H ≤ I.a := by have := I.ht_le; unfold H; omega
  have hb_le : I.crossB j ≤ I.D := Nat.sub_le _ _
  omega

private theorem crossing_harmonic_cost_low (I : ReducedInput) (ha : I.a < 2 * I.t)
    {j : Nat} (hj : j < I.H) (hb : 0 < I.crossB j)
    (hE : I.dAt (I.A + I.g + j) < 2 * I.D + I.crossB j + I.q + I.u + (j + 1))
    (i : Fin (I.a + I.t)) (hi : i.val < I.A - j) :
    1 + (1 - (2 * (I.D : Rat)) / (I.dAt (I.A + I.g + j) : Rat)) -
      ((I.q + I.u + (j + 1) : Nat) : Rat) / (2 * (I.D : Rat)) ≤ I.adjCost i := by
  have hA := I.A_eq ha
  have hE2D := I.long_ge_2D ha hj
  have hE4D := I.crossing_E_lt_4D ha hj hE
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  let E : Nat := I.dAt (I.A + I.g + j)
  let δ : Rat := 1 - (2 * (I.D : Rat)) / (E : Rat)
  let ε : Rat := ((I.q + I.u + (j + 1) : Nat) : Rat) / (2 * (I.D : Rat))
  have hE_rpos : (0 : Rat) < (E : Rat) := rat_natCast_pos (by omega)
  have hε_nn : (0 : Rat) ≤ ε :=
    rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) hD_rpos)
  by_cases hded : i.val < I.dedLen
  · have h32 := I.adjCost_ded_ge_three_halves i hded
    have hδ_le : δ ≤ (1 : Rat) / 2 := by
      have hhalf : (1 : Rat) / 2 ≤ (2 * (I.D : Rat)) / (E : Rat) := by
        rw [rat_le_div_iff hE_rpos, Rat.mul_comm ((1 : Rat) / 2), rat_mul_div_assoc,
            Rat.mul_one, rat_div_le_iff (by decide : (0 : Rat) < 2)]
        have hcast : (E : Rat) ≤ ((4 * I.D : Nat) : Rat) := rat_natCast_le (by omega)
        have h22 : 2 * (I.D : Rat) * 2 = ((4 * I.D : Nat) : Rat) := by
          have h22' : (2 : Rat) * 2 = 4 := rat_nat_mul_eq (a := 2) (b := 2) (c := 4) rfl
          rw [rat_mul_right_comm, h22', Rat.natCast_mul]; rfl
        rwa [h22]
      have hsub := rat_sub_le_sub_left hhalf 1
      have h12 : (1 : Rat) - (1 : Rat) / 2 = (1 : Rat) / 2 :=
        rat_one_sub_frac (a := 1) (b := 2) (c := 1) (by omega) rfl
      rwa [h12] at hsub
    have h1 : 1 + δ - ε ≤ 1 + δ := rat_sub_le_of_nonneg (1 + δ) hε_nn
    have h2 : 1 + δ ≤ (3 : Rat) / 2 := by
      have h := (Rat.add_le_add_left (c := (1 : Rat))).mpr hδ_le
      have h12 : (1 : Rat) + (1 : Rat) / 2 = (3 : Rat) / 2 :=
        rat_one_add_frac (a := 1) (b := 2) (c := 3) (by omega) rfl
      rwa [h12] at h
    exact Rat.le_trans h1 (Rat.le_trans h2 h32)
  · have hratio := I.adjCost_ge_ratio i (by omega)
    have hs_le : I.s i ≤ I.sAt (I.A - 1 - j) := by
      have hs := I.sAt_sorted (by omega : i.val ≤ I.A - 1 - j)
      unfold sAt at hs; rwa [dite_eq_left i.isLt] at hs
    have hs_lt_D : I.s i < I.D := by unfold crossB at hb; omega
    have hd_eq : I.dVal i = I.D + I.s i := I.hs_eq_sub_of_lt i hs_lt_D
    have hd_le : I.dVal i ≤ 2 * I.D - I.crossB j := by unfold crossB at hb ⊢; omega
    have hb_le_D : I.crossB j ≤ I.D := Nat.sub_le _ _
    have hX_pos : (0 : Rat) < ((2 * I.D - I.crossB j : Nat) : Rat) :=
      rat_natCast_pos (by omega)
    have h2D_nn : (0 : Rat) ≤ 2 * (I.D : Rat) :=
      Rat.mul_nonneg (by decide) Rat.natCast_nonneg
    have hdiv : (2 * (I.D : Rat)) / ((2 * I.D - I.crossB j : Nat) : Rat) ≤
        (2 * (I.D : Rat)) / (I.dVal i : Rat) :=
      rat_div_le_div_of_le_right h2D_nn (rat_natCast_pos (I.hd_pos i)) (rat_natCast_le hd_le)
    have hsum_le : ((2 * I.D - I.crossB j : Nat) : Rat) + (E : Rat) ≤
        4 * (I.D : Rat) + ((I.q + I.u + (j + 1) : Nat) : Rat) := by
      have hnat : (2 * I.D - I.crossB j) + E ≤ 4 * I.D + (I.q + I.u + (j + 1)) := by omega
      have hcast := rat_natCast_le hnat
      simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
    have hstep := crossing_harmonic_step hD_rpos hX_pos hE_rpos
      (Rat.natCast_nonneg (a := I.q + I.u + (j + 1))) hsum_le
    have hsub := rat_sub_le_sub_right hstep ((2 * (I.D : Rat)) / (E : Rat))
    have hrhs : (2 * (I.D : Rat)) / ((2 * I.D - I.crossB j : Nat) : Rat) +
        (2 * (I.D : Rat)) / (E : Rat) - (2 * (I.D : Rat)) / (E : Rat) =
        (2 * (I.D : Rat)) / ((2 * I.D - I.crossB j : Nat) : Rat) :=
      rat_sub_self_cancel _ _
    have hlhs : 1 + δ - ε = 2 - ε - (2 * (I.D : Rat)) / (E : Rat) := by
      dsimp only [δ]
      have h11 : (1 : Rat) + 1 = 2 := rat_nat_add_eq (a := 1) (b := 1) (c := 2) rfl
      rw [rat_add_sub_assoc, h11, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc 2 (-((2 * (I.D : Rat)) / (E : Rat))) (-ε),
          Rat.add_comm (-((2 * (I.D : Rat)) / (E : Rat))) (-ε),
          ← Rat.add_assoc 2 (-ε) (-((2 * (I.D : Rat)) / (E : Rat)))]
    rw [hrhs, ← hlhs] at hsub
    exact Rat.le_trans hsub (Rat.le_trans hdiv hratio)

private theorem crossing_harmonic_alg (a P j N1 N2 : Nat) (δ ε : Rat)
    (h1 : N1 + j = a + P) (h2 : N2 = 2 * a + (j + 1)) (h12 : N1 ≤ N2) :
    (N1 : Rat) * (1 + δ - ε) + ((N2 - N1 : Nat) : Rat) * (1 - δ) =
      2 * (a : Rat) + ((j + 1 : Nat) : Rat) + ((2 * P + 2 : Nat) : Rat) * δ -
        3 * ((j + 1 : Nat) : Rat) * δ - (N1 : Rat) * ε := by
  have hN2_sub : ((N2 - N1 : Nat) : Rat) = (N2 : Rat) - (N1 : Rat) := by
    have hadd : ((N2 - N1 : Nat) : Rat) + (N1 : Rat) = (N2 : Rat) := by
      rw [← Rat.natCast_add, Nat.sub_add_cancel h12]
    rw [← hadd, rat_sub_self_cancel]
  have h2N1 : (2 : Rat) * (N1 : Rat) - (N2 : Rat) =
      ((2 * P + 2 : Nat) : Rat) - 3 * ((j + 1 : Nat) : Rat) := by
    have hnat : 2 * N1 + 3 * (j + 1) = N2 + (2 * P + 2) := by omega
    have hcast : ((2 * N1 + 3 * (j + 1) : Nat) : Rat) = ((N2 + (2 * P + 2) : Nat) : Rat) := by
      rw [hnat]
    have hcast' : 2 * (N1 : Rat) + 3 * ((j + 1 : Nat) : Rat) =
        (N2 : Rat) + ((2 * P + 2 : Nat) : Rat) := by
      simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
    have hsub1 := congrArg (· - (N2 : Rat)) hcast'
    have hsub2 := congrArg (· - 3 * ((j + 1 : Nat) : Rat)) hsub1
    have hl : 2 * (N1 : Rat) + 3 * ((j + 1 : Nat) : Rat) - (N2 : Rat) - 3 * ((j + 1 : Nat) : Rat) =
        2 * (N1 : Rat) - (N2 : Rat) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc (2 * (N1 : Rat)) (3 * ((j + 1 : Nat) : Rat)) (-(N2 : Rat)),
          Rat.add_comm (3 * ((j + 1 : Nat) : Rat)) (-(N2 : Rat)),
          ← Rat.add_assoc (2 * (N1 : Rat)) (-(N2 : Rat)) (3 * ((j + 1 : Nat) : Rat)),
          Rat.add_assoc _ (3 * ((j + 1 : Nat) : Rat)) (-(3 * ((j + 1 : Nat) : Rat))),
          Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
    have hr : (N2 : Rat) + ((2 * P + 2 : Nat) : Rat) - (N2 : Rat) - 3 * ((j + 1 : Nat) : Rat) =
        ((2 * P + 2 : Nat) : Rat) - 3 * ((j + 1 : Nat) : Rat) := by
      rw [Rat.add_comm (N2 : Rat), rat_sub_self_cancel]
    rwa [hl, hr] at hsub2
  have hstep1 : (N1 : Rat) * (1 + δ - ε) + ((N2 - N1 : Nat) : Rat) * (1 - δ) =
      (N2 : Rat) + (2 * (N1 : Rat) - (N2 : Rat)) * δ - (N1 : Rat) * ε := by
    have h11 : (N1 : Rat) * δ + (N1 : Rat) * δ = 2 * (N1 : Rat) * δ := by
      have h2eq : (2 : Rat) = 1 + 1 := (rat_nat_add_eq (a := 1) (b := 1) (c := 2) rfl).symm
      rw [h2eq, Rat.add_mul, Rat.one_mul, Rat.add_mul]
    have hl : (N1 : Rat) * (1 + δ - ε) + ((N2 - N1 : Nat) : Rat) * (1 - δ) =
        ((N1 : Rat) + (N1 : Rat) * δ + -((N1 : Rat) * ε)) +
        ((N2 : Rat) + -((N2 : Rat) * δ) + (-(N1 : Rat) + (N1 : Rat) * δ)) := by
      rw [hN2_sub, rat_mul_sub, Rat.mul_add, Rat.mul_one, rat_sub_mul, rat_mul_sub,
          Rat.mul_one, rat_mul_sub, Rat.mul_one,
          Rat.sub_eq_add_neg ((N1 : Rat) + (N1 : Rat) * δ),
          Rat.sub_eq_add_neg ((N2 : Rat) - (N2 : Rat) * δ),
          Rat.sub_eq_add_neg (N2 : Rat), Rat.sub_eq_add_neg (N1 : Rat),
          Rat.neg_add, Rat.neg_neg]
    have hr : (N2 : Rat) + (2 * (N1 : Rat) - (N2 : Rat)) * δ - (N1 : Rat) * ε =
        (N2 : Rat) + ((N1 : Rat) * δ + (N1 : Rat) * δ + -((N2 : Rat) * δ)) + -((N1 : Rat) * ε) := by
      rw [rat_sub_mul, ← h11, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    have hre : ∀ A B C D E : Rat,
        (A + B + C) + (D + E + (-A + B)) = D + (B + B + E) + C := by
      intro A B C D E
      rw [Rat.add_assoc A B C, Rat.add_comm A (B + C),
          Rat.add_assoc (B + C) A (D + E + (-A + B)),
          Rat.add_comm (D + E) (-A + B), ← Rat.add_assoc A (-A + B) (D + E),
          ← Rat.add_assoc A (-A) B, Rat.add_neg_cancel, Rat.zero_add,
          Rat.add_assoc B C (B + (D + E)), Rat.add_comm C (B + (D + E)),
          ← Rat.add_assoc B (B + (D + E)) C, ← Rat.add_assoc B B (D + E),
          Rat.add_comm D E, ← Rat.add_assoc (B + B) E D, Rat.add_comm (B + B + E) D]
    rw [hl, hr]
    exact hre _ _ _ _ _
  rw [hstep1, h2N1, rat_sub_mul]
  have hN2cast : (N2 : Rat) = 2 * (a : Rat) + ((j + 1 : Nat) : Rat) := by
    rw [h2]; simp [Rat.natCast_add, Rat.natCast_mul]
  rw [hN2cast, rat_add_sub_assoc]

/-- Harmonic-mean excess inequality at a positive crossing `j < H` (valid for all `P`). -/
theorem crossing_harmonic_excess (I : ReducedInput) (ha : I.a < 2 * I.t)
    {j : Nat} (hj : j < I.H) (hb : 0 < I.crossB j)
    (hE : I.dAt (I.A + I.g + j) < 2 * I.D + I.crossB j + I.q + I.u + (j + 1)) :
    let E : Rat := (I.dAt (I.A + I.g + j) : Rat)
    let δ : Rat := 1 - (2 * (I.D : Rat)) / E
    let ε : Rat := ((I.q + I.u + (j + 1) : Nat) : Rat) / (2 * (I.D : Rat))
    ((j + 1 : Nat) : Rat) + ((2 * I.P + 2 : Nat) : Rat) * δ -
      3 * ((j + 1 : Nat) : Rat) * δ +
      (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 +
      I.beta * (I.q : Rat) + ((1 : Rat) / 2 - δ) * (I.u : Rat) ≤
      ((I.a + I.P : Nat) : Rat) * ε := by
  intro E δ ε
  rcases I.H_pos_identities ha (by omega) with ⟨_, _, hA_eq, hAg, _, _, hPa, _⟩
  have hAgH := I.A_add_g_add_H_eq ha
  have hAeq := I.A_eq ha
  have huG := I.u_le_G ha
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have hε_nn : (0 : Rat) ≤ ε :=
    rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) hD_rpos)
  let N1 : Nat := I.A - j
  let N2 : Nat := 2 * I.a + (j + 1)
  have hN1_le_N2 : N1 ≤ N2 := by dsimp only [N1, N2]; omega
  have hN2_le : N2 ≤ I.a + I.t := by dsimp only [N2]; omega
  have hu_le_N1 : I.u ≤ N1 := by dsimp only [N1]; omega
  have hsp1 := finSum_split hN2_le I.adjCost
  have hsp2 := finSum_split hN1_le_N2 (fun i : Fin N2 => I.adjCost ⟨i.val, by omega⟩)
  have hsp3 := finSum_split hu_le_N1 (fun i : Fin N1 => I.adjCost ⟨i.val, by omega⟩)
  -- Piece 1: `0 .. u - 1`
  have hp1 : (I.u : Rat) * ((1 + δ - ε) + ((1 : Rat) / 2 - δ)) ≤
      finSum (fun i : Fin I.u => I.adjCost ⟨i.val, by omega⟩) := by
    rw [← finSum_const]
    apply finSum_le; intro i
    have h32 := I.adjCost_ge_three_halves_of_lt_u ⟨i.val, by omega⟩ i.isLt
    have hsimp : (1 + δ - ε) + ((1 : Rat) / 2 - δ) = (3 : Rat) / 2 - ε := by
      have h12 : (1 : Rat) + (1 : Rat) / 2 = (3 : Rat) / 2 :=
        rat_one_add_frac (a := 1) (b := 2) (c := 3) (by omega) rfl
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc (1 + δ) (-ε), Rat.add_comm (-ε),
          ← Rat.add_assoc (1 + δ) ((1 : Rat) / 2 + -δ) (-ε),
          Rat.add_assoc 1 δ ((1 : Rat) / 2 + -δ), Rat.add_comm ((1 : Rat) / 2) (-δ),
          ← Rat.add_assoc δ (-δ) ((1 : Rat) / 2), Rat.add_neg_cancel, Rat.zero_add, h12]
    rw [hsimp]
    have hle : (3 : Rat) / 2 - ε ≤ (3 : Rat) / 2 := rat_sub_le_of_nonneg ((3 : Rat) / 2) hε_nn
    exact Rat.le_trans hle h32
  -- Piece 2: `u .. N1 - 1`
  have hp2 : ((N1 - I.u : Nat) : Rat) * (1 + δ - ε) ≤
      finSum (fun i : Fin (N1 - I.u) => I.adjCost ⟨I.u + i.val, by omega⟩) := by
    rw [← finSum_const]
    apply finSum_le; intro i
    exact I.crossing_harmonic_cost_low ha hj hb hE ⟨I.u + i.val, by omega⟩ (by dsimp only [N1]; omega)
  -- Piece 3: `N1 .. N2 - 1`
  have hp3 : ((N2 - N1 : Nat) : Rat) * (1 - δ) ≤
      finSum (fun i : Fin (N2 - N1) => I.adjCost ⟨N1 + i.val, by omega⟩) := by
    rw [← finSum_const]
    apply finSum_le; intro i
    have h1d : 1 - δ = (2 * (I.D : Rat)) / E := by
      dsimp only [δ]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
          ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [h1d]
    exact I.adjCost_ge_2D_div_E ha hj ⟨N1 + i.val, by omega⟩ (by dsimp only [N1, N2]; omega)
  -- Piece 4: `N2 .. a + t - 1`
  have hp4 : (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 ≤
      finSum (fun i : Fin (I.a + I.t - N2) => I.adjCost ⟨N2 + i.val, by omega⟩) := by
    have hlen : I.a + I.t - N2 = I.H - (j + 1) := by dsimp only [N2]; omega
    have hcongr : finSum (fun i : Fin (I.a + I.t - N2) => I.adjCost ⟨N2 + i.val, by omega⟩) =
        finSum (fun i : Fin (I.H - (j + 1)) => I.adjCost ⟨N2 + i.val, by omega⟩) :=
      finSum_congr_len hlen (fun _ => rfl)
    rw [hcongr]
    have hrew : (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 =
        ((I.H - (j + 1) : Nat) : Rat) * ((2 : Rat) / 3) := by
      rw [Rat.mul_comm 2, ← rat_mul_div_assoc]
    rw [hrew, ← finSum_const]
    apply finSum_le; intro i
    exact I.adjCost_ge_two_thirds _
  -- Combine Pieces 1 + 2
  have hp12 : (N1 : Rat) * (1 + δ - ε) + ((1 : Rat) / 2 - δ) * (I.u : Rat) ≤
      finSum (fun i : Fin N1 => I.adjCost ⟨i.val, by omega⟩) := by
    rw [hsp3]
    have hcomb := rat_add_le_add hp1 hp2
    have hre : (I.u : Rat) * ((1 + δ - ε) + ((1 : Rat) / 2 - δ)) +
        ((N1 - I.u : Nat) : Rat) * (1 + δ - ε) =
        (N1 : Rat) * (1 + δ - ε) + ((1 : Rat) / 2 - δ) * (I.u : Rat) := by
      rw [Rat.mul_add, Rat.add_assoc, Rat.add_comm ((I.u : Rat) * ((1 : Rat) / 2 - δ)),
          ← Rat.add_assoc, ← Rat.add_mul, ← Rat.natCast_add, Nat.add_sub_of_le hu_le_N1,
          Rat.mul_comm (I.u : Rat)]
    rwa [hre] at hcomb
  -- Combine with Pieces 3 + 4 + `β q`
  have htot : ((N1 : Rat) * (1 + δ - ε) + ((N2 - N1 : Nat) : Rat) * (1 - δ)) +
      (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 + I.beta * (I.q : Rat) +
      ((1 : Rat) / 2 - δ) * (I.u : Rat) ≤ 2 * (I.a : Rat) := by
    have h123 : ((N1 : Rat) * (1 + δ - ε) + ((N2 - N1 : Nat) : Rat) * (1 - δ)) +
        ((1 : Rat) / 2 - δ) * (I.u : Rat) ≤
        finSum (fun i : Fin N2 => I.adjCost ⟨i.val, by omega⟩) := by
      rw [hsp2]
      have h := rat_add_le_add hp12 hp3
      have hre : (N1 : Rat) * (1 + δ - ε) + ((1 : Rat) / 2 - δ) * (I.u : Rat) +
          ((N2 - N1 : Nat) : Rat) * (1 - δ) =
          ((N1 : Rat) * (1 + δ - ε) + ((N2 - N1 : Nat) : Rat) * (1 - δ)) +
          ((1 : Rat) / 2 - δ) * (I.u : Rat) := by
        rw [Rat.add_assoc, Rat.add_comm (((1 : Rat) / 2 - δ) * (I.u : Rat)), ← Rat.add_assoc]
      rwa [hre] at h
    have h1234 := rat_add_le_add h123 hp4
    rw [← hsp1] at h1234
    have h5 := Rat.le_trans ((Rat.add_le_add_right (c := I.beta * (I.q : Rat))).mpr h1234) I.hbudget'
    have hre : ∀ A U H Q : Rat, (A + U) + H + Q = A + H + Q + U := by
      intro A U H Q
      rw [Rat.add_assoc A U H, Rat.add_comm U H, ← Rat.add_assoc A H U,
          Rat.add_assoc (A + H) U Q, Rat.add_comm U Q, ← Rat.add_assoc (A + H) Q U]
    rwa [hre] at h5
  have halg := crossing_harmonic_alg I.a I.P j N1 N2 δ ε (by dsimp only [N1]; omega) rfl hN1_le_N2
  rw [halg] at htot
  have hadd := (Rat.add_le_add_right (c := (N1 : Rat) * ε)).mpr htot
  have hre : ∀ A B E H Q U : Rat,
      (A + B - E) + H + Q + U + E = A + (B + H + Q + U) := by
    intro A B E H Q U
    rw [Rat.sub_eq_add_neg, Rat.add_assoc (A + B) (-E) H, Rat.add_comm (-E) H,
        ← Rat.add_assoc (A + B) H (-E), Rat.add_assoc (A + B + H) (-E) Q,
        Rat.add_comm (-E) Q, ← Rat.add_assoc (A + B + H) Q (-E),
        Rat.add_assoc (A + B + H + Q) (-E) U, Rat.add_comm (-E) U,
        ← Rat.add_assoc (A + B + H + Q) U (-E), Rat.add_assoc (A + B + H + Q + U) (-E) E,
        Rat.neg_add_cancel, Rat.add_zero,
        Rat.add_assoc A B H, Rat.add_assoc A (B + H) Q, Rat.add_assoc A (B + H + Q) U]
  have hre2 : 2 * (I.a : Rat) + ((j + 1 : Nat) : Rat) + ((2 * I.P + 2 : Nat) : Rat) * δ -
      3 * ((j + 1 : Nat) : Rat) * δ =
      2 * (I.a : Rat) + (((j + 1 : Nat) : Rat) + ((2 * I.P + 2 : Nat) : Rat) * δ -
        3 * ((j + 1 : Nat) : Rat) * δ) := by
    rw [rat_add_sub_assoc, Rat.add_assoc (2 * (I.a : Rat))]
  rw [hre2, hre] at hadd
  have hcancel := (Rat.add_le_add_left (c := 2 * (I.a : Rat))).mp hadd
  have hN1_le_aP : (N1 : Rat) * ε ≤ ((I.a + I.P : Nat) : Rat) * ε :=
    Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by dsimp only [N1]; omega)) hε_nn
  exact Rat.le_trans hcancel hN1_le_aP

/-! ## 3. `P = 0` crossing bounds -/

private theorem eq10_P0_pos_excess (I : ReducedInput) (hH : 0 < I.H) :
    (4 * ((I.m + 1 : Nat) : Rat) * ((I.q + I.u + I.crossEll : Nat) : Rat)) / (9 * (I.D : Rat)) <
      (2 : Rat) / 3 + ((I.crossEll - 1 : Nat) : Rat) / 3 +
        (I.u : Rat) / 6 + I.beta * (I.q : Rat) := by
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have h18D_pos : (0 : Rat) < 18 * (I.D : Rat) := Rat.mul_pos (by decide) hD_rpos
  have h18D_ne : 18 * (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos h18D_pos
  have h9D_ne : 9 * (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos (by decide) hD_rpos)
  have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
  have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
  have hm1_le_a : I.m + 1 ≤ I.a := by have := I.ha_pos; unfold H m at *; omega
  have hlt : (4 * ((I.m + 1 : Nat) : Rat) * ((I.q + I.u + I.crossEll : Nat) : Rat)) / (9 * (I.D : Rat)) *
      (18 * (I.D : Rat)) <
      ((2 : Rat) / 3 + ((I.crossEll - 1 : Nat) : Rat) / 3 +
        (I.u : Rat) / 6 + I.beta * (I.q : Rat)) * (18 * (I.D : Rat)) := by
    have hl : (4 * ((I.m + 1 : Nat) : Rat) * ((I.q + I.u + I.crossEll : Nat) : Rat)) / (9 * (I.D : Rat)) *
        (18 * (I.D : Rat)) = ((8 * (I.m + 1) * (I.q + I.u + I.crossEll) : Nat) : Rat) := by
      have h18 : (18 : Rat) * (I.D : Rat) = (9 * (I.D : Rat)) * 2 := by
        have h92 : (18 : Rat) = 9 * 2 := (rat_nat_mul_eq (a := 9) (b := 2) (c := 18) rfl).symm
        rw [h92, rat_mul_right_comm]
      have h42 : (4 : Rat) * 2 = 8 := rat_nat_mul_eq (a := 4) (b := 2) (c := 8) rfl
      rw [h18, ← Rat.mul_assoc, rat_div_mul_cancel h9D_ne,
          Rat.mul_comm (4 * ((I.m + 1 : Nat) : Rat) * _) 2,
          ← Rat.mul_assoc 2 (4 * ((I.m + 1 : Nat) : Rat)) _,
          ← Rat.mul_assoc 2 4 _, Rat.mul_comm 2 4, h42]
      simp [Rat.natCast_mul]
    have hβ_ge : ((36 * I.a * I.q : Nat) : Rat) ≤ I.beta * (I.q : Rat) * (18 * (I.D : Rat)) := by
      have h1 := Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right I.beta_ge (Rat.natCast_nonneg (a := I.q)))
        (Rat.le_of_lt h18D_pos)
      have heq : (2 * (I.a : Rat)) / (I.D : Rat) * (I.q : Rat) * (18 * (I.D : Rat)) =
          ((36 * I.a * I.q : Nat) : Rat) := by
        have h218 : (2 : Rat) * 18 = 36 := rat_nat_mul_eq (a := 2) (b := 18) (c := 36) rfl
        calc (2 * (I.a : Rat)) / (I.D : Rat) * (I.q : Rat) * (18 * (I.D : Rat))
            = (2 * (I.a : Rat)) / (I.D : Rat) * (I.D : Rat) * ((I.q : Rat) * 18) := by
              rw [Rat.mul_comm 18 (I.D : Rat), Rat.mul_assoc ((2 * (I.a : Rat)) / (I.D : Rat)),
                  ← Rat.mul_assoc (I.q : Rat) (I.D : Rat) 18, Rat.mul_comm (I.q : Rat) (I.D : Rat),
                  Rat.mul_assoc (I.D : Rat), ← Rat.mul_assoc]
          _ = 2 * (I.a : Rat) * ((I.q : Rat) * 18) := by rw [rat_div_mul_cancel hD_ne]
          _ = 36 * (I.a : Rat) * (I.q : Rat) := by
              rw [Rat.mul_comm (I.q : Rat) 18, ← Rat.mul_assoc (2 * (I.a : Rat)) 18 (I.q : Rat),
                  rat_mul_right_comm 2 (I.a : Rat) 18, h218]
          _ = ((36 * I.a * I.q : Nat) : Rat) := by simp [Rat.natCast_mul]
      rwa [heq] at h1
    have hr_base : ((2 : Rat) / 3 + ((I.crossEll - 1 : Nat) : Rat) / 3 + (I.u : Rat) / 6) *
        (18 * (I.D : Rat)) =
        (((12 + 6 * (I.crossEll - 1) + 3 * I.u) * I.D : Nat) : Rat) := by
      have h23 : (2 : Rat) / 3 * 18 = 12 :=
        rat_nat_div_mul (by omega : 0 < 3) (by omega : 2 * 18 = 12 * 3)
      have h13 : (1 : Rat) / 3 * 18 = 6 :=
        rat_nat_div_mul (by omega : 0 < 3) (by omega : 1 * 18 = 6 * 3)
      have h16 : (1 : Rat) / 6 * 18 = 3 :=
        rat_nat_div_mul (by omega : 0 < 6) (by omega : 1 * 18 = 3 * 6)
      have ht1 : (2 : Rat) / 3 * (18 * (I.D : Rat)) = 12 * (I.D : Rat) := by
        rw [← Rat.mul_assoc, h23]
      have ht2 : ((I.crossEll - 1 : Nat) : Rat) / 3 * (18 * (I.D : Rat)) =
          6 * ((I.crossEll - 1 : Nat) : Rat) * (I.D : Rat) := by
        rw [← Rat.mul_assoc, Rat.div_def, ← Rat.mul_one ((3 : Rat)⁻¹),
            Rat.mul_comm ((3 : Rat)⁻¹) 1, ← Rat.div_def 1 3,
            Rat.mul_assoc ((I.crossEll - 1 : Nat) : Rat) ((1 : Rat) / 3) 18,
            h13, Rat.mul_comm ((I.crossEll - 1 : Nat) : Rat) 6]
      have ht3 : (I.u : Rat) / 6 * (18 * (I.D : Rat)) = 3 * (I.u : Rat) * (I.D : Rat) := by
        rw [← Rat.mul_assoc, Rat.div_def, ← Rat.mul_one ((6 : Rat)⁻¹),
            Rat.mul_comm ((6 : Rat)⁻¹) 1, ← Rat.div_def 1 6,
            Rat.mul_assoc (I.u : Rat) ((1 : Rat) / 6) 18,
            h16, Rat.mul_comm (I.u : Rat) 3]
      rw [Rat.add_mul, Rat.add_mul, ht1, ht2, ht3, ← Rat.add_mul, ← Rat.add_mul]
      simp [Rat.natCast_add, Rat.natCast_mul]
    rw [hl, Rat.add_mul, hr_base]
    have hnat : 8 * (I.m + 1) * (I.q + I.u + I.crossEll) <
        (12 + 6 * (I.crossEll - 1) + 3 * I.u) * I.D + 36 * I.a * I.q := by
      have h1 : 8 * (I.m + 1) * (I.q + I.u + I.crossEll) ≤
          8 * I.a * (I.q + I.u + I.crossEll) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hm1_le_a)
      have h2 : 8 * I.a * (I.q + I.u + I.crossEll) =
          8 * I.a * I.q + 8 * I.a * I.u + 8 * I.a * I.crossEll := by
        rw [Nat.mul_add, Nat.mul_add]
      have h3 : 8 * I.a * I.u ≤ 2 * I.u * I.D := by
        have hm := Nat.mul_le_mul_right I.u (by omega : 8 * I.a ≤ 2 * I.D)
        have hrw : 2 * I.D * I.u = 2 * I.u * I.D := by
          rw [Nat.mul_assoc, Nat.mul_comm I.D I.u, ← Nat.mul_assoc]
        rwa [hrw] at hm
      have h4 : 8 * I.a * I.crossEll ≤ 2 * I.crossEll * I.D := by
        have hm := Nat.mul_le_mul_right I.crossEll (by omega : 8 * I.a ≤ 2 * I.D)
        have hrw : 2 * I.D * I.crossEll = 2 * I.crossEll * I.D := by
          rw [Nat.mul_assoc, Nat.mul_comm I.D I.crossEll, ← Nat.mul_assoc]
        rwa [hrw] at hm
      have h5 : 2 * I.u * I.D + 2 * I.crossEll * I.D <
          (12 + 6 * (I.crossEll - 1) + 3 * I.u) * I.D := by
        rw [← Nat.add_mul]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hD_pos
      have h6 : 8 * I.a * I.q ≤ 36 * I.a * I.q :=
        Nat.mul_le_mul_right I.q (Nat.mul_le_mul_right I.a (by omega))
      omega
    have hcast : ((8 * (I.m + 1) * (I.q + I.u + I.crossEll) : Nat) : Rat) <
        (((12 + 6 * (I.crossEll - 1) + 3 * I.u) * I.D : Nat) : Rat) +
          ((36 * I.a * I.q : Nat) : Rat) := by
      have := rat_natCast_lt hnat
      simpa [Rat.natCast_add] using this
    exact rat_lt_of_lt_of_le hcast ((Rat.add_le_add_left (c := _)).mpr hβ_ge)
  exact rat_lt_of_mul_lt_mul_right h18D_pos hlt

theorem eq10_P0 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : I.P = 0) (hell : 0 < I.crossEll) :
    I.D + I.q + I.u + I.crossEll ≤ 2 * I.sAt I.m := by
  by_cases hok : I.D + I.q + I.u + I.crossEll ≤ 2 * I.sAt I.m
  · exact hok
  · exfalso
    have hlt_s : 2 * I.sAt I.m < I.D + I.q + I.u + I.crossEll := by omega
    have hell_le : I.crossEll ≤ I.H := I.crossEll_le_H
    have hH_pos : 0 < I.H := by omega
    rcases I.H_pos_identities ha hH_pos with ⟨_, _, hA_eq, _, hm_eq, _, _, hH_le_a⟩
    have hu_le_m : I.u ≤ I.m := by have := I.u_le_G ha; unfold G at this; omega
    have hm_ell_le : I.m + I.crossEll ≤ I.a + I.t := by omega
    have hD_pos : 0 < I.D := I.hD_pos
    have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
    let v : Nat := I.q + I.u + I.crossEll
    let c0 : Rat := (4 : Rat) / 3 - (4 * (v : Rat)) / (9 * (I.D : Rat))
    have hpos_j : 0 < I.crossB (I.H - I.crossEll) :=
      (I.crossB_pos_iff ha (by omega)).mpr (Nat.le_refl _)
    have hs_end_lt : I.sAt (I.m + I.crossEll - 1) < I.D := by
      unfold crossB at hpos_j
      have hidx : I.A - 1 - (I.H - I.crossEll) = I.m + I.crossEll - 1 := by omega
      rw [hidx] at hpos_j
      omega
    have hcost_m : ∀ i : Fin (I.a + I.t), i.val < I.m + 1 → c0 ≤ I.adjCost i := by
      intro i hi
      have h4v_nn : (0 : Rat) ≤ (4 * (v : Rat)) / (9 * (I.D : Rat)) :=
        rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
          (Rat.mul_pos (by decide) hD_rpos)
      by_cases hded : i.val < I.dedLen
      · have h32 := I.adjCost_ded_ge_three_halves i hded
        have hc0_le : c0 ≤ (4 : Rat) / 3 := rat_sub_le_of_nonneg ((4 : Rat) / 3) h4v_nn
        have h43_32 : (4 : Rat) / 3 ≤ (3 : Rat) / 2 :=
          rat_frac_le (a := 4) (b := 3) (c := 3) (d := 2) (by omega) (by omega) (by omega)
        exact Rat.le_trans hc0_le (Rat.le_trans h43_32 h32)
      · have hratio := I.adjCost_ge_ratio i (by omega)
        have hs_le_m : I.s i ≤ I.sAt I.m := by
          have hs := I.sAt_sorted (by omega : i.val ≤ I.m)
          unfold sAt at hs; rwa [dite_eq_left i.isLt] at hs
        have hs_lt_D : I.s i < I.D := by
          have hs2 := I.sAt_sorted (by omega : I.m ≤ I.m + I.crossEll - 1)
          omega
        have hd_eq : I.dVal i = I.D + I.s i := I.hs_eq_sub_of_lt i hs_lt_D
        have h2d_le : 2 * I.dVal i ≤ 3 * I.D + v := by dsimp only [v]; omega
        have h4D_nn : (0 : Rat) ≤ 4 * (I.D : Rat) :=
          Rat.mul_nonneg (by decide) Rat.natCast_nonneg
        have h2d_pos : (0 : Rat) < ((2 * I.dVal i : Nat) : Rat) :=
          rat_natCast_pos (by have := I.hd_pos i; omega)
        have hdiv : (4 * (I.D : Rat)) / ((3 * I.D + v : Nat) : Rat) ≤
            (2 * (I.D : Rat)) / (I.dVal i : Rat) := by
          have h1 := rat_div_le_div_of_le_right h4D_nn h2d_pos (rat_natCast_le h2d_le)
          have heq : (4 * (I.D : Rat)) / ((2 * I.dVal i : Nat) : Rat) =
              (2 * (I.D : Rat)) / (I.dVal i : Rat) := by
            have hd_ne : (I.dVal i : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos (I.hd_pos i))
            have h2_ne : (2 : Rat) ≠ 0 := by decide
            have h42 : (4 : Rat) * (I.D : Rat) = 2 * (2 * (I.D : Rat)) := by
              have h22 : (2 : Rat) * 2 = 4 := rat_nat_mul_eq (a := 2) (b := 2) (c := 4) rfl
              rw [← Rat.mul_assoc, h22]
            have h2d_cast : ((2 * I.dVal i : Nat) : Rat) = 2 * (I.dVal i : Rat) := by
              simp [Rat.natCast_mul]
            rw [h42, h2d_cast]
            exact (rat_div_scale hd_ne h2_ne).symm
          rwa [heq] at h1
        have hstep := four_thirds_sub_bound hD_rpos (Rat.natCast_nonneg (a := v))
        have hcast : ((3 * I.D + v : Nat) : Rat) = 3 * (I.D : Rat) + (v : Rat) := by
          simp [Rat.natCast_add, Rat.natCast_mul]
        rw [hcast] at hdiv
        exact Rat.le_trans hstep (Rat.le_trans hdiv hratio)
    have hsp1 := finSum_split hm_ell_le I.adjCost
    have hsp2 := finSum_split (by omega : I.m + 1 ≤ I.m + I.crossEll)
      (fun i : Fin (I.m + I.crossEll) => I.adjCost ⟨i.val, by omega⟩)
    have hsp3 := finSum_split (by omega : I.u ≤ I.m + 1)
      (fun i : Fin (I.m + 1) => I.adjCost ⟨i.val, by omega⟩)
    have hp1 : (I.u : Rat) * (c0 + (1 : Rat) / 6) ≤
        finSum (fun i : Fin I.u => I.adjCost ⟨i.val, by omega⟩) := by
      rw [← finSum_const]
      apply finSum_le; intro i
      have h32 := I.adjCost_ge_three_halves_of_lt_u ⟨i.val, by omega⟩ i.isLt
      have h4v_nn : (0 : Rat) ≤ (4 * (v : Rat)) / (9 * (I.D : Rat)) :=
        rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
          (Rat.mul_pos (by decide) hD_rpos)
      have hle : c0 + (1 : Rat) / 6 ≤ (3 : Rat) / 2 := by
        dsimp only [c0]
        have h4316 : (4 : Rat) / 3 + (1 : Rat) / 6 = (3 : Rat) / 2 :=
          rat_frac_add_eq (a := 4) (b := 3) (c := 1) (d := 6) (e := 3) (f := 2)
            (by omega) (by omega) (by omega) rfl
        have hre : (4 : Rat) / 3 - (4 * (v : Rat)) / (9 * (I.D : Rat)) + (1 : Rat) / 6 =
            (3 : Rat) / 2 - (4 * (v : Rat)) / (9 * (I.D : Rat)) := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
              Rat.add_comm (-((4 * (v : Rat)) / (9 * (I.D : Rat)))) ((1 : Rat) / 6),
              ← Rat.add_assoc, h4316]
        rw [hre]
        exact rat_sub_le_of_nonneg ((3 : Rat) / 2) h4v_nn
      exact Rat.le_trans hle h32
    have hp2 : ((I.m + 1 - I.u : Nat) : Rat) * c0 ≤
        finSum (fun i : Fin (I.m + 1 - I.u) => I.adjCost ⟨I.u + i.val, by omega⟩) := by
      rw [← finSum_const]
      apply finSum_le; intro i
      exact hcost_m ⟨I.u + i.val, by omega⟩ (by dsimp only; omega)
    have hp3 : ((I.crossEll - 1 : Nat) : Rat) * 1 ≤
        finSum (fun i : Fin (I.m + I.crossEll - (I.m + 1)) =>
          I.adjCost ⟨I.m + 1 + i.val, by omega⟩) := by
      have hlen : I.m + I.crossEll - (I.m + 1) = I.crossEll - 1 := by omega
      have hcongr : finSum (fun i : Fin (I.m + I.crossEll - (I.m + 1)) =>
            I.adjCost ⟨I.m + 1 + i.val, by omega⟩) =
          finSum (fun i : Fin (I.crossEll - 1) =>
            I.adjCost ⟨I.m + 1 + i.val, by omega⟩) :=
        finSum_congr_len hlen (fun _ => rfl)
      rw [hcongr, ← finSum_const]
      apply finSum_le; intro i
      have hidx_le : I.m + 1 + i.val ≤ I.m + I.crossEll - 1 := by omega
      have hs := I.sAt_sorted hidx_le
      have hs_lt : I.s ⟨I.m + 1 + i.val, by omega⟩ < I.D := by
        have hsat : I.sAt (I.m + 1 + i.val) = I.s ⟨I.m + 1 + i.val, by omega⟩ := by
          unfold sAt; rw [dite_eq_left (by omega)]
        rw [hsat] at hs; omega
      have hd_eq := I.hs_eq_sub_of_lt ⟨I.m + 1 + i.val, by omega⟩ hs_lt
      exact I.adjCost_ge_one_of_dVal_le_2D ⟨I.m + 1 + i.val, by omega⟩ (by omega)
    have hp4 : ((I.a + I.t - (I.m + I.crossEll) : Nat) : Rat) * ((2 : Rat) / 3) ≤
        finSum (fun i : Fin (I.a + I.t - (I.m + I.crossEll)) =>
          I.adjCost ⟨I.m + I.crossEll + i.val, by omega⟩) := by
      rw [← finSum_const]
      apply finSum_le; intro i
      exact I.adjCost_ge_two_thirds _
    have hp12 : ((I.m + 1 : Nat) : Rat) * c0 + (I.u : Rat) / 6 ≤
        finSum (fun i : Fin (I.m + 1) => I.adjCost ⟨i.val, by omega⟩) := by
      rw [hsp3]
      have hcomb := rat_add_le_add hp1 hp2
      have hre : (I.u : Rat) * (c0 + (1 : Rat) / 6) + ((I.m + 1 - I.u : Nat) : Rat) * c0 =
          ((I.m + 1 : Nat) : Rat) * c0 + (I.u : Rat) / 6 := by
        rw [Rat.mul_add, Rat.add_assoc, Rat.add_comm ((I.u : Rat) * ((1 : Rat) / 6)),
            ← Rat.add_assoc, ← Rat.add_mul, ← Rat.natCast_add,
            Nat.add_sub_of_le (by omega : I.u ≤ I.m + 1), rat_mul_div_assoc, Rat.mul_one]
      rwa [hre] at hcomb
    have hsum := Rat.le_trans ((Rat.add_le_add_right (c := I.beta * (I.q : Rat))).mpr
      (by rw [hsp1, hsp2]; exact rat_add_le_add (rat_add_le_add hp12 hp3) hp4)) I.hbudget'
    have hbase_id : ((I.m + 1 : Nat) : Rat) * ((4 : Rat) / 3) +
        ((I.crossEll - 1 : Nat) : Rat) * 1 +
        ((I.a + I.t - (I.m + I.crossEll) : Nat) : Rat) * ((2 : Rat) / 3) =
        2 * (I.a : Rat) + (2 : Rat) / 3 + ((I.crossEll - 1 : Nat) : Rat) / 3 := by
      have hnat : 4 * (I.m + 1) + 3 * (I.crossEll - 1) + 2 * (I.a + I.t - (I.m + I.crossEll)) =
          6 * I.a + 2 + (I.crossEll - 1) := by
        have ht := I.ht_le; unfold m at *; omega
      have h3ne : (3 : Rat) ≠ 0 := by decide
      have hcast := congrArg (fun n : Nat => (n : Rat) / 3) hnat
      rw [Rat.natCast_add, Rat.natCast_add, Rat.natCast_add, Rat.natCast_add,
          Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul,
          rat_add_div, rat_add_div, rat_add_div, rat_add_div] at hcast
      have h1 : ((4 : Nat) : Rat) * ((I.m + 1 : Nat) : Rat) / 3 =
          ((I.m + 1 : Nat) : Rat) * ((4 : Rat) / 3) := by
        change (4 : Rat) * ((I.m + 1 : Nat) : Rat) / 3 = _
        rw [Rat.mul_comm 4, ← rat_mul_div_assoc]
      have h2 : ((3 : Nat) : Rat) * ((I.crossEll - 1 : Nat) : Rat) / 3 =
          ((I.crossEll - 1 : Nat) : Rat) * 1 := by
        change (3 : Rat) * ((I.crossEll - 1 : Nat) : Rat) / 3 = _
        rw [Rat.mul_comm 3, rat_mul_div_cancel_right h3ne, Rat.mul_one]
      have h3 : ((2 : Nat) : Rat) * ((I.a + I.t - (I.m + I.crossEll) : Nat) : Rat) / 3 =
          ((I.a + I.t - (I.m + I.crossEll) : Nat) : Rat) * ((2 : Rat) / 3) := by
        change (2 : Rat) * ((I.a + I.t - (I.m + I.crossEll) : Nat) : Rat) / 3 = _
        rw [Rat.mul_comm 2, ← rat_mul_div_assoc]
      have h4 : ((6 : Nat) : Rat) * (I.a : Rat) / 3 = 2 * (I.a : Rat) := by
        change (6 : Rat) * (I.a : Rat) / 3 = 2 * (I.a : Rat)
        have h6 : (6 : Rat) = 2 * 3 := (rat_nat_mul_eq (a := 2) (b := 3) (c := 6) rfl).symm
        rw [h6, rat_mul_right_comm, rat_mul_div_cancel_right h3ne]
      rwa [h1, h2, h3, h4] at hcast
    have hc0_exp : ((I.m + 1 : Nat) : Rat) * c0 =
        ((I.m + 1 : Nat) : Rat) * ((4 : Rat) / 3) -
          (4 * ((I.m + 1 : Nat) : Rat) * (v : Rat)) / (9 * (I.D : Rat)) := by
      dsimp only [c0]
      rw [rat_mul_sub, rat_mul_div_assoc ((I.m + 1 : Nat) : Rat) (4 * (v : Rat)),
          ← Rat.mul_assoc, Rat.mul_comm ((I.m + 1 : Nat) : Rat) 4]
    rw [hc0_exp] at hsum
    let Eterm : Rat := (4 * ((I.m + 1 : Nat) : Rat) * (v : Rat)) / (9 * (I.D : Rat))
    have hadd := (Rat.add_le_add_right (c := Eterm)).mpr hsum
    have hre : ∀ A E U B C Q : Rat,
        (A - E + U + B) + C + Q + E = (A + B + C) + U + Q := by
      intro A E U B C Q
      rw [Rat.sub_eq_add_neg, Rat.add_assoc A (-E) U, Rat.add_comm (-E) U,
          ← Rat.add_assoc A U (-E), Rat.add_assoc (A + U) (-E) B, Rat.add_comm (-E) B,
          ← Rat.add_assoc (A + U) B (-E), Rat.add_assoc (A + U + B) (-E) C,
          Rat.add_comm (-E) C, ← Rat.add_assoc (A + U + B) C (-E),
          Rat.add_assoc (A + U + B + C) (-E) Q, Rat.add_comm (-E) Q,
          ← Rat.add_assoc (A + U + B + C) Q (-E), Rat.add_assoc (A + U + B + C + Q) (-E) E,
          Rat.neg_add_cancel, Rat.add_zero]
      rw [Rat.add_assoc A U B, Rat.add_comm U B, ← Rat.add_assoc A B U,
          Rat.add_assoc (A + B) U C, Rat.add_comm U C, ← Rat.add_assoc (A + B) C U]
    change (((((I.m + 1 : Nat) : Rat) * ((4 : Rat) / 3) - Eterm + (I.u : Rat) / 6 +
        ((I.crossEll - 1 : Nat) : Rat) * 1) +
        ((I.a + I.t - (I.m + I.crossEll) : Nat) : Rat) * ((2 : Rat) / 3)) +
        I.beta * (I.q : Rat)) + Eterm ≤ 2 * (I.a : Rat) + Eterm at hadd
    rw [hre, hbase_id,
        Rat.add_assoc (2 * (I.a : Rat)) ((2 : Rat) / 3) (((I.crossEll - 1 : Nat) : Rat) / 3),
        Rat.add_assoc (2 * (I.a : Rat)) _ ((I.u : Rat) / 6),
        Rat.add_assoc (2 * (I.a : Rat)) _ (I.beta * (I.q : Rat))] at hadd
    have hcancel := (Rat.add_le_add_left (c := 2 * (I.a : Rat))).mp hadd
    exact rat_not_le_of_lt (I.eq10_P0_pos_excess hH_pos) hcancel

theorem q_u_ell_2H_le_D_P0 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : I.P = 0)
    (hH : 0 < I.H) : I.q + I.u + I.crossEll + 2 * I.H ≤ I.D := by
  rcases I.H_pos_identities ha hH with ⟨_, _, _, _, hm_eq, _, _, hH_le_a⟩
  have h4a := I.h4a_le_D
  have h3q := I.three_a_q_le_m_D
  have huG := I.u_le_G ha
  have hell := I.crossEll_le_H
  have hu_ell : I.u + I.crossEll ≤ I.a := by unfold G at huG; omega
  have h3a_pos : 0 < 3 * I.a := by have := I.ha_pos; omega
  apply Nat.le_of_mul_le_mul_left _ h3a_pos
  have h1 : 3 * I.a * (I.q + I.u + I.crossEll + 2 * I.H) =
      3 * I.a * I.q + 3 * I.a * (I.u + I.crossEll) + 6 * I.a * I.H := by
    have hgrp : I.q + I.u + I.crossEll + 2 * I.H = I.q + (I.u + I.crossEll) + 2 * I.H := by omega
    rw [hgrp, Nat.mul_add, Nat.mul_add]
    have h6 : 3 * I.a * (2 * I.H) = 6 * I.a * I.H := by
      calc 3 * I.a * (2 * I.H) = (3 * I.a * 2) * I.H := (Nat.mul_assoc _ _ _).symm
        _ = (3 * 2 * I.a) * I.H := by rw [Nat.mul_assoc 3 I.a 2, Nat.mul_comm I.a 2, ← Nat.mul_assoc 3 2 I.a]
        _ = 6 * I.a * I.H := rfl
    rw [h6]
  have h2 : 3 * I.a * (I.u + I.crossEll) ≤ 3 * I.a * I.a :=
    Nat.mul_le_mul_left (3 * I.a) hu_ell
  have h3 : 2 * I.a * I.H ≤ 2 * I.a * I.a :=
    Nat.mul_le_mul_left (2 * I.a) hH_le_a
  have h4 : (2 * I.a + I.H) * (4 * I.a) ≤ (2 * I.a + I.H) * I.D :=
    Nat.mul_le_mul_left (2 * I.a + I.H) h4a
  have h5 : (2 * I.a + I.H) * (4 * I.a) = 8 * (I.a * I.a) + 4 * (I.a * I.H) := by
    calc (2 * I.a + I.H) * (4 * I.a)
        = 2 * I.a * (4 * I.a) + I.H * (4 * I.a) := Nat.add_mul _ _ _
      _ = 8 * (I.a * I.a) + 4 * (I.a * I.H) := by
        have ha1 : 2 * I.a * (4 * I.a) = 8 * (I.a * I.a) := by
          calc 2 * I.a * (4 * I.a) = 2 * (I.a * (4 * I.a)) := Nat.mul_assoc _ _ _
            _ = 2 * (4 * (I.a * I.a)) := by rw [← Nat.mul_assoc I.a 4 I.a, Nat.mul_comm I.a 4, Nat.mul_assoc]
            _ = 8 * (I.a * I.a) := by rw [← Nat.mul_assoc]
        have ha2 : I.H * (4 * I.a) = 4 * (I.a * I.H) := by
          rw [Nat.mul_comm I.H (4 * I.a), Nat.mul_assoc]
        rw [ha1, ha2]
  have h6 : I.m * I.D + (2 * I.a + I.H) * I.D = 3 * I.a * I.D := by
    rw [← Nat.add_mul]
    have hsum : I.m + (2 * I.a + I.H) = 3 * I.a := by omega
    rw [hsum]
  have h7 : 3 * I.a * I.a = 3 * (I.a * I.a) := Nat.mul_assoc 3 I.a I.a
  have h8 : 2 * I.a * I.a = 2 * (I.a * I.a) := Nat.mul_assoc 2 I.a I.a
  have h9 : 2 * I.a * I.H = 2 * (I.a * I.H) := Nat.mul_assoc 2 I.a I.H
  have h10 : 6 * I.a * I.H = 6 * (I.a * I.H) := Nat.mul_assoc 6 I.a I.H
  omega

private theorem crossX_le_sharp_P0 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : I.P = 0)
    {j : Nat} (hj : j < I.H) :
    if j < I.H - I.crossEll then
      I.crossX (j + 1) ≤ max (I.a + I.u + (j + 1)) (I.q + I.u + I.crossEll + (j + 1))
    else
      I.crossX (j + 1) ≤ max (max (I.a + I.u + (j + 1)) (I.q + I.u + I.crossEll + (j + 1)))
        (I.crossB j + I.q + I.u + (j + 1) - (I.H - I.crossEll)) := by
  rcases I.H_pos_identities ha (by omega) with ⟨_, _, _, _, _, hg_eq', _, _⟩
  have hg_eq : I.g = I.a := by omega
  have hell := I.crossEll_le_H
  induction j with
  | zero =>
    have hbase : I.crossX 1 = max (I.a + I.u + 1) (I.crossB 0 + I.crossTau 0) := by
      simp only [crossX, hg_eq]
    by_cases hlt : 0 < I.H - I.crossEll
    · rw [ite_eq_left hlt, hbase]
      have hb0 : I.crossB 0 = 0 := by
        have hiff := I.crossB_pos_iff ha hj; omega
      have htau : I.crossTau 0 = I.q + I.u + 1 + I.crossEll := by
        unfold crossTau; rw [ite_eq_right (by omega), ite_eq_left hlt]
      rw [hb0, htau]; omega
    · rw [ite_eq_right hlt, hbase]
      have htau : I.crossTau 0 = I.q + I.u + 1 - (I.H - I.crossEll) := by
        unfold crossTau; rw [ite_eq_right (by omega), ite_eq_right hlt]
      rw [htau]; omega
  | succ k ih =>
    have ih' := ih (by omega)
    have hstep : I.crossX (k + 2) = max (I.crossX (k + 1) + 1) (I.crossB (k + 1) + I.crossTau (k + 1)) := rfl
    by_cases hlt : k + 1 < I.H - I.crossEll
    · rw [ite_eq_left hlt, hstep]
      have hk_lt : k < I.H - I.crossEll := by omega
      rw [ite_eq_left hk_lt] at ih'
      have hb : I.crossB (k + 1) = 0 := by
        have hiff := I.crossB_pos_iff ha hj; omega
      have htau : I.crossTau (k + 1) = I.q + I.u + (k + 2) + I.crossEll := by
        unfold crossTau; rw [ite_eq_right (by omega), ite_eq_left hlt]
      rw [hb, htau]; omega
    · rw [ite_eq_right hlt, hstep]
      have htau : I.crossTau (k + 1) = I.q + I.u + (k + 2) - (I.H - I.crossEll) := by
        unfold crossTau; rw [ite_eq_right (by omega), ite_eq_right hlt]
      rw [htau]
      by_cases hk_lt : k < I.H - I.crossEll
      · rw [ite_eq_left hk_lt] at ih'
        omega
      · rw [ite_eq_right hk_lt] at ih'
        have hbm := I.crossB_mono ha (by omega : k ≤ k + 1) hj
        omega

theorem crossX_le_max_P0 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : I.P = 0)
    {j : Nat} (hj : j < I.H) :
    I.crossX (j + 1) ≤ max (max (I.a + I.u + (j + 1)) (I.q + I.u + I.crossEll + (j + 1)))
      (I.crossB j + I.q + I.u + I.crossEll) := by
  have hsh := I.crossX_le_sharp_P0 ha hP hj
  have hell := I.crossEll_le_H
  by_cases hlt : j < I.H - I.crossEll
  · rw [ite_eq_left hlt] at hsh; omega
  · rw [ite_eq_right hlt] at hsh; omega

theorem crossX_le_sub_P0 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : I.P = 0)
    {j : Nat} (hj : j < I.H) : I.crossX (j + 1) ≤ I.D - I.crossB j := by
  have hmax := I.crossX_le_max_P0 ha hP hj
  have hqu := I.q_u_ell_2H_le_D_P0 ha hP (by omega)
  rcases I.H_pos_identities ha (by omega) with ⟨_, _, hA_eq, _, hm_eq, _, _, hH_le_a⟩
  have huG := I.u_le_G ha
  have h4a := I.h4a_le_D
  have hau : I.a + I.u + (j + 1) ≤ 2 * I.a := by unfold G at huG; omega
  by_cases hb0 : I.crossB j = 0
  · rw [hb0]; omega
  · have hb_pos : 0 < I.crossB j := by omega
    have hj_ge : I.H - I.crossEll ≤ j := (I.crossB_pos_iff ha hj).mp hb_pos
    have hell : 0 < I.crossEll := by omega
    have heq10 := I.eq10_P0 ha hP hell
    have hs_ge : I.sAt I.m ≤ I.sAt (I.A - 1 - j) := I.sAt_sorted (by omega)
    have h2b : 2 * I.crossB j + I.q + I.u + I.crossEll ≤ I.D := by
      unfold crossB; omega
    omega

private theorem crossX_bound_19_24_P0 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : I.P = 0)
    {j : Nat} (hj : j < I.H) (hb : 0 < I.crossB j) :
    5 * I.crossX (j + 1) < 4 * I.D := by
  have hmax := I.crossX_le_max_P0 ha hP hj
  have hqu := I.q_u_ell_2H_le_D_P0 ha hP (by omega)
  rcases I.H_pos_identities ha (by omega) with ⟨_, _, hA_eq, _, hm_eq, _, _, hH_le_a⟩
  have huG := I.u_le_G ha
  have hell_le := I.crossEll_le_H
  have h4a := I.h4a_le_D
  have hD_pos := I.hD_pos
  have ha_pos := I.ha_pos
  have hj_ge : I.H - I.crossEll ≤ j := (I.crossB_pos_iff ha hj).mp hb
  have hell : 0 < I.crossEll := by omega
  have heq10 := I.eq10_P0 ha hP hell
  have hs_ge : I.sAt I.m ≤ I.sAt (I.A - 1 - j) := I.sAt_sorted (by omega)
  have h2b : 2 * I.crossB j + I.q + I.u + I.crossEll ≤ I.D := by
    unfold crossB; omega
  have h2x : 2 * I.crossX (j + 1) ≤ max (4 * I.a) (I.D + I.q + I.u + I.crossEll) := by
    have hau : I.a + I.u + (j + 1) ≤ 2 * I.a := by unfold G at huG; omega
    omega
  have h3q : 3 * I.q ≤ I.D := by
    have h1 := I.three_a_q_le_m_D
    have h2 : I.a * (3 * I.q) ≤ I.a * I.D := by
      have hrew : 3 * I.a * I.q = I.a * (3 * I.q) := by rw [Nat.mul_comm 3 I.a, Nat.mul_assoc]
      rw [← hrew]; exact Nat.le_trans h1 (Nat.mul_le_mul_right I.D (by omega))
    exact Nat.le_of_mul_le_mul_left h2 ha_pos
  have hu_ell : I.u + I.crossEll ≤ I.a := by unfold G at huG; omega
  omega

theorem cross_long_wait_P0 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : I.P = 0)
    {j : Nat} (hj : j < I.H) : 2 * I.D + I.crossX (j + 1) ≤ I.dAt (I.A + I.g + j) := by
  by_cases hok : 2 * I.D + I.crossX (j + 1) ≤ I.dAt (I.A + I.g + j)
  · exact hok
  · exfalso
    have hlt_x : I.dAt (I.A + I.g + j) < 2 * I.D + I.crossX (j + 1) := by omega
    rcases I.H_pos_identities ha (by omega) with ⟨_, _, _, _, _, hg_eq', _, _⟩
    have hE_base := I.long_ge_2D ha hj
    have hE_2H := I.long_ge_q_u_2H ha hj
    have hsh := I.crossX_le_sharp_P0 ha hP hj
    have hell_le := I.crossEll_le_H
    have hj_ge : I.H - I.crossEll ≤ j := by
      by_cases hlt : j < I.H - I.crossEll
      · rw [ite_eq_left hlt] at hsh; omega
      · omega
    have hb : 0 < I.crossB j := (I.crossB_pos_iff ha hj).mpr hj_ge
    rw [ite_eq_right (by omega : ¬ j < I.H - I.crossEll)] at hsh
    have hE : I.dAt (I.A + I.g + j) < 2 * I.D + I.crossB j + I.q + I.u + (j + 1) := by omega
    have hex := I.crossing_harmonic_excess ha hj hb hE
    dsimp only at hex
    let E : Nat := I.dAt (I.A + I.g + j)
    let δ : Rat := 1 - (2 * (I.D : Rat)) / (E : Rat)
    let ε : Rat := ((I.q + I.u + (j + 1) : Nat) : Rat) / (2 * (I.D : Rat))
    have hD_pos : 0 < I.D := I.hD_pos
    have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
    have h2D_rpos : (0 : Rat) < 2 * (I.D : Rat) := Rat.mul_pos (by decide) hD_rpos
    have hE_rpos : (0 : Rat) < (E : Rat) := rat_natCast_pos (by omega)
    have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
    have hδ_nn : (0 : Rat) ≤ δ := by
      have hle1 : (2 * (I.D : Rat)) / (E : Rat) ≤ 1 := by
        rw [rat_div_le_iff hE_rpos, Rat.one_mul]
        have hcast : ((2 * I.D : Nat) : Rat) ≤ (E : Rat) := rat_natCast_le (by omega)
        simpa [Rat.natCast_mul] using hcast
      have hsub := rat_sub_le_sub_left hle1 1
      rwa [rat_sub_self_zero] at hsub
    have h5E : 5 * E < 14 * I.D := by
      have h5x := I.crossX_bound_19_24_P0 ha hP hj hb
      dsimp only [E]; omega
    have hδ_lt : δ < (2 : Rat) / 7 := by
      have h57 : (5 : Rat) / 7 < (2 * (I.D : Rat)) / (E : Rat) := by
        rw [rat_lt_div_iff hE_rpos, Rat.mul_comm ((5 : Rat) / 7), rat_mul_div_assoc,
            rat_div_lt_iff (by decide : (0 : Rat) < 7)]
        have hcast : ((5 * E : Nat) : Rat) < ((14 * I.D : Nat) : Rat) := rat_natCast_lt h5E
        have hl : (E : Rat) * 5 = ((5 * E : Nat) : Rat) := by
          rw [Rat.mul_comm, Rat.natCast_mul]; rfl
        have hr : 2 * (I.D : Rat) * 7 = ((14 * I.D : Nat) : Rat) := by
          have h27 : (2 : Rat) * 7 = 14 := rat_nat_mul_eq (a := 2) (b := 7) (c := 14) rfl
          rw [rat_mul_right_comm, h27, Rat.natCast_mul]; rfl
        rwa [hl, hr]
      have hsub : 1 - (2 * (I.D : Rat)) / (E : Rat) < 1 - (5 : Rat) / 7 := by
        have h := (Rat.add_lt_add_right (c := (1 : Rat) - (2 * (I.D : Rat)) / (E : Rat) - (5 : Rat) / 7)).mpr h57
        have h1 : (5 : Rat) / 7 + (1 - (2 * (I.D : Rat)) / (E : Rat) - (5 : Rat) / 7) =
            1 - (2 * (I.D : Rat)) / (E : Rat) := by
          rw [Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        have h2 : (2 * (I.D : Rat)) / (E : Rat) + (1 - (2 * (I.D : Rat)) / (E : Rat) - (5 : Rat) / 7) =
            1 - (5 : Rat) / 7 := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              ← Rat.add_assoc ((2 * (I.D : Rat)) / (E : Rat)) (1 + -((2 * (I.D : Rat)) / (E : Rat))),
              Rat.add_comm 1 (-((2 * (I.D : Rat)) / (E : Rat))),
              ← Rat.add_assoc ((2 * (I.D : Rat)) / (E : Rat)),
              Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
        rwa [h1, h2] at h
      have h27 : (1 : Rat) - (5 : Rat) / 7 = (2 : Rat) / 7 :=
        rat_one_sub_frac (a := 5) (b := 7) (c := 2) (by omega) rfl
      rwa [h27] at hsub
    have ha2D : (I.a : Rat) / (2 * (I.D : Rat)) ≤ (1 : Rat) / 8 := by
      rw [rat_div_le_iff h2D_rpos, Rat.mul_comm ((1 : Rat) / 8), rat_mul_div_assoc,
          Rat.mul_one, rat_le_div_iff (by decide : (0 : Rat) < 8)]
      have hcast : ((8 * I.a : Nat) : Rat) ≤ ((2 * I.D : Nat) : Rat) := rat_natCast_le (by omega)
      have hl : (I.a : Rat) * 8 = ((8 * I.a : Nat) : Rat) := by
        rw [Rat.mul_comm, Rat.natCast_mul]; rfl
      have hr : 2 * (I.D : Rat) = ((2 * I.D : Nat) : Rat) := by simp [Rat.natCast_mul]
      rwa [hl, hr]
    have hc_k : (I.a : Rat) / (2 * (I.D : Rat)) < 1 - 3 * δ := by
      have h3δ : 3 * δ < (6 : Rat) / 7 := by
        have h := Rat.mul_lt_mul_of_pos_left hδ_lt (by decide : (0 : Rat) < 3)
        have h32 : (3 : Rat) * ((2 : Rat) / 7) = (6 : Rat) / 7 := by
          have h32' : (3 : Rat) * 2 = 6 := rat_nat_mul_eq (a := 3) (b := 2) (c := 6) rfl
          rw [rat_mul_div_assoc, h32']
        rwa [h32] at h
      have h17 : (1 : Rat) / 7 < 1 - 3 * δ := by
        have h := (Rat.add_lt_add_right (c := 1 - 3 * δ - (6 : Rat) / 7)).mpr h3δ
        have h1 : 3 * δ + (1 - 3 * δ - (6 : Rat) / 7) = (1 : Rat) / 7 := by
          have h16 : (1 : Rat) - (6 : Rat) / 7 = (1 : Rat) / 7 :=
            rat_one_sub_frac (a := 6) (b := 7) (c := 1) (by omega) rfl
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc (3 * δ),
              Rat.add_comm 1 (-(3 * δ)), ← Rat.add_assoc (3 * δ),
              Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg, h16]
        have h2 : (6 : Rat) / 7 + (1 - 3 * δ - (6 : Rat) / 7) = 1 - 3 * δ := by
          rw [Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rwa [h1, h2] at h
      have h87 : (1 : Rat) / 8 < (1 : Rat) / 7 :=
        rat_frac_lt (a := 1) (b := 8) (c := 1) (d := 7) (by omega) (by omega) (by omega)
      exact rat_lt_trans (rat_lt_of_le_of_lt ha2D h87) h17
    have hc_u : (I.a : Rat) / (2 * (I.D : Rat)) ≤ (1 : Rat) / 2 - δ := by
      have h314 : (3 : Rat) / 14 ≤ (1 : Rat) / 2 - δ := by
        have h := rat_sub_le_sub_left (Rat.le_of_lt hδ_lt) ((1 : Rat) / 2)
        have heq : (1 : Rat) / 2 - (2 : Rat) / 7 = (3 : Rat) / 14 :=
          rat_frac_sub_eq (a := 1) (b := 2) (c := 2) (d := 7) (e := 3) (f := 14)
            (by omega) (by omega) (by omega) rfl
        rwa [heq] at h
      have h814 : (1 : Rat) / 8 ≤ (3 : Rat) / 14 :=
        rat_frac_le (a := 1) (b := 8) (c := 3) (d := 14) (by omega) (by omega) (by omega)
      exact Rat.le_trans ha2D (Rat.le_trans h814 h314)
    have hc_q : (I.a : Rat) / (2 * (I.D : Rat)) ≤ I.beta := by
      have hle : (I.a : Rat) / (2 * (I.D : Rat)) ≤ (2 * (I.a : Rat)) / (I.D : Rat) := by
        rw [rat_div_le_iff h2D_rpos, Rat.mul_comm ((2 * (I.a : Rat)) / (I.D : Rat)),
            rat_mul_div_assoc, Rat.mul_comm (2 * (I.D : Rat)),
            rat_le_div_iff hD_rpos]
        have hcast : ((I.a * I.D : Nat) : Rat) ≤ ((4 * I.a * I.D : Nat) : Rat) :=
          rat_natCast_le (Nat.mul_le_mul_right I.D (by omega : I.a ≤ 4 * I.a))
        have hr : 2 * (I.a : Rat) * (2 * (I.D : Rat)) = ((4 * I.a * I.D : Nat) : Rat) := by
          have h22 : (2 : Rat) * 2 = 4 := rat_nat_mul_eq (a := 2) (b := 2) (c := 4) rfl
          calc 2 * (I.a : Rat) * (2 * (I.D : Rat))
              = 2 * (I.a : Rat) * 2 * (I.D : Rat) := (Rat.mul_assoc _ _ _).symm
            _ = 4 * (I.a : Rat) * (I.D : Rat) := by rw [rat_mul_right_comm 2 (I.a : Rat) 2, h22]
            _ = ((4 * I.a * I.D : Nat) : Rat) := by simp [Rat.natCast_mul]
        rw [hr]; simpa [Rat.natCast_mul] using hcast
      exact Rat.le_trans hle I.beta_ge
    have ht_k : ((I.a : Rat) / (2 * (I.D : Rat))) * ((j + 1 : Nat) : Rat) <
        (1 - 3 * δ) * ((j + 1 : Nat) : Rat) :=
      Rat.mul_lt_mul_of_pos_right hc_k (rat_natCast_pos (by omega : 0 < j + 1))
    have ht_q : ((I.a : Rat) / (2 * (I.D : Rat))) * (I.q : Rat) ≤ I.beta * (I.q : Rat) :=
      Rat.mul_le_mul_of_nonneg_right hc_q Rat.natCast_nonneg
    have ht_u : ((I.a : Rat) / (2 * (I.D : Rat))) * (I.u : Rat) ≤ ((1 : Rat) / 2 - δ) * (I.u : Rat) :=
      Rat.mul_le_mul_of_nonneg_right hc_u Rat.natCast_nonneg
    have hnn_2δ : (0 : Rat) ≤ ((2 * I.P + 2 : Nat) : Rat) * δ :=
      Rat.mul_nonneg Rat.natCast_nonneg hδ_nn
    have hnn_H : (0 : Rat) ≤ (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 :=
      rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by decide)
    have hrhs_eq : ((I.a + I.P : Nat) : Rat) * ε =
        ((I.a : Rat) / (2 * (I.D : Rat))) * ((j + 1 : Nat) : Rat) +
        ((I.a : Rat) / (2 * (I.D : Rat))) * (I.q : Rat) +
        ((I.a : Rat) / (2 * (I.D : Rat))) * (I.u : Rat) := by
      rw [hP, Nat.add_zero]
      dsimp only [ε]
      calc (I.a : Rat) * (((I.q + I.u + (j + 1) : Nat) : Rat) / (2 * (I.D : Rat)))
          = ((I.a : Rat) * ((I.q + I.u + (j + 1) : Nat) : Rat)) / (2 * (I.D : Rat)) :=
            rat_mul_div_assoc _ _ _
        _ = ((I.a : Rat) / (2 * (I.D : Rat))) * ((I.q + I.u + (j + 1) : Nat) : Rat) := by
            rw [Rat.mul_comm (I.a : Rat), ← rat_mul_div_assoc, Rat.mul_comm]
        _ = ((I.a : Rat) / (2 * (I.D : Rat))) * ((j + 1 : Nat) : Rat) +
            ((I.a : Rat) / (2 * (I.D : Rat))) * (I.q : Rat) +
            ((I.a : Rat) / (2 * (I.D : Rat))) * (I.u : Rat) := by
            rw [Rat.natCast_add (I.q + I.u) (j + 1), Rat.natCast_add I.q I.u,
                Rat.mul_add, Rat.mul_add,
                Rat.add_comm _ (((I.a : Rat) / (2 * (I.D : Rat))) * ((j + 1 : Nat) : Rat)),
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
    have hlt_core : ((I.a : Rat) / (2 * (I.D : Rat))) * ((j + 1 : Nat) : Rat) +
        ((I.a : Rat) / (2 * (I.D : Rat))) * (I.q : Rat) +
        ((I.a : Rat) / (2 * (I.D : Rat))) * (I.u : Rat) <
        (1 - 3 * δ) * ((j + 1 : Nat) : Rat) + I.beta * (I.q : Rat) +
        ((1 : Rat) / 2 - δ) * (I.u : Rat) :=
      rat_add_lt_add_of_lt_of_le (rat_add_lt_add_of_lt_of_le ht_k ht_q) ht_u
    have hnn_extra : (0 : Rat) ≤
        ((2 * I.P + 2 : Nat) : Rat) * δ + (2 * ((I.H - (j + 1) : Nat) : Rat)) / 3 := by
      have h := rat_add_le_add hnn_2δ hnn_H
      rwa [Rat.zero_add] at h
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

end ReducedInput

end Pinwheel.ThreeVisits.ShiftedGuards
