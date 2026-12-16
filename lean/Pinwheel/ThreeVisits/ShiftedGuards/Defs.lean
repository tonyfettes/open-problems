import Pinwheel.ThreeVisits.MixedHorizon
import Pinwheel.ThreeVisits.OuterPressure.Calendar
import Pinwheel.ThreeVisits.MixedPaths.Defs

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Shared definitions and calendar interface for `D ≥ 4r` (`shifted_guards.md`)

Defines:
- `ReducedInput`: the early-task instance after the two cuts and prefix cut (eq. (2)),
  with adjusted costs `adjCost`, late-single weight `beta`, and role parameters for `a < 2t`.
- `ReducedTask` & `ReducedCalendar`: day-owner calendar for `D - a` common-style tasks,
  `a + t` early tasks (3 visits when `d ≤ 2D`, at least 2 otherwise), and `q` late singles,
  which converts directly to `MixedSchedule` and composes with `restore_from_strict_threshold`.
-/

/-- The reduced early-task instance produced by the two cuts and prefix cut
(`shifted_guards.md`, Sections 1–2).

There are `D - a` common-style tasks (deadline `D`), `a + t` remaining early tasks
with sorted deadlines `dVal i > D`, and `q` late singles (deadlines `≥ 3D + j`).
If `dedLen > 0`, the first `dedLen` early tasks had `2b / (D + dedLen)` deducted from
their costs and satisfy `dVal i ≤ D + dedLen` and `3 * dedLen ≤ 4 * a`. -/
structure ReducedInput where
  D : Nat
  r : Nat
  b : Nat
  a : Nat
  t : Nat
  q : Nat
  dedLen : Nat
  hr : 0 < r
  hDr : 4 * r ≤ D
  ha_pos : 0 < a
  hab : a + b = r
  ht_pos : 0 < t
  dVal : Fin (a + t) → Nat
  hd_sorted : ∀ i j : Fin (a + t), i.val ≤ j.val → dVal i ≤ dVal j
  hd_gt_D : ∀ i : Fin (a + t), D < dVal i
  hs_suffix : ∀ i : Fin (a + t), max (i.val + 1) q ≤ min D (dVal i - D)
  hded_le : dedLen ≤ a + t
  hded_bound : 3 * dedLen ≤ 4 * a
  hded_d : ∀ i : Fin (a + t), i.val < dedLen → dVal i ≤ D + dedLen
  hbudget :
    finSum (fun i : Fin (a + t) =>
      let base := max ((2 * (D : Rat)) / (dVal i : Rat)) ((2 : Rat) / 3)
      if i.val < dedLen then base - (2 * (b : Rat)) / ((D + dedLen : Nat) : Rat) else base)
    + ((1 : Rat) / 2 - (2 * (b : Rat)) / (D : Rat)) * (q : Rat) ≤ 2 * (a : Rat)

namespace ReducedInput

/-- Slack `s_i = min(D, d_i - D)` of the `i`-th early task. -/
def s (I : ReducedInput) (i : Fin (I.a + I.t)) : Nat :=
  min I.D (I.dVal i - I.D)

/-- Safe total lookup of `dVal` (defaults to `2 * D` out of bounds). -/
def dAt (I : ReducedInput) (k : Nat) : Nat :=
  if h : k < I.a + I.t then I.dVal ⟨k, h⟩ else 2 * I.D

/-- Safe total lookup of `s` (defaults to `D` out of bounds). -/
def sAt (I : ReducedInput) (k : Nat) : Nat :=
  if h : k < I.a + I.t then I.s ⟨k, h⟩ else I.D

/-- Adjusted cost `c_i` of the `i`-th early task (`shifted_guards.md`, Section 2). -/
def adjCost (I : ReducedInput) (i : Fin (I.a + I.t)) : Rat :=
  let base := max ((2 * (I.D : Rat)) / (I.dVal i : Rat)) ((2 : Rat) / 3)
  if i.val < I.dedLen then
    base - (2 * (I.b : Rat)) / ((I.D + I.dedLen : Nat) : Rat)
  else
    base

/-- Remaining late-single coefficient `β = 1/2 - 2b/D`. -/
def beta (I : ReducedInput) : Rat :=
  (1 : Rat) / 2 - (2 * (I.b : Rat)) / (I.D : Rat)

/-- Excess `L_i = (c_i - 1)_+`. -/
def Lcost (I : ReducedInput) (i : Fin (I.a + I.t)) : Rat :=
  max (I.adjCost i - 1) 0

theorem hD_pos (I : ReducedInput) : 0 < I.D := by
  have := I.hr; have := I.hDr; omega

theorem h4a_le_D (I : ReducedInput) : 4 * I.a ≤ I.D := by
  have := I.hDr; have := I.hab; omega

theorem h4b_le_D (I : ReducedInput) : 4 * I.b ≤ I.D := by
  have := I.hDr; have := I.hab; omega

theorem ha_le_D (I : ReducedInput) : I.a ≤ I.D := by
  have := I.h4a_le_D; omega

theorem hd_pos (I : ReducedInput) (i : Fin (I.a + I.t)) : 0 < I.dVal i := by
  have := I.hD_pos; have := I.hd_gt_D i; omega

theorem hs_pos (I : ReducedInput) (i : Fin (I.a + I.t)) : 0 < I.s i := by
  have h1 := I.hs_suffix i; unfold s; omega

theorem hs_le_D (I : ReducedInput) (i : Fin (I.a + I.t)) : I.s i ≤ I.D := by
  unfold s; omega

theorem hs_sorted (I : ReducedInput) (i j : Fin (I.a + I.t)) (hij : i.val ≤ j.val) :
    I.s i ≤ I.s j := by
  have hd := I.hd_sorted i j hij; unfold s; omega

theorem hs_add_D_le (I : ReducedInput) (i : Fin (I.a + I.t)) : I.D + I.s i ≤ I.dVal i := by
  have := I.hd_gt_D i; unfold s; omega

theorem hs_eq_sub_of_lt (I : ReducedInput) (i : Fin (I.a + I.t)) (h : I.s i < I.D) :
    I.dVal i = I.D + I.s i := by
  have := I.hd_gt_D i; unfold s at h ⊢; omega

theorem hq_le_D (I : ReducedInput) : I.q ≤ I.D := by
  have h0 := I.hs_suffix ⟨0, by have := I.ha_pos; omega⟩
  omega

theorem hbudget' (I : ReducedInput) :
    finSum I.adjCost + I.beta * (I.q : Rat) ≤ 2 * (I.a : Rat) :=
  I.hbudget

/-- `β ≥ 2a / D`. -/
theorem beta_ge (I : ReducedInput) : (2 * (I.a : Rat)) / (I.D : Rat) ≤ I.beta := by
  unfold beta
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have h2Dpos : (0 : Rat) < 2 * (I.D : Rat) := Rat.mul_pos (rat_natCast_pos (by omega : 0 < 2)) hDpos
  have hDne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hDpos
  have h4 : 4 * (I.a : Rat) + 4 * (I.b : Rat) ≤ (I.D : Rat) := by
    have hnat : 4 * I.a + 4 * I.b ≤ I.D := by
      have := I.hDr; have := I.hab; omega
    have hcast : ((4 * I.a + 4 * I.b : Nat) : Rat) ≤ (I.D : Rat) := rat_natCast_le hnat
    simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
  apply rat_le_of_mul_le_mul_right h2Dpos
  have h22 : (2 : Rat) * 2 = 4 := by
    change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
    rw [← Rat.natCast_mul]
  have hhalf : ((1 : Rat) / 2) * 2 = 1 :=
    rat_div_mul_cancel (rat_ne_zero_of_pos (rat_natCast_pos (by omega : 0 < 2)))
  have hlhs : (2 * (I.a : Rat)) / (I.D : Rat) * (2 * (I.D : Rat)) = 4 * (I.a : Rat) := by
    rw [Rat.mul_comm 2 (I.D : Rat), ← Rat.mul_assoc, rat_div_mul_cancel hDne,
        Rat.mul_comm (2 * (I.a : Rat)) 2, ← Rat.mul_assoc, h22]
  have hrhs1 : ((1 : Rat) / 2) * (2 * (I.D : Rat)) = (I.D : Rat) := by
    rw [← Rat.mul_assoc, hhalf, Rat.one_mul]
  have hrhs2 : ((2 * (I.b : Rat)) / (I.D : Rat)) * (2 * (I.D : Rat)) = 4 * (I.b : Rat) := by
    rw [Rat.mul_comm 2 (I.D : Rat), ← Rat.mul_assoc, rat_div_mul_cancel hDne,
        Rat.mul_comm (2 * (I.b : Rat)) 2, ← Rat.mul_assoc, h22]
  rw [hlhs, rat_sub_mul, hrhs1, hrhs2]
  have hsub := rat_sub_le_sub_right h4 (4 * (I.b : Rat))
  have hcancel : 4 * (I.a : Rat) + 4 * (I.b : Rat) - 4 * (I.b : Rat) = 4 * (I.a : Rat) := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rwa [hcancel] at hsub

theorem beta_nonneg (I : ReducedInput) : (0 : Rat) ≤ I.beta := by
  have h1 := I.beta_ge
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have h0 : (0 : Rat) ≤ (2 * (I.a : Rat)) / (I.D : Rat) :=
    rat_div_nonneg (Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 2)) (rat_natCast_le (Nat.zero_le _))) hDpos
  exact Rat.le_trans h0 h1

theorem rat_le_max_left (x y : Rat) : x ≤ max x y := by
  simp only [max, Max.max]
  split
  · assumption
  · exact Rat.le_refl

theorem rat_le_max_right (x y : Rat) : y ≤ max x y := by
  simp only [max, Max.max]
  split
  · exact Rat.le_refl
  · rename_i h
    cases Rat.le_total (a := x) (b := y) with
    | inl hxy => exact absurd hxy h
    | inr hyx => exact hyx

/-- Inside the deducted prefix, `c_i ≥ 2(D - b) / (D + dedLen)`. -/
theorem adjCost_ded_ge (I : ReducedInput) (i : Fin (I.a + I.t)) (hi : i.val < I.dedLen) :
    (2 * ((I.D - I.b : Nat) : Rat)) / ((I.D + I.dedLen : Nat) : Rat) ≤ I.adjCost i := by
  unfold adjCost
  rw [ite_eq_left hi]
  have hd_le : I.dVal i ≤ I.D + I.dedLen := I.hded_d i hi
  have hd_pos : (0 : Rat) < (I.dVal i : Rat) := rat_natCast_pos (I.hd_pos i)
  have h2D_nn : (0 : Rat) ≤ 2 * (I.D : Rat) :=
    Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 2)) (rat_natCast_le (Nat.zero_le _))
  have hdiv : (2 * (I.D : Rat)) / ((I.D + I.dedLen : Nat) : Rat) ≤
      (2 * (I.D : Rat)) / (I.dVal i : Rat) :=
    rat_div_le_div_of_le_right h2D_nn hd_pos (rat_natCast_le hd_le)
  have hbase : (2 * (I.D : Rat)) / ((I.D + I.dedLen : Nat) : Rat) ≤
      max ((2 * (I.D : Rat)) / (I.dVal i : Rat)) ((2 : Rat) / 3) :=
    Rat.le_trans hdiv (rat_le_max_left _ _)
  have hsub := rat_sub_le_sub_right hbase ((2 * (I.b : Rat)) / ((I.D + I.dedLen : Nat) : Rat))
  have hbD : I.b ≤ I.D := by have := I.h4b_le_D; omega
  have heq : (2 * (I.D : Rat)) / ((I.D + I.dedLen : Nat) : Rat) -
      (2 * (I.b : Rat)) / ((I.D + I.dedLen : Nat) : Rat) =
      (2 * ((I.D - I.b : Nat) : Rat)) / ((I.D + I.dedLen : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, ← rat_sub_mul]
    congr 1
    rw [← rat_mul_sub]
    congr 1
    have hadd : ((I.D - I.b : Nat) : Rat) + (I.b : Rat) = (I.D : Rat) := by
      rw [← Rat.natCast_add, Nat.sub_add_cancel hbD]
    rw [← hadd, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rwa [heq] at hsub

/-- Inside the deducted prefix, `c_i ≥ 3/2`. -/
theorem adjCost_ded_ge_three_halves (I : ReducedInput) (i : Fin (I.a + I.t))
    (hi : i.val < I.dedLen) : (3 : Rat) / 2 ≤ I.adjCost i := by
  have h1 := I.adjCost_ded_ge i hi
  have hden_pos : (0 : Rat) < ((I.D + I.dedLen : Nat) : Rat) :=
    rat_natCast_pos (by have := I.hD_pos; omega)
  have h2_pos : (0 : Rat) < (2 : Rat) := rat_natCast_pos (by omega : 0 < 2)
  have h2den_pos : (0 : Rat) < 2 * ((I.D + I.dedLen : Nat) : Rat) := Rat.mul_pos h2_pos hden_pos
  have hden_ne : ((I.D + I.dedLen : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  have hnat : 3 * (I.D + I.dedLen) ≤ 4 * (I.D - I.b) := by
    have := I.hded_bound; have := I.hDr; have := I.hab; omega
  have hrat : 3 * ((I.D + I.dedLen : Nat) : Rat) ≤ 4 * ((I.D - I.b : Nat) : Rat) := by
    have := rat_natCast_le hnat
    simpa [Rat.natCast_mul] using this
  have hstep : (3 : Rat) / 2 ≤ (2 * ((I.D - I.b : Nat) : Rat)) / ((I.D + I.dedLen : Nat) : Rat) := by
    apply rat_le_of_mul_le_mul_right h2den_pos
    have h32 : ((3 : Rat) / 2) * 2 = 3 := rat_div_mul_cancel (rat_ne_zero_of_pos h2_pos)
    have h22 : (2 : Rat) * 2 = 4 := by
      change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
      rw [← Rat.natCast_mul]
    have hl : ((3 : Rat) / 2) * (2 * ((I.D + I.dedLen : Nat) : Rat)) =
        3 * ((I.D + I.dedLen : Nat) : Rat) := by
      rw [← Rat.mul_assoc, h32]
    have hr : ((2 * ((I.D - I.b : Nat) : Rat)) / ((I.D + I.dedLen : Nat) : Rat)) *
        (2 * ((I.D + I.dedLen : Nat) : Rat)) = 4 * ((I.D - I.b : Nat) : Rat) := by
      rw [Rat.mul_comm 2 ((I.D + I.dedLen : Nat) : Rat), ← Rat.mul_assoc,
          rat_div_mul_cancel hden_ne, Rat.mul_comm (2 * ((I.D - I.b : Nat) : Rat)) 2,
          ← Rat.mul_assoc, h22]
    rw [hl, hr]; exact hrat
  exact Rat.le_trans hstep h1

/-- Every adjusted cost is at least `2/3`. -/
theorem adjCost_ge_two_thirds (I : ReducedInput) (i : Fin (I.a + I.t)) :
    (2 : Rat) / 3 ≤ I.adjCost i := by
  by_cases hi : i.val < I.dedLen
  · have h23_32 : (2 : Rat) / 3 ≤ (3 : Rat) / 2 := by
      have h6_pos : (0 : Rat) < (6 : Rat) := rat_natCast_pos (by omega : 0 < 6)
      apply rat_le_of_mul_le_mul_right h6_pos
      have h1 : (2 : Rat) / 3 * 6 = 4 := rat_nat_div_mul (by omega : 0 < 3) (by omega : 2 * 6 = 4 * 3)
      have h2 : (3 : Rat) / 2 * 6 = 9 := rat_nat_div_mul (by omega : 0 < 2) (by omega : 3 * 6 = 9 * 2)
      rw [h1, h2]; exact rat_natCast_le (by omega : 4 ≤ 9)
    exact Rat.le_trans h23_32 (I.adjCost_ded_ge_three_halves i hi)
  · unfold adjCost; rw [ite_eq_right hi]; exact rat_le_max_right _ _

/-- Outside the deducted prefix, `c_i ≥ 2D / d_i`. -/
theorem adjCost_ge_ratio (I : ReducedInput) (i : Fin (I.a + I.t)) (hi : I.dedLen ≤ i.val) :
    (2 * (I.D : Rat)) / (I.dVal i : Rat) ≤ I.adjCost i := by
  unfold adjCost; rw [ite_eq_right (by omega)]; exact rat_le_max_left _ _

/-- Consequences of (2): `t ≤ 2a` and `3βq ≤ 2(2a - t)`. -/
theorem eq2_bounds (I : ReducedInput) :
    I.t ≤ 2 * I.a ∧ 3 * I.beta * (I.q : Rat) ≤ 2 * ((2 * I.a - I.t : Nat) : Rat) := by
  have hsum : ((I.a + I.t : Nat) : Rat) * ((2 : Rat) / 3) ≤ finSum I.adjCost := by
    have := finSum_le (fun i : Fin (I.a + I.t) => I.adjCost_ge_two_thirds i)
    rwa [finSum_const] at this
  have h1 : ((I.a + I.t : Nat) : Rat) * ((2 : Rat) / 3) + I.beta * (I.q : Rat) ≤ 2 * (I.a : Rat) :=
    Rat.le_trans ((Rat.add_le_add_right (c := I.beta * (I.q : Rat))).mpr hsum) I.hbudget
  have hbq_nn : (0 : Rat) ≤ I.beta * (I.q : Rat) :=
    Rat.mul_nonneg I.beta_nonneg (rat_natCast_le (Nat.zero_le _))
  have h2 : ((I.a + I.t : Nat) : Rat) * ((2 : Rat) / 3) ≤ 2 * (I.a : Rat) := by
    have h0 := (Rat.add_le_add_left (c := ((I.a + I.t : Nat) : Rat) * ((2 : Rat) / 3))).mpr hbq_nn
    rw [Rat.add_zero] at h0
    exact Rat.le_trans h0 h1
  have h3pos : (0 : Rat) ≤ (3 : Rat) := rat_natCast_le (Nat.zero_le 3)
  have h32 : (3 : Rat) * ((2 : Rat) / 3) = 2 :=
    rat_mul_div_cancel (rat_ne_zero_of_pos (rat_natCast_pos (by omega : 0 < 3)))
  have h32_6 : (3 : Rat) * 2 = 6 := by
    change ((3 : Nat) : Rat) * ((2 : Nat) : Rat) = ((6 : Nat) : Rat)
    rw [← Rat.natCast_mul]
  have h23_6 : (2 : Rat) * 3 = 6 := by
    change ((2 : Nat) : Rat) * ((3 : Nat) : Rat) = ((6 : Nat) : Rat)
    rw [← Rat.natCast_mul]
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 h3pos
  have h3lhs : (3 : Rat) * (((I.a + I.t : Nat) : Rat) * ((2 : Rat) / 3)) =
      2 * ((I.a + I.t : Nat) : Rat) := by
    rw [Rat.mul_comm ((I.a + I.t : Nat) : Rat), ← Rat.mul_assoc, h32]
  have h3rhs : (3 : Rat) * (2 * (I.a : Rat)) = 6 * (I.a : Rat) := by
    rw [← Rat.mul_assoc, h32_6]
  rw [h3lhs, h3rhs] at h3
  have ht_le : I.t ≤ 2 * I.a := by
    have hcast : ((2 * (I.a + I.t) : Nat) : Rat) ≤ ((6 * I.a : Nat) : Rat) := by
      simpa [Rat.natCast_mul] using h3
    have hnat : 2 * (I.a + I.t) ≤ 6 * I.a := by exact_mod_cast hcast
    omega
  refine ⟨ht_le, ?_⟩
  have h4 := Rat.mul_le_mul_of_nonneg_left h1 h3pos
  rw [Rat.mul_add, h3lhs, h3rhs, ← Rat.mul_assoc] at h4
  have hdiff : 2 * ((I.a + I.t : Nat) : Rat) + 2 * ((2 * I.a - I.t : Nat) : Rat) = 6 * (I.a : Rat) := by
    rw [← Rat.mul_add, ← Rat.natCast_add]
    have hnat : I.a + I.t + (2 * I.a - I.t) = 3 * I.a := by omega
    rw [hnat, Rat.natCast_mul, ← Rat.mul_assoc]
    change ((2 : Nat) : Rat) * ((3 : Nat) : Rat) * (I.a : Rat) = ((6 : Nat) : Rat) * (I.a : Rat)
    rw [← Rat.natCast_mul]
  rw [← hdiff] at h4
  exact (Rat.add_le_add_left (c := 2 * ((I.a + I.t : Nat) : Rat))).mp h4

theorem ht_le (I : ReducedInput) : I.t ≤ 2 * I.a := I.eq2_bounds.1

/-! ### Role parameters (`shifted_guards.md`, Sections 3–6) -/

/-- `m = 2a - t`. -/
def m (I : ReducedInput) : Nat := 2 * I.a - I.t

/-- `w = (a - t)_+`. -/
def w (I : ReducedInput) : Nat := I.a - I.t

/-- `H = (t - a)_+`. -/
def H (I : ReducedInput) : Nat := I.t - I.a

/-- `u = #{i : s_i < a}` (number of urgent guards). -/
def u (I : ReducedInput) : Nat :=
  ((List.finRange (I.a + I.t)).filter (fun i => decide (I.s i < I.a))).length

/-- Outer deadline `E_j = d_{a + j}` (0-indexed `j : Fin t`). -/
def E (I : ReducedInput) (j : Fin I.t) : Nat :=
  I.dVal ⟨I.a + j.val, by omega⟩

/-- `C = max({w} ∪ {j - (E_j - 2D - u)_+ : 1 ≤ j ≤ t})`. -/
def C (I : ReducedInput) : Nat :=
  ((List.finRange I.t).map (fun j => (j.val + 1) - (I.E j - (2 * I.D + I.u)))).foldl max I.w

/-- `P = C - w` (number of pairs). -/
def P (I : ReducedInput) : Nat := I.C - I.w

/-- `g = t - C - H` (number of noncrossing long tasks). -/
def g (I : ReducedInput) : Nat := I.t - I.C - I.H

/-- `G = m - P` (number of guards). -/
def G (I : ReducedInput) : Nat := I.m - I.P

/-- `A = a + C` (number of guards + pair members + crossings). -/
def A (I : ReducedInput) : Nat := I.a + I.C

/-- `R = 2a - w - P`. -/
def R (I : ReducedInput) : Nat := 2 * I.a - I.w - I.P

/-- `M`: number of guards `0 ≤ k < G` with `s_k ≥ D/2` (`2 * s_k ≥ D`). -/
def M (I : ReducedInput) : Nat :=
  ((List.range I.G).filter (fun k => decide (I.D ≤ 2 * I.sAt k))).length

/-- `L = min(P, M)` (number of promoted guards). -/
def L (I : ReducedInput) : Nat := min I.P I.M

/-- `z = max({0} ∪ {1 ≤ j ≤ g : E_{C + j} < 2D + u + L + H + j})`. -/
def z (I : ReducedInput) : Nat :=
  ((List.range I.g).map (fun j0 =>
    if I.dAt (I.A + j0) < 2 * I.D + I.u + I.L + I.H + (j0 + 1) then j0 + 1 else 0)).foldl max 0

/-- `U = u + z`. -/
def U (I : ReducedInput) : Nat := I.u + I.z

/-- First displacement `A_i = D - s_{G + 2i}` of 0-indexed pair `i`. -/
def pairA (I : ReducedInput) (i : Nat) : Nat :=
  I.D - I.sAt (I.G + 2 * i)

/-- Second displacement `B_i = D - s_{G + 2i + 1}` of 0-indexed pair `i`. -/
def pairB (I : ReducedInput) (i : Nat) : Nat :=
  I.D - I.sAt (I.G + 2 * i + 1)

/-- Number of positive pairs `p_+ = #{0 ≤ i < P : A_i > 0}`. -/
def pPos (I : ReducedInput) : Nat :=
  ((List.range I.P).filter (fun i => decide (0 < I.pairA i))).length

/-- Insertion-case flag: `2(w + P) < a ∧ H + M ≤ g`. -/
def isInsertion (I : ReducedInput) : Bool :=
  decide (2 * (I.w + I.P) < I.a ∧ I.H + I.M ≤ I.g)

/-- Protected prefix length `J` (eq. (12)). -/
def J (I : ReducedInput) : Nat :=
  if I.isInsertion then max (max (I.G + I.H) (I.g + I.u + I.M)) I.m else I.G + I.g

/-- Path capacity offset `B = J + H + P + q + H` (eq. (12)). -/
def Bcap (I : ReducedInput) : Nat :=
  I.J + I.H + I.P + I.q + I.H

/-- Guard row-2 shift `σ = max(0, H + M * 1_insertion - 2w)`. -/
def guardSigma (I : ReducedInput) : Nat :=
  (I.H + if I.isInsertion then I.M else 0) - 2 * I.w

/-! ### Crossing parameters (`shifted_guards.md`, Section 5) -/

/-- Crossing displacement `b_j = D - s_{A - 1 - j}` (0-indexed `j < H`, nondecreasing). -/
def crossB (I : ReducedInput) (j : Nat) : Nat :=
  I.D - I.sAt (I.A - 1 - j)

/-- Number `ℓ` of positive crossings (`crossB j > 0`). -/
def crossEll (I : ReducedInput) : Nat :=
  ((List.range I.H).filter (fun j => decide (0 < I.crossB j))).length

/-- Tail offset `τ_j` of 0-indexed crossing `j < H`. -/
def crossTau (I : ReducedInput) (j : Nat) : Nat :=
  if 0 < I.P then
    I.q + I.u + (j + 1)
  else if j < I.H - I.crossEll then
    I.q + I.u + (j + 1) + I.crossEll
  else
    I.q + I.u + (j + 1) - (I.H - I.crossEll)

/-- Recursive crossing column `x_k` (`crossX 0 = g + u`; 0-indexed crossing `j` uses `crossX (j + 1)`). -/
def crossX (I : ReducedInput) : Nat → Nat
  | 0 => I.g + I.u
  | j + 1 => max (I.crossX j + 1) (I.crossB j + I.crossTau j)

end ReducedInput

/-! ### Calendar interface for `ReducedInput` -/

/-- Tagged task identifier for a `ReducedInput`:
- `common i`: `D - a` common-style tasks (deadline `D`),
- `early i`: `a + t` remaining early tasks (deadline `dVal i`),
- `late j`: `q` late singles (deadline `≥ 3D + j + 1`). -/
inductive ReducedTask (D a t q : Nat) where
  | common (i : Fin (D - a))
  | early (i : Fin (a + t))
  | late (j : Fin q)
  deriving DecidableEq

/-- A mixed-demand calendar for `ReducedInput` verified by a day-owner map:
- every common task gets 3 valid visits (for deadline `D`);
- every early task gets at least 2 valid visits (for deadline `dVal i`), and 3 if `dVal i ≤ 2D`;
- every late task `j` gets 1 valid visit (for deadline `3D + j + 1`). -/
structure ReducedCalendar (I : ReducedInput) where
  visits : ReducedTask I.D I.a I.t I.q → List Nat
  owner : Nat → ReducedTask I.D I.a I.t I.q
  owner_mem : ∀ τ day, day ∈ visits τ → owner day = τ
  valid_common : ∀ i,
    (visits (.common i)).length = 3 ∧ ValidVisits I.D (visits (.common i))
  valid_early : ∀ i,
    ValidVisits (I.dVal i) (visits (.early i)) ∧
    2 ≤ (visits (.early i)).length ∧
    (I.dVal i ≤ 2 * I.D → (visits (.early i)).length = 3)
  valid_late : ∀ j,
    (visits (.late j)).length = 1 ∧ ValidVisits (3 * I.D + j.val + 1) (visits (.late j))

/-- A `ReducedCalendar I` gives a `MixedSchedule` for any deadline list `ds` and quota `quo`
via an injective task embedding `emb` with non-smaller deadlines and covered quotas. -/
def ReducedCalendar.toMixedSchedule {I : ReducedInput} (C : ReducedCalendar I)
    {ds : List Nat} {quo : Fin ds.length → Nat}
    (emb : Fin ds.length → Option (ReducedTask I.D I.a I.t I.q))
    (hnone : ∀ idx, emb idx = none → quo idx = 0)
    (hinj : ∀ i j τ, emb i = some τ → emb j = some τ → i = j)
    (hspec : ∀ idx τ, emb idx = some τ →
      (match τ with
       | .common _ => I.D ≤ ds[idx] ∧ quo idx ≤ 3
       | .early k => I.dVal k ≤ ds[idx] ∧ quo idx ≤ (C.visits (.early k)).length
       | .late j => 3 * I.D + j.val + 1 ≤ ds[idx] ∧ quo idx ≤ 1)) :
    MixedSchedule ds quo where
  visits idx :=
    match emb idx with
    | none => []
    | some τ => (C.visits τ).take (quo idx)
  length_eq idx := by
    cases he : emb idx with
    | none => simp [hnone idx he]
    | some τ =>
      have hs := hspec idx τ he
      rw [List.length_take]
      cases τ with
      | common i =>
        rw [(C.valid_common i).1]; exact Nat.min_eq_left hs.2
      | early k =>
        exact Nat.min_eq_left hs.2
      | late j =>
        rw [(C.valid_late j).1]; exact Nat.min_eq_left hs.2
  valid idx := by
    cases he : emb idx with
    | none =>
      change ValidVisits ds[idx] []
      simp [ValidVisits, ValidVisitsFrom]
    | some τ =>
      have hs := hspec idx τ he
      cases τ with
      | common i =>
        exact validVisits_mono hs.1 (validVisits_take _ (C.valid_common i).2)
      | early k =>
        exact validVisits_mono hs.1 (validVisits_take _ (C.valid_early k).1)
      | late j =>
        exact validVisits_mono hs.1 (validVisits_take _ (C.valid_late j).2)
  disjoint i j day hi hj := by
    cases hei : emb i with
    | none => simp [hei] at hi
    | some τi =>
      cases hej : emb j with
      | none => simp [hej] at hj
      | some τj =>
        simp only [hei] at hi
        simp only [hej] at hj
        have h1 : C.owner day = τi := C.owner_mem τi day (List.mem_of_mem_take hi)
        have h2 : C.owner day = τj := C.owner_mem τj day (List.mem_of_mem_take hj)
        have hτ : τi = τj := h1.symm.trans h2
        subst hτ
        exact hinj i j τi hei hej

end Pinwheel.ThreeVisits.ShiftedGuards
