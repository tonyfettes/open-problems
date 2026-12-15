import Pinwheel.ThreeVisits.MixedPaths.Suffix

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Cost bounds for guards, pairs, and crossings (`mixed_paths.md`, Section 3)

In the regime `a < 2 * t`, defines `u`, `w`, `H`, `C0`, `C`, `S`, `P`, `g`, `G`, `R`, `z`, `U`,
proves Eq. (4), Eq. (6), `G ≥ u`, `g ≥ H`, and the main cost estimate Eq. (5).
-/

namespace MixedInput

/-- Number `u` of active tasks (within `0 .. a + t - 1`) with capped slack `< 2a`. -/
def u (I : MixedInput) : Nat :=
  ((List.finRange (I.a + I.t)).filter (fun i =>
    decide (I.s ⟨I.dOff + i.val, by have := I.dOff_add_a; omega⟩ < 2 * I.a))).length

theorem u_le_a_add_t (I : MixedInput) : I.u ≤ I.a + I.t := by
  unfold u
  have h := List.length_filter_le (p := fun i : Fin (I.a + I.t) =>
    decide (I.s ⟨I.dOff + i.val, by have := I.dOff_add_a; omega⟩ < 2 * I.a)) (List.finRange (I.a + I.t))
  simp only [List.length_finRange] at h; exact h

/-- Since `s` is sorted, the `u` urgent tasks are precisely the prefix `0 .. u - 1`. -/
theorem s_lt_two_a_iff (I : MixedInput) (i : Fin (I.a + I.t)) :
    I.s ⟨I.dOff + i.val, by have := I.dOff_add_a; omega⟩ < 2 * I.a ↔ i.val < I.u := by
  let p : Fin (I.a + I.t) → Bool := fun k =>
    decide (I.s ⟨I.dOff + k.val, by have := I.dOff_add_a; omega⟩ < 2 * I.a)
  have hmono : ∀ j k : Fin (I.a + I.t), j.val ≤ k.val → p k = true → p j = true := by
    intro j k hjk hpk
    have hk := of_decide_eq_true hpk
    have hs := I.s_sorted ⟨I.dOff + j.val, by have := I.dOff_add_a; omega⟩
      ⟨I.dOff + k.val, by have := I.dOff_add_a; omega⟩ (by dsimp only; omega)
    exact decide_eq_true (by omega)
  -- For a downward-closed predicate `p` on `Fin m`, `((finRange m).filter p).length` equals the first false index.
  have hlen : ∀ (m : Nat) (q : Fin m → Bool),
      (∀ j k : Fin m, j.val ≤ k.val → q k = true → q j = true) →
      ∀ x : Fin m, q x = true ↔ x.val < ((List.finRange m).filter q).length := by
    intro m
    induction m with
    | zero => intro _ _ x; exact Fin.elim0 x
    | succ m ih =>
      intro q hq x
      rw [List.finRange_succ, List.filter_cons]
      cases hq0 : q 0 with
      | true =>
        simp only [↓reduceIte, List.length_cons, List.filter_map, List.length_map]
        cases x using Fin.cases with
        | zero => simp [hq0]
        | succ y =>
          have hq' : ∀ j k : Fin m, j.val ≤ k.val → (q ∘ Fin.succ) k = true → (q ∘ Fin.succ) j = true :=
            fun j k hjk hk => hq j.succ k.succ (by simp [Fin.val_succ]; omega) hk
          have hy := ih (q ∘ Fin.succ) hq' y
          simp only [Function.comp_apply, Fin.val_succ] at hy ⊢
          rw [hy]; omega
      | false =>
        have hall : ∀ y : Fin m, q y.succ = false := by
          intro y
          cases hy : q y.succ with
          | false => rfl
          | true =>
            have := hq 0 y.succ (Nat.zero_le _) hy
            rw [hq0] at this; cases this
        have hnil : ((List.finRange m).map Fin.succ).filter q = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
          rw [hall y]; decide
        simp only [Bool.false_eq_true, ↓reduceIte, hnil, List.length_nil]
        cases x using Fin.cases with
        | zero => simp [hq0]
        | succ y => simp [hall y]
  have h := hlen (I.a + I.t) p hmono i
  change decide (I.s ⟨I.dOff + i.val, by have := I.dOff_add_a; omega⟩ < 2 * I.a) = true ↔ i.val < I.u at h
  rw [decide_eq_true_eq] at h
  exact h

def w (I : MixedInput) : Nat := I.a - I.t
def H (I : MixedInput) : Nat := I.t - I.a

/-- `C_0 = max_{0 ≤ j < t} ((j + 1) - (E_j - (2D + u))_+)`. -/
def C0 (I : MixedInput) : Nat :=
  finMax (fun j : Fin I.t => (j.val + 1) - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)))

/-- `C = max(w, C_0)`. -/
def C (I : MixedInput) : Nat := max I.w I.C0

theorem C0_pos (I : MixedInput) : 1 ≤ I.C0 := by
  have ht := I.t_pos
  have h0 := le_finMax (fun j : Fin I.t =>
    (j.val + 1) - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u))) ⟨0, ht⟩
  have hE0 : I.E ⟨0, I.hn_pos⟩ < 2 * I.D := I.hE0_lt_2D
  change 1 - (I.E ⟨0, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)) ≤ I.C0 at h0
  omega

theorem C0_le_t (I : MixedInput) : I.C0 ≤ I.t := by
  apply finMax_le; intro j; have := j.isLt; omega

theorem C_pos (I : MixedInput) : 1 ≤ I.C := Nat.le_trans I.C0_pos (Nat.le_max_right _ _)

theorem C_le_t (I : MixedInput) (ha : I.a < 2 * I.t) : I.C ≤ I.t := by
  unfold C w
  have := I.C0_le_t; omega

theorem w_le_C (I : MixedInput) : I.w ≤ I.C := Nat.le_max_left _ _
theorem C0_le_C (I : MixedInput) : I.C0 ≤ I.C := Nat.le_max_right _ _

/-- Eq. (4): for `C ≤ j < t`, `E_j ≥ 2D + u + (j + 1 - C)`. -/
theorem eq4 (I : MixedInput) (j : Fin I.t) (hj : I.C ≤ j.val) :
    2 * I.D + I.u + (j.val + 1 - I.C) ≤ I.E ⟨j.val, by have := I.t_le_n; omega⟩ := by
  have h := le_finMax (fun k : Fin I.t =>
    (k.val + 1) - (I.E ⟨k.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u))) j
  have hle := I.C0_le_C
  change (j.val + 1) - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)) ≤ I.C0 at h
  omega

/-- All urgent tasks lie within `0 .. a + C - 1`. -/
theorem u_le_a_add_C (I : MixedInput) : I.u ≤ I.a + I.C := by
  by_cases hle : I.u ≤ I.a
  · omega
  · have hu_pos : 0 < I.u := by omega
    have hu_le := I.u_le_a_add_t
    have hlt : I.s ⟨I.dOff + (I.u - 1), by have := I.dOff_add_a; omega⟩ < 2 * I.a :=
      (I.s_lt_two_a_iff ⟨I.u - 1, by omega⟩).mpr (by dsimp only; omega)
    have h2a_lt_D : 2 * I.a < I.D := by have := I.hDr; have := I.dOff_add_a; omega
    let j : Fin I.t := ⟨I.u - 1 - I.a, by omega⟩
    have hEj : I.E ⟨j.val, by have := I.t_le_n; omega⟩ < 2 * I.D := by
      unfold s at hlt; dsimp only at hlt; unfold E
      have heq : I.dVal ⟨I.r + j.val, by have := I.t_le_n; omega⟩ =
          I.dVal ⟨I.dOff + (I.u - 1), by have := I.dOff_add_a; have := I.t_le_n; omega⟩ := by
        congr 1; exact Fin.ext (by have := I.dOff_add_a; dsimp only [j]; omega)
      rw [heq]; omega
    have hC0 := le_finMax (fun k : Fin I.t =>
      (k.val + 1) - (I.E ⟨k.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u))) j
    change (j.val + 1) - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)) ≤ I.C0 at hC0
    have := I.C0_le_C
    dsimp only [j] at hEj hC0; omega

/-- Active capped slack `S_i = s_{dOff + i}` for `0 ≤ i < a + C`. -/
def S (I : MixedInput) (i : Fin (I.a + I.C)) (ha : I.a < 2 * I.t) : Nat :=
  I.s ⟨I.dOff + i.val, by have := I.dOff_add_a; have := I.C_le_t ha; omega⟩

/-- Counts `P`, `g`, `G`, `R`. -/
def P (I : MixedInput) : Nat := I.C - I.w
def g (I : MixedInput) : Nat := I.t - I.C - I.H
def G (I : MixedInput) : Nat := 3 * I.w + I.g - I.H
def R (I : MixedInput) : Nat := I.G + I.g + I.P + I.H

/-- Maximizing index `C0 + y0` for `C0`: `C0 + y0 ≤ t` and `E_{C0 + y0 - 1} ≤ 2D + u + y0`. -/
theorem exists_y0_witness (I : MixedInput) :
    ∃ y0 : Nat, I.C0 + y0 ≤ I.t ∧
      ∃ h : I.C0 + y0 - 1 < I.n, I.E ⟨I.C0 + y0 - 1, h⟩ ≤ 2 * I.D + I.u + y0 := by
  have hC0pos := I.C0_pos
  rcases finMax_exists (fun j : Fin I.t =>
    (j.val + 1) - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)))
    (show 0 < I.C0 by omega) with ⟨j0, hj0⟩
  change (j0.val + 1) - (I.E ⟨j0.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)) = I.C0 at hj0
  have hj0_lt := j0.isLt
  have ht_le := I.t_le_n
  let y0 := j0.val + 1 - I.C0
  refine ⟨y0, by dsimp only [y0]; omega, by dsimp only [y0]; omega, ?_⟩
  have hfin : (⟨I.C0 + y0 - 1, by dsimp only [y0]; omega⟩ : Fin I.n) = ⟨j0.val, by omega⟩ :=
    Fin.ext (by dsimp only [y0]; omega)
  rw [hfin]; dsimp only [y0]; omega

/-- Algebraic helper: for `d > 0` with `s = min(D, d - D)` and `d ≤ 2D + err`,
`1 + (D - s)/(D + s) - err/(2D) ≤ 2D / d`. -/
private theorem outer_capped_slack_bound (D d err : Nat) (hD : 0 < D) (hd : D < d) (herr : d ≤ 2 * D + err) :
    let s := min D (d - D)
    (1 : Rat) + ((D - s : Nat) : Rat) / ((D + s : Nat) : Rat) - (err : Rat) / (2 * (D : Rat)) ≤
      (2 * (D : Rat)) / (d : Rat) := by
  intro s
  have hDpos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
  have h2Dpos : (0 : Rat) < 2 * (D : Rat) := Rat.mul_pos (by decide) hDpos
  by_cases h2D : d ≤ 2 * D
  · have hs : s = d - D := by dsimp only [s]; omega
    have hDs : D + s = d := by omega
    have h1 : (1 : Rat) + ((D - s : Nat) : Rat) / ((D + s : Nat) : Rat) = (2 * (D : Rat)) / (d : Rat) := by
      have hd_pos : (0 : Rat) < (d : Rat) := rat_natCast_pos (by omega)
      have hne : (d : Rat) ≠ 0 := rat_ne_zero_of_pos hd_pos
      rw [hDs]
      have h1d : (1 : Rat) = (d : Rat) / (d : Rat) := by
        symm; exact rat_div_eq_of_eq_mul hne (by rw [Rat.one_mul])
      rw [h1d, ← rat_add_div, ← Rat.natCast_add, show d + (D - s) = 2 * D by omega, Rat.natCast_mul]
      rfl
    rw [h1, Rat.sub_eq_add_neg]
    have herr_nn : (0 : Rat) ≤ (err : Rat) / (2 * (D : Rat)) := rat_div_nonneg Rat.natCast_nonneg h2Dpos
    have hneg : -((err : Rat) / (2 * (D : Rat))) ≤ 0 := by
      have := (Rat.add_le_add_right (c := -((err : Rat) / (2 * (D : Rat))))).mpr herr_nn
      rwa [Rat.zero_add, Rat.add_neg_cancel] at this
    have hle := (Rat.add_le_add_left (c := (2 * (D : Rat)) / (d : Rat))).mpr hneg
    rwa [Rat.add_zero] at hle
  · have hs : s = D := by dsimp only [s]; omega
    have h0 : ((D - s : Nat) : Rat) / ((D + s : Nat) : Rat) = 0 := by
      rw [hs, Nat.sub_self]; change ((0 : Nat) : Rat) / _ = 0
      rw [Rat.div_def]; exact Rat.zero_mul _
    rw [h0, Rat.add_zero]
    have hdiv : (2 * (D : Rat)) / ((2 * D + err : Nat) : Rat) ≤ (2 * (D : Rat)) / (d : Rat) :=
      rat_div_le_div_of_le_right (Rat.le_of_lt h2Dpos) (rat_natCast_pos (by omega)) (by exact_mod_cast herr)
    have hstep : (1 : Rat) - (err : Rat) / (2 * (D : Rat)) ≤ (2 * (D : Rat)) / ((2 * D + err : Nat) : Rat) := by
      have hden_pos : (0 : Rat) < ((2 * D + err : Nat) : Rat) := rat_natCast_pos (by omega)
      apply rat_le_of_mul_le_mul_right (Rat.mul_pos h2Dpos hden_pos)
      rw [rat_sub_mul, Rat.one_mul, ← Rat.mul_assoc ((err : Rat) / (2 * (D : Rat))),
          rat_div_mul_cancel (rat_ne_zero_of_pos h2Dpos),
          rat_div_mul_eq (rat_ne_zero_of_pos hden_pos) (show (2 * (D : Rat)) * (2 * (D : Rat) * ((2 * D + err : Nat) : Rat)) =
            (2 * (D : Rat) * (2 * (D : Rat))) * ((2 * D + err : Nat) : Rat) by rw [← Rat.mul_assoc])]
      rw [Rat.natCast_add, Rat.natCast_mul 2 D]
      have h2D : ((2 : Nat) : Rat) * (D : Rat) = 2 * (D : Rat) := rfl
      rw [h2D]
      have hexp : 2 * (D : Rat) * (2 * (D : Rat) + (err : Rat)) - (err : Rat) * (2 * (D : Rat) + (err : Rat)) =
          2 * (D : Rat) * (2 * (D : Rat)) - (err : Rat) * (err : Rat) := by
        rw [Rat.mul_add, Rat.mul_add, Rat.mul_comm (err : Rat) (2 * (D : Rat)),
            Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
            Rat.add_assoc (2 * (D : Rat) * (2 * (D : Rat))),
            ← Rat.add_assoc (2 * (D : Rat) * (err : Rat)),
            Rat.add_neg_cancel, Rat.zero_add]
      rw [hexp, Rat.sub_eq_add_neg]
      have he2 : (0 : Rat) ≤ (err : Rat) * (err : Rat) := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
      have hneg : -((err : Rat) * (err : Rat)) ≤ 0 := by
        have := (Rat.add_le_add_right (c := -((err : Rat) * (err : Rat)))).mpr he2
        rwa [Rat.zero_add, Rat.add_neg_cancel] at this
      have hle := (Rat.add_le_add_left (c := 2 * (D : Rat) * (2 * (D : Rat)))).mpr hneg
      rwa [Rat.add_zero] at hle
    exact Rat.le_trans hstep hdiv

/-- Exact identity for middle tasks: `2D / (D + s) = 1 + (D - s) / (D + s)` when `d = D + s ≤ 2D`. -/
private theorem mid_cost_eq_one_add (D d : Nat) (_hD : 0 < D) (hd1 : D < d) (hd2 : d ≤ 2 * D) :
    let s := min D (d - D)
    (2 * (D : Rat)) / (d : Rat) = (1 : Rat) + ((D - s : Nat) : Rat) / ((D + s : Nat) : Rat) := by
  intro s
  have hs : s = d - D := by dsimp only [s]; omega
  have hDs : D + s = d := by omega
  have hne : (d : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos (by omega))
  rw [hDs]
  have h1d : (1 : Rat) = (d : Rat) / (d : Rat) := by symm; exact rat_div_eq_of_eq_mul hne (by rw [Rat.one_mul])
  rw [h1d, ← rat_add_div, ← Rat.natCast_add, show d + (D - s) = 2 * D by omega, Rat.natCast_mul]
  rfl

/-- Algebraic helper: `1 - 2/3 = 1/3` in `Rat`. -/
private theorem rat_one_sub_two_thirds : (1 : Rat) - (2 : Rat) / 3 = (1 : Rat) / 3 := by
  have heq : ((1 : Rat) - (2 : Rat) / 3) * 3 = ((1 : Rat) / 3) * 3 := by
    rw [rat_sub_mul, Rat.one_mul, rat_div_mul_cancel (by decide), rat_div_mul_cancel (by decide)]
    have h3 : ((3 : Nat) : Rat) = ((1 : Nat) : Rat) + ((2 : Nat) : Rat) := by rw [← Rat.natCast_add]
    change ((3 : Nat) : Rat) - ((2 : Nat) : Rat) = ((1 : Nat) : Rat)
    rw [h3, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  have hinv := congrArg (· * (3 : Rat)⁻¹) heq
  rw [Rat.mul_assoc ((1 : Rat) - _), Rat.mul_inv_cancel _ (by decide), Rat.mul_one,
      Rat.mul_assoc ((1 : Rat) / 3), Rat.mul_inv_cancel _ (by decide), Rat.mul_one] at hinv
  exact hinv

/-- Algebraic helper: `(C + y0) * ((u + y0) / (2D)) ≤ 3 * (u + y0) / 28` when `C + y0 ≤ t` and `2t < 3r`, `7r ≤ D`. -/
private theorem combined_error_bound (I : MixedInput) {y0 : Nat} (hCy : I.C + y0 ≤ I.t) :
    ((I.C + y0 : Nat) : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) ≤
      (3 * ((I.u + y0 : Nat) : Rat)) / 28 := by
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have h2Dpos : (0 : Rat) < 2 * (I.D : Rat) := Rat.mul_pos (by decide) hDpos
  rw [rat_mul_div_assoc, rat_div_le_iff h2Dpos]
  apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 28)
  rw [Rat.mul_assoc ((3 * ((I.u + y0 : Nat) : Rat)) / 28), Rat.mul_comm (2 * (I.D : Rat)) 28,
      ← Rat.mul_assoc, rat_div_mul_cancel (by decide)]
  have hnat : (I.C + y0) * 28 ≤ 3 * (2 * I.D) := by
    have := I.two_t_lt_three_r; have := I.hDr; omega
  have hmul : ((I.C + y0) * 28) * (I.u + y0) ≤ (3 * (2 * I.D)) * (I.u + y0) :=
    Nat.mul_le_mul_right (I.u + y0) hnat
  have hcast : ((((I.C + y0) * 28) * (I.u + y0) : Nat) : Rat) ≤ (((3 * (2 * I.D)) * (I.u + y0) : Nat) : Rat) := by
    exact_mod_cast hmul
  rw [Rat.natCast_mul ((I.C + y0) * 28), Rat.natCast_mul (I.C + y0) 28,
      Rat.natCast_mul (3 * (2 * I.D)), Rat.natCast_mul 3 (2 * I.D), Rat.natCast_mul 2 I.D] at hcast
  have hl : ((I.C + y0 : Nat) : Rat) * ((I.u + y0 : Nat) : Rat) * 28 =
      ((I.C + y0 : Nat) : Rat) * ((28 : Nat) : Rat) * ((I.u + y0 : Nat) : Rat) :=
    rat_mul_right_comm _ _ _
  have hr : 3 * ((I.u + y0 : Nat) : Rat) * (2 * (I.D : Rat)) =
      ((3 : Nat) : Rat) * (((2 : Nat) : Rat) * (I.D : Rat)) * ((I.u + y0 : Nat) : Rat) := by
    rw [Rat.mul_assoc 3, Rat.mul_comm ((I.u + y0 : Nat) : Rat), ← Rat.mul_assoc]
    rfl
  rw [hl, hr]; exact hcast

/-- Helper for `eq6_core`: outer lower bound from Eq. (2) on `J = {j < C + max y0 z_ext}`. -/
private theorem eq6_outer_lower (I : MixedInput) (ha : I.a < 2 * I.t) (hC0 : I.C = I.C0)
    {y0 : Nat} (hC0y_le : I.C0 + y0 ≤ I.t) (hC0y_lt : I.C0 + y0 - 1 < I.n)
    (hEy0 : I.E ⟨I.C0 + y0 - 1, hC0y_lt⟩ ≤ 2 * I.D + I.u + y0)
    (z_ext : Nat) (hz_le : I.C + z_ext ≤ I.t)
    (extra_gain : Rat)
    (hextra : ∀ j : Nat, (hj : I.C + j < I.t) → j < z_ext →
      extra_gain ≤ (2 * (I.D : Rat)) / (I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3) :
    (2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2 +
      (((I.C : Rat) / 3 +
        finSum (fun j : Fin I.C =>
          ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat)) -
        (I.C : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)))) +
        (y0 : Rat) * ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) +
        ((z_ext - y0 : Nat) : Rat) * extra_gain) ≤
    finSum (fun j : Fin I.n => (2 * (I.D : Rat)) / (I.E j : Rat)) := by
  let mJ := I.C + max y0 z_ext
  have hmJ_le_t : mJ ≤ I.t := by dsimp only [mJ]; omega
  let J : Fin I.t → Bool := fun j => decide (j.val < mJ)
  have hJ_split :
      finSum (fun j : Fin I.C => (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ : Rat) - (2 : Rat) / 3) +
      (y0 : Rat) * ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) +
      ((z_ext - y0 : Nat) : Rat) * extra_gain ≤
      finSum (fun j : Fin I.t =>
        if J j then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
        else 0) := by
    rw [finSum_split hmJ_le_t, finSum_split (by dsimp only [mJ]; omega : I.C + y0 ≤ mJ),
        finSum_split (by omega : I.C ≤ I.C + y0)]
    have hpart4 : (0 : Rat) ≤ finSum (fun j : Fin (I.t - mJ) =>
        if J ⟨mJ + j.val, by omega⟩ then
          (2 * (I.D : Rat)) / (I.E ⟨mJ + j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
        else 0) := by
      apply finSum_nonneg; intro j
      have hf : J ⟨mJ + j.val, by omega⟩ = false := decide_eq_false (by dsimp only; omega)
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
    have hpart1 : finSum (fun j : Fin I.C =>
        (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ : Rat) - (2 : Rat) / 3) ≤
        finSum (fun j : Fin I.C =>
          if J ⟨j.val, by have := I.C_le_t ha; omega⟩ then
            (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ : Rat) - (2 : Rat) / 3
          else 0) := by
      apply finSum_le; intro j
      have ht : J ⟨j.val, by have := I.C_le_t ha; omega⟩ = true := decide_eq_true (by dsimp only [mJ]; omega)
      simp only [ht, ↓reduceIte]; exact Rat.le_refl
    have hpart2 : (y0 : Rat) * ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) ≤
        finSum (fun j : Fin (I.C + y0 - I.C) =>
          if J ⟨I.C + j.val, by omega⟩ then
            (2 * (I.D : Rat)) / (I.E ⟨I.C + j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
          else 0) := by
      rw [show (y0 : Rat) * ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) =
          finSum (fun _ : Fin (I.C + y0 - I.C) => (1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) by
        rw [finSum_const]; congr 1; exact congrArg Nat.cast (by omega)]
      apply finSum_le; intro j
      have ht : J ⟨I.C + j.val, by omega⟩ = true := decide_eq_true (by dsimp only [mJ]; omega)
      simp only [ht, ↓reduceIte]
      have hEj_le : I.E ⟨I.C + j.val, by have := I.t_le_n; omega⟩ ≤ 2 * I.D + (I.u + y0) := by
        have hle := I.hE_sorted ⟨I.C + j.val, by have := I.t_le_n; omega⟩
          ⟨I.C0 + y0 - 1, hC0y_lt⟩ (by dsimp only; omega)
        omega
      have h1 := outer_capped_slack_bound I.D (I.E ⟨I.C + j.val, by have := I.t_le_n; omega⟩) (I.u + y0)
        I.hD_pos (I.hE_gt_D _) hEj_le
      have hnn : (0 : Rat) ≤ ((I.D - min I.D (I.E ⟨I.C + j.val, by have := I.t_le_n; omega⟩ - I.D) : Nat) : Rat) /
          ((I.D + min I.D (I.E ⟨I.C + j.val, by have := I.t_le_n; omega⟩ - I.D) : Nat) : Rat) :=
        rat_div_nonneg Rat.natCast_nonneg (rat_natCast_pos (by have := I.hD_pos; omega))
      have h1' : (1 : Rat) - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)) ≤
          (2 * (I.D : Rat)) / (I.E ⟨I.C + j.val, by have := I.t_le_n; omega⟩ : Rat) := by
        have hadd := (Rat.add_le_add_left (c := (1 : Rat))).mpr hnn
        rw [Rat.add_zero] at hadd
        exact Rat.le_trans (rat_sub_le_sub_right hadd _) h1
      have hsub := rat_sub_le_sub_right h1' ((2 : Rat) / 3)
      have h13 : (1 : Rat) - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)) - (2 : Rat) / 3 =
          (1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)) := by
        rw [← rat_one_sub_two_thirds, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
        ac_rfl
      rwa [h13] at hsub
    have hpart3 : ((z_ext - y0 : Nat) : Rat) * extra_gain ≤
        finSum (fun j : Fin (mJ - (I.C + y0)) =>
          if J ⟨I.C + y0 + j.val, by omega⟩ then
            (2 * (I.D : Rat)) / (I.E ⟨I.C + y0 + j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
          else 0) := by
      rw [show ((z_ext - y0 : Nat) : Rat) * extra_gain =
          finSum (fun _ : Fin (mJ - (I.C + y0)) => extra_gain) by
        rw [finSum_const]; congr 1; exact congrArg Nat.cast (by dsimp only [mJ]; omega)]
      apply finSum_le; intro j
      have ht : J ⟨I.C + y0 + j.val, by omega⟩ = true := decide_eq_true (by dsimp only [mJ]; omega)
      simp only [ht, ↓reduceIte]
      have hlt_z : y0 + j.val < z_ext := by have := j.isLt; dsimp only [mJ] at this; omega
      have hx := hextra (y0 + j.val) (by omega) hlt_z
      have hfin : (⟨I.C + y0 + j.val, by have := I.t_le_n; omega⟩ : Fin I.n) =
          ⟨I.C + (y0 + j.val), by have := I.t_le_n; omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [hfin]
    have h123 := rat_add_le_add (rat_add_le_add hpart1 hpart2) hpart3
    have h1234 := rat_add_le_add h123 hpart4
    rwa [Rat.add_zero] at h1234
  have hC_outer :
      (I.C : Rat) / 3 +
      finSum (fun j : Fin I.C =>
        ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat)) -
      (I.C : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) ≤
      finSum (fun j : Fin I.C =>
        (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ : Rat) - (2 : Rat) / 3) := by
    have hconst : (I.C : Rat) / 3 - (I.C : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) =
        finSum (fun _ : Fin I.C => (1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) := by
      rw [finSum_const, rat_mul_sub, rat_mul_div_assoc (I.C : Rat) 1 3, Rat.mul_one]
    have hrearr : (I.C : Rat) / 3 +
        finSum (fun j : Fin I.C =>
          ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat)) -
        (I.C : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) =
        finSum (fun j : Fin I.C =>
          ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) +
            ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)))) := by
      rw [finSum_add, ← hconst, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
    rw [hrearr]
    apply finSum_le; intro j
    have hEj_le : I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ ≤ 2 * I.D + (I.u + y0) := by
      have hle := I.hE_sorted ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩
        ⟨I.C0 + y0 - 1, hC0y_lt⟩ (by dsimp only; omega)
      omega
    have h1 := outer_capped_slack_bound I.D (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩)
      (I.u + y0) I.hD_pos (I.hE_gt_D _) hEj_le
    have hS_eq : I.S ⟨I.a + j.val, by omega⟩ ha =
        min I.D (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ - I.D) := by
      unfold S s E; congr 2; congr 1; exact Fin.ext (by have := I.dOff_add_a; dsimp only; omega)
    rw [hS_eq]
    have hsub := rat_sub_le_sub_right h1 ((2 : Rat) / 3)
    have hre : ((I.D - min I.D (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ - I.D) : Nat) : Rat) /
        ((I.D + min I.D (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ - I.D) : Nat) : Rat) +
        ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) =
        (1 : Rat) + ((I.D - min I.D (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ - I.D) : Nat) : Rat) /
        ((I.D + min I.D (I.E ⟨j.val, by have := I.t_le_n; have := I.C_le_t ha; omega⟩ - I.D) : Nat) : Rat) -
        ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)) - (2 : Rat) / 3 := by
      rw [← rat_one_sub_two_thirds, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      ac_rfl
    rwa [hre]
  exact Rat.le_trans
    (rat_add_le_add (Rat.le_refl (a := (2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2))
      (Rat.le_trans (rat_add_le_add (rat_add_le_add hC_outer Rat.le_refl) Rat.le_refl) hJ_split))
    (I.eq2 J)

/-- Core Eq. (6) when `C = C0` (with an optional extra set of outer tasks `C + y0 .. C + z - 1`
each gaining at least `extra_gain` over `2/3`). -/
theorem eq6_core (I : MixedInput) (ha : I.a < 2 * I.t) (hC0 : I.C = I.C0)
    (z_ext : Nat) (hz_le : I.C + z_ext ≤ I.t)
    (extra_gain : Rat)
    (hextra : ∀ j : Nat, (hj : I.C + j < I.t) → j < z_ext →
      extra_gain ≤ (2 * (I.D : Rat)) / (I.E ⟨I.C + j, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3) :
    ∃ (I_ded y0 : Nat),
      I_ded ≤ I.a + I.C ∧
      (I_ded = 0 ∨ (I.q ≤ I_ded ∧ 0 < I_ded ∧ I_ded ≤ I.a + I.t ∧
        ∀ k : Fin (I.r + I.n), k.val < I.dOff + I_ded → I.dVal k ≤ I.D + I_ded)) ∧
      I.C + y0 ≤ I.t ∧
      finSum (fun i : Fin (I.a + I.C) =>
        ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
          (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
        I.beta * (I.q : Rat) + ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
        ((z_ext - y0 : Nat) : Rat) * extra_gain ≤
      (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 + (3 * (I.u : Rat)) / 28 := by
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  rcases I.exists_y0_witness with ⟨y0, hC0y_le, hC0y_lt, hEy0⟩
  have hCy_le : I.C + y0 ≤ I.t := by omega
  rcases I.prefix_adjustment with ⟨I_ded, hIded_le_at, hIded_cases, hIded_bound⟩
  have hIded_le_aC : I_ded ≤ I.a + I.C := by
    rcases hIded_cases with rfl | ⟨_, hIded_pos, hle_Di⟩
    · omega
    · by_cases hle_a : I_ded ≤ I.a
      · omega
      · have hIded_lt_D : I_ded < I.D := by have := I.two_t_lt_three_r; have := I.hDr; have := I.dOff_add_a; omega
        let j : Fin I.t := ⟨I_ded - 1 - I.a, by have := I.dOff_add_a; omega⟩
        have hEj : I.E ⟨j.val, by have := I.t_le_n; omega⟩ < 2 * I.D := by
          unfold E; dsimp only
          have h := hle_Di ⟨I.r + j.val, by have := I.t_le_n; omega⟩ (by have := I.dOff_add_a; dsimp only [j]; omega)
          omega
        have hC := le_finMax (fun k : Fin I.t =>
          (k.val + 1) - (I.E ⟨k.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u))) j
        change (j.val + 1) - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)) ≤ I.C0 at hC
        have := I.C0_le_C
        dsimp only [j] at hEj hC; omega
  have hchain1 := I.eq6_outer_lower ha hC0 hC0y_le hC0y_lt hEy0 z_ext hz_le extra_gain hextra
  have hmid_eq : finSum (fun k : Fin (I.r - I.dOff) => (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat)) =
      (I.a : Rat) + finSum (fun i : Fin I.a =>
        ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)) := by
    have hlen : I.r - I.dOff = I.a := rfl
    rw [show (I.a : Rat) = finSum (fun _ : Fin I.a => (1 : Rat)) by rw [finSum_const, Rat.mul_one], ← finSum_add]
    exact finSum_congr_len hlen (fun k => by
      have hd_le_2D : I.dVal ⟨I.dOff + k.val, by omega⟩ ≤ 2 * I.D := by
        have h := I.hd_sorted ⟨I.dOff + k.val, by omega⟩ ⟨I.r, by have := I.hn_pos; omega⟩ (by dsimp only; omega)
        have := I.hE0_lt_2D; omega
      have hm := mid_cost_eq_one_add I.D (I.dVal ⟨I.dOff + k.val, by omega⟩) I.hD_pos (I.hd_gt_D _) hd_le_2D
      have hS_eq : I.S ⟨k.val, by omega⟩ ha = min I.D (I.dVal ⟨I.dOff + k.val, by omega⟩ - I.D) := rfl
      rw [hS_eq]; exact hm)
  have hbudget := I.hbudget
  rw [finSum_split (by omega : I.r ≤ I.r + I.n),
      finSum_split (by have := I.dOff_lt_r; omega : I.dOff ≤ I.r)] at hbudget
  have hout_eq : finSum (fun i : Fin (I.r + I.n - I.r) =>
      (2 * (I.D : Rat)) / (I.dVal ⟨I.r + i.val, by omega⟩ : Rat)) =
      finSum (fun j : Fin I.n => (2 * (I.D : Rat)) / (I.E j : Rat)) :=
    finSum_congr_len (by omega) (fun _ => rfl)
  rw [hout_eq, hmid_eq] at hbudget
  have hS_split : finSum (fun i : Fin (I.a + I.C) =>
      ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) =
      finSum (fun i : Fin I.a => ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)) +
      finSum (fun j : Fin I.C => ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat)) := by
    rw [finSum_split (by omega : I.a ≤ I.a + I.C)]
    congr 1; exact finSum_congr_len (by omega) (fun _ => rfl)
  have hded_sum : finSum (fun i : Fin (I.a + I.C) =>
      if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0) =
      (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
    rw [finSum_split hIded_le_aC]
    have h1 : finSum (fun i : Fin I_ded =>
        if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0) =
        (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
      have : (fun i : Fin I_ded => if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0) =
          (fun _ : Fin I_ded => (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat)) := by
        funext i; simp only [i.isLt, ↓reduceIte]
      rw [this, finSum_const, rat_mul_div_assoc, Rat.mul_comm (I_ded : Rat)]
    have h2 : finSum (fun i : Fin (I.a + I.C - I_ded) =>
        if I_ded + i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0) = 0 := by
      have : (fun i : Fin (I.a + I.C - I_ded) =>
          if I_ded + i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0) =
          (fun _ => (0 : Rat)) := by
        funext i; have hne : ¬ (I_ded + i.val < I_ded) := by omega
        simp only [hne, ↓reduceIte]
      rw [this, finSum_const, Rat.mul_zero]
    rw [h1, h2, Rat.add_zero]
  have hsub_sum : finSum (fun i : Fin (I.a + I.C) =>
      ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
        (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
      (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat) =
      finSum (fun i : Fin (I.a + I.C) => ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) := by
    rw [← hded_sum, ← finSum_add]
    congr 1; funext i
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  have herr_bound := I.combined_error_bound hCy_le
  have hCy_err : (I.C : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) +
      (y0 : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) =
      ((I.C + y0 : Nat) : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) := by
    rw [← Rat.add_mul, ← Rat.natCast_add]
  have h3uy : (3 * ((I.u + y0 : Nat) : Rat)) / 28 = (3 * (I.u : Rat)) / 28 + (3 : Rat) / 28 * (y0 : Rat) := by
    rw [Rat.natCast_add, Rat.mul_add, rat_add_div]
    congr 1; rw [Rat.div_def, Rat.div_def, rat_mul_right_comm]
  refine ⟨I_ded, y0, hIded_le_aC, ?_, hCy_le, ?_⟩
  · rcases hIded_cases with rfl | ⟨h1, h2, h3⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, h2, by have := I.dOff_add_a; omega, h3⟩
  · have hpref_q : (2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat)) +
        I.beta * (I.q : Rat) ≤
        finSum (fun k : Fin I.dOff => (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; have := I.t_le_n; omega⟩ : Rat)) +
        (I.q : Rat) / 2 := by
      have hbq_eq : I.beta * (I.q : Rat) = (I.q : Rat) / 2 - (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat) := by
        unfold beta; rw [rat_sub_mul]; congr 1
        · rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        · rw [Rat.div_def, Rat.div_def, rat_mul_right_comm]
      by_cases hI0 : I_ded = 0
      · simp only [hI0, ↓reduceIte] at hIded_bound
        rw [hI0]; change (2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * ((0 : Nat) : Rat)) / _) + _ ≤ _
        have h0 : ((0 : Nat) : Rat) = 0 := rfl
        rw [h0, Rat.mul_zero, Rat.div_def, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, hbq_eq]
        have hre : 2 * (I.dOff : Rat) + ((I.q : Rat) / 2 - (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)) =
            (2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)) + (I.q : Rat) / 2 := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
        rw [hre]; exact (Rat.add_le_add_right (c := (I.q : Rat) / 2)).mpr hIded_bound
      · simp only [hI0, ↓reduceIte] at hIded_bound
        have hbq_le : I.beta * (I.q : Rat) ≤ (I.q : Rat) / 2 := by
          rw [hbq_eq, Rat.sub_eq_add_neg]
          have hnn : (0 : Rat) ≤ (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat) :=
            rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg) hDpos
          have hneg : -((2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)) ≤ 0 := by
            have := (Rat.add_le_add_right (c := -((2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)))).mpr hnn
            rwa [Rat.zero_add, Rat.add_neg_cancel] at this
          have hle := (Rat.add_le_add_left (c := (I.q : Rat) / 2)).mpr hneg
          rwa [Rat.add_zero] at hle
        exact rat_add_le_add hIded_bound hbq_le
    have hchain2 := Rat.le_trans
      (rat_add_le_add (Rat.le_refl (a := finSum (fun k : Fin I.dOff =>
          (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; have := I.t_le_n; omega⟩ : Rat)) +
          ((I.a : Rat) + finSum (fun i : Fin I.a =>
            ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)))))
        hchain1)
      hbudget
    have htot_le :
        2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3 +
        finSum (fun i : Fin (I.a + I.C) =>
          ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
            (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
        I.beta * (I.q : Rat) + (y0 : Rat) * ((1 : Rat) / 3) + ((z_ext - y0 : Nat) : Rat) * extra_gain -
        ((I.C + y0 : Nat) : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) ≤
        2 * (I.r : Rat) := by
      have hre : 2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3 +
          finSum (fun i : Fin (I.a + I.C) =>
            ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
              (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
          I.beta * (I.q : Rat) + (y0 : Rat) * ((1 : Rat) / 3) + ((z_ext - y0 : Nat) : Rat) * extra_gain -
          ((I.C + y0 : Nat) : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) =
          ((2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat)) + I.beta * (I.q : Rat)) +
          (((I.a : Rat) + finSum (fun i : Fin I.a => ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat))) +
          ((2 * (I.t : Rat)) / 3 +
            (((I.C : Rat) / 3 + finSum (fun j : Fin I.C => ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat)) -
              (I.C : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)))) +
              (y0 : Rat) * ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) +
              ((z_ext - y0 : Nat) : Rat) * extra_gain))) := by
        rw [← hCy_err, rat_mul_sub (y0 : Rat)]
        have hcan : (-(2 * (I.dOff : Rat) * (I_ded : Rat) / ((I.D + I_ded : Nat) : Rat))) +
            (finSum (fun i : Fin I.a => ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)) +
             finSum (fun j : Fin I.C => ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat))) =
            finSum (fun i : Fin (I.a + I.C) =>
              ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
                (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) := by
          rw [← hS_split, ← hsub_sum, Rat.add_comm (finSum _), ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
        rw [← hcan]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        ac_rfl
      rw [hre]
      have hadd_pq := (Rat.add_le_add_right (c :=
        ((I.a : Rat) + finSum (fun i : Fin I.a => ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat))) +
        ((2 * (I.t : Rat)) / 3 +
          (((I.C : Rat) / 3 + finSum (fun j : Fin I.C => ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat)) -
            (I.C : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)))) +
            (y0 : Rat) * ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) +
            ((z_ext - y0 : Nat) : Rat) * extra_gain)))).mpr hpref_q
      have hre2 : (finSum (fun k : Fin I.dOff =>
            (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; have := I.t_le_n; omega⟩ : Rat)) + (I.q : Rat) / 2) +
          (((I.a : Rat) + finSum (fun i : Fin I.a => ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat))) +
          ((2 * (I.t : Rat)) / 3 +
            (((I.C : Rat) / 3 + finSum (fun j : Fin I.C => ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat)) -
              (I.C : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)))) +
              (y0 : Rat) * ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) +
              ((z_ext - y0 : Nat) : Rat) * extra_gain))) =
          (finSum (fun k : Fin I.dOff =>
            (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; have := I.t_le_n; omega⟩ : Rat)) +
            ((I.a : Rat) + finSum (fun i : Fin I.a => ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)))) +
          (((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2) +
            (((I.C : Rat) / 3 + finSum (fun j : Fin I.C => ((I.D - I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.a + j.val, by omega⟩ ha : Nat) : Rat)) -
              (I.C : Rat) * (((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat)))) +
              (y0 : Rat) * ((1 : Rat) / 3 - ((I.u + y0 : Nat) : Rat) / (2 * (I.D : Rat))) +
              ((z_ext - y0 : Nat) : Rat) * extra_gain)) := by ac_rfl
      exact Rat.le_trans hadd_pq (by rw [hre2]; exact hchain2)
    have htot_le2 := Rat.le_trans (rat_sub_le_sub_left herr_bound _) htot_le
    rw [h3uy] at htot_le2
    have h2r_eq : 2 * (I.r : Rat) = (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3) +
        (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 := by
      have hda : (I.r : Rat) = (I.dOff : Rat) + (I.a : Rat) := by rw [← Rat.natCast_add, I.dOff_add_a]
      rw [hda, Rat.mul_add, rat_two_mul (I.a : Rat)]
      have h3a : (I.a : Rat) = (3 * (I.a : Rat)) / 3 := by
        symm; exact rat_div_eq_of_eq_mul (by decide) (by rw [Rat.mul_comm])
      have hsplit : (3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 =
          (3 * (I.a : Rat)) / 3 - (2 * (I.t : Rat)) / 3 - (I.C : Rat) / 3 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_add_div, rat_add_div,
            ← rat_neg_div, ← rat_neg_div, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
      rw [hsplit, ← h3a, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      calc 2 * (I.dOff : Rat) + ((I.a : Rat) + (I.a : Rat))
          = (2 * (I.dOff : Rat) + (I.a : Rat) + (I.a : Rat)) + ((2 * (I.t : Rat)) / 3 + -((2 * (I.t : Rat)) / 3)) +
            ((I.C : Rat) / 3 + -((I.C : Rat) / 3)) := by
            rw [Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero, Rat.add_assoc]
        _ = (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3) +
            ((I.a : Rat) + -((2 * (I.t : Rat)) / 3) + -((I.C : Rat) / 3)) := by ac_rfl
    have hfinal := (Rat.add_le_add_right (c := (3 * (I.u : Rat)) / 28)).mpr htot_le2
    rw [h2r_eq] at hfinal
    have hcancel : (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3) +
        (finSum (fun i : Fin (I.a + I.C) =>
          ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
            (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
          I.beta * (I.q : Rat) + ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
          ((z_ext - y0 : Nat) : Rat) * extra_gain) ≤
        (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3) +
        ((3 * (I.a : Rat) - 2 * (I.t : Rat) - (I.C : Rat)) / 3 + (3 * (I.u : Rat)) / 28) := by
      have hl : (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3) +
          (finSum (fun i : Fin (I.a + I.C) =>
            ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
              (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
            I.beta * (I.q : Rat) + ((1 : Rat) / 3 - (3 : Rat) / 28) * (y0 : Rat) +
            ((z_ext - y0 : Nat) : Rat) * extra_gain) =
          2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3 +
          finSum (fun i : Fin (I.a + I.C) =>
            ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
              (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
          I.beta * (I.q : Rat) + (y0 : Rat) * ((1 : Rat) / 3) + ((z_ext - y0 : Nat) : Rat) * extra_gain -
          ((3 * (I.u : Rat)) / 28 + (3 : Rat) / 28 * (y0 : Rat)) + (3 * (I.u : Rat)) / 28 := by
        rw [rat_sub_mul, Rat.mul_comm ((1 : Rat) / 3) (y0 : Rat),
            Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
        calc (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3) +
              (finSum (fun i : Fin (I.a + I.C) =>
                ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
                  (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
                I.beta * (I.q : Rat) + ((y0 : Rat) * ((1 : Rat) / 3) + -((3 : Rat) / 28 * (y0 : Rat))) +
                ((z_ext - y0 : Nat) : Rat) * extra_gain)
            = (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3) +
              finSum (fun i : Fin (I.a + I.C) =>
                ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
                  (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
              I.beta * (I.q : Rat) + (y0 : Rat) * ((1 : Rat) / 3) + ((z_ext - y0 : Nat) : Rat) * extra_gain +
              (-((3 : Rat) / 28 * (y0 : Rat))) + (-((3 * (I.u : Rat)) / 28) + (3 * (I.u : Rat)) / 28) := by
              rw [Rat.neg_add_cancel, Rat.add_zero]; ac_rfl
          _ = 2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3 +
              finSum (fun i : Fin (I.a + I.C) =>
                ((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat) -
                  (if i.val < I_ded then (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) else 0)) +
              I.beta * (I.q : Rat) + (y0 : Rat) * ((1 : Rat) / 3) + ((z_ext - y0 : Nat) : Rat) * extra_gain +
              (-((3 * (I.u : Rat)) / 28) + -((3 : Rat) / 28 * (y0 : Rat))) + (3 * (I.u : Rat)) / 28 := by ac_rfl
      rw [hl]
      exact Rat.le_trans hfinal (by rw [Rat.add_assoc]; exact Rat.le_refl)
    exact (Rat.add_le_add_left (c := 2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 + (I.C : Rat) / 3)).mp hcancel

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
