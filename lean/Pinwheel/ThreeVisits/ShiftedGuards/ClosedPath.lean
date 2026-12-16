import Pinwheel.ThreeVisits.OuterPressure.Defs
import Pinwheel.ThreeVisits.MixedPaths.Defs

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Closed-path lower bound (`shifted_guards.md`, lines 410–437)

Defines the path cost function `pathF x = x / (2 - x)`, the pair-chain monotonicity
predicate `PairChain`, and proves the closed-path lower bound `closed_path_charge_ge`.
-/

/-! ## Elementary `Rat` helpers -/

private theorem rat_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem rat_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_sub_pos_of_lt {a b : Rat} (h : a < b) : 0 < b - a := by
  have h1 := rat_sub_lt_sub_right h a
  rwa [Rat.sub_eq_add_neg, Rat.add_neg_cancel] at h1

private theorem rat_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := rat_sub_le_sub_right h a
  rwa [Rat.sub_eq_add_neg, Rat.add_neg_cancel] at h1

private theorem rat_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := (Rat.add_le_add_right (c := a)).mpr h
  rw [Rat.zero_add, rat_sub_add_cancel] at h1
  exact h1

private theorem rat_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - c ≤ b := by
  have h1 := rat_sub_le_sub_right h c
  rwa [rat_add_sub_cancel] at h1

private theorem rat_sub_lt_of_lt_add {a b c : Rat} (h : a < b + c) : a - c < b := by
  have h1 := rat_sub_lt_sub_right h c
  rwa [rat_add_sub_cancel] at h1

private theorem rat_sub_div (a b c : Rat) : (a - b) / c = a / c - b / c := by
  rw [Rat.sub_eq_add_neg, rat_add_div, ← rat_neg_div, ← Rat.sub_eq_add_neg]

private theorem rat_div_div {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.mp h with rfl | rfl <;> contradiction
  apply (rat_div_eq_of_eq_mul hbc ?_).symm
  rw [Rat.mul_comm b c, ← Rat.mul_assoc, rat_div_mul_cancel hc, rat_div_mul_cancel hb]

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by
      have h1 := rat_sub_nonneg_of_le hx
      rwa [Rat.sub_eq_add_neg, Rat.zero_add] at h1
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul
    exact hmul

private theorem rat_sq_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Rat.le_trans ha hab
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hab ha)
    (Rat.mul_le_mul_of_nonneg_right hab hb)

private theorem rat_nat_mul {a b c : Nat} (h : a * b = c) :
    (a : Rat) * (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_mul, h]

private theorem rat_nat_add {a b c : Nat} (h : a + b = c) :
    (a : Rat) + (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_add, h]

private theorem rat_frac_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (0 : Rat) < (a : Rat) / (b : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_pos (rat_natCast_pos ha) (Rat.inv_pos.mpr (rat_natCast_pos hb))

private theorem rat_frac_nonneg {a b : Nat} (hb : 0 < b) :
    (0 : Rat) ≤ (a : Rat) / (b : Rat) :=
  rat_div_nonneg Rat.natCast_nonneg (rat_natCast_pos hb)

private theorem rat_frac_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  rw [rat_div_le_iff (rat_natCast_pos hb), Rat.mul_comm ((c : Rat) / (d : Rat)),
      rat_mul_div_assoc, rat_le_div_iff (rat_natCast_pos hd), Rat.mul_comm (b : Rat) (c : Rat),
      ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact rat_natCast_le h

private theorem rat_frac_lt_nat {a b c : Nat} (hb : 0 < b) (h : a < c * b) :
    (a : Rat) / (b : Rat) < (c : Rat) := by
  have hb_pos : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have h1 : (a : Rat) < (c : Rat) * (b : Rat) := by
    rw [← Rat.natCast_mul]; exact rat_natCast_lt h
  have hm := Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr hb_pos)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hb_pos), Rat.mul_one,
      ← Rat.div_def] at hm
  exact hm

private theorem rat_nat_le_frac {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b) :
    (a : Rat) ≤ (b : Rat) / (c : Rat) := by
  rw [rat_le_div_iff (rat_natCast_pos hc), ← Rat.natCast_mul]
  exact rat_natCast_le h

private theorem rat_div_add_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.mp h with rfl | rfl <;> contradiction
  symm
  apply rat_div_eq_of_eq_mul hbd
  rw [Rat.add_mul]
  have h1 : a / b * (b * d) = a * d := by
    rw [← Rat.mul_assoc, rat_div_mul_cancel hb]
  have h2 : c / d * (b * d) = c * b := by
    rw [Rat.mul_comm b d, ← Rat.mul_assoc, rat_div_mul_cancel hd]
  rw [h1, h2]

private theorem rat_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.mp h with rfl | rfl <;> contradiction
  symm
  apply rat_div_eq_of_eq_mul hbd
  rw [Rat.mul_assoc, ← Rat.mul_assoc (c / d) b d, Rat.mul_comm (c / d) b,
      ← Rat.mul_assoc, ← Rat.mul_assoc (a / b) b (c / d),
      rat_div_mul_cancel hb, Rat.mul_assoc, rat_div_mul_cancel hd]

private theorem rat_nat_sub_frac {n a b : Nat} (hb : 0 < b) (h : a ≤ n * b) :
    (n : Rat) - (a : Rat) / (b : Rat) = ((n * b - a : Nat) : Rat) / (b : Rat) := by
  have hb_ne : (b : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hb)
  symm
  apply rat_div_eq_of_eq_mul hb_ne
  rw [rat_sub_mul, rat_div_mul_cancel hb_ne]
  have hsub : ((n * b - a : Nat) : Rat) + (a : Rat) = (n : Rat) * (b : Rat) := by
    rw [← Rat.natCast_add, Nat.sub_add_cancel h, Rat.natCast_mul]
  rw [← hsub, rat_add_sub_cancel]

/-! ## Path cost function `pathF` -/

/-- Path cost function `f(x) = x / (2 - x)`. -/
def pathF (x : Rat) : Rat := x / (2 - x)

theorem pathF_nonneg {x : Rat} (h0 : 0 ≤ x) (h2 : x < 2) : 0 ≤ pathF x :=
  rat_div_nonneg h0 (rat_sub_pos_of_lt h2)

theorem pathF_mono {x y : Rat} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y < 2) : pathF x ≤ pathF y := by
  have hx2 : 0 < 2 - x := rat_sub_pos_of_lt (rat_lt_of_le_of_lt hxy hy)
  have hy2 : 0 < 2 - y := rat_sub_pos_of_lt hy
  have hy0 : 0 ≤ y := Rat.le_trans h0 hxy
  have hden : 2 - y ≤ 2 - x := rat_sub_le_sub_left hxy 2
  exact Rat.le_trans (rat_div_le_div_of_le_left hx2 hxy)
    (rat_div_le_div_of_le_right hy0 hy2 hden)

/-- On `[0, 1/2]`, `f'(x) ≤ 1`, i.e., `pathF y - pathF x ≤ y - x` for `0 ≤ x ≤ y ≤ 1/2`. -/
theorem pathF_lipschitz_half {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ (1 : Rat) / 2) :
    pathF y - pathF x ≤ y - x := by
  have _ : 0 ≤ x := hx
  have hx_half : x ≤ (1 : Rat) / 2 := Rat.le_trans hxy hy
  have h32_eq : (2 : Rat) - (1 : Rat) / 2 = (3 : Rat) / 2 := by
    exact rat_nat_sub_frac (n := 2) (a := 1) (b := 2) (by decide) (by decide)
  have h2y_ge : (3 : Rat) / 2 ≤ 2 - y := by
    have h1 := rat_sub_le_sub_left hy 2
    rwa [h32_eq] at h1
  have h2x_ge : (3 : Rat) / 2 ≤ 2 - x := by
    have h1 := rat_sub_le_sub_left hx_half 2
    rwa [h32_eq] at h1
  have h32_pos : (0 : Rat) < (3 : Rat) / 2 := rat_frac_pos (by decide) (by decide)
  have h2y_pos : 0 < 2 - y := rat_lt_of_lt_of_le h32_pos h2y_ge
  have h2x_pos : 0 < 2 - x := rat_lt_of_lt_of_le h32_pos h2x_ge
  have hprod_pos : 0 < (2 - y) * (2 - x) := Rat.mul_pos h2y_pos h2x_pos
  have hprod_ge : (2 : Rat) ≤ (2 - y) * (2 - x) := by
    have h1 : (3 : Rat) / 2 * ((3 : Rat) / 2) ≤ (2 - y) * (2 - x) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2x_ge (Rat.le_of_lt h32_pos))
        (Rat.mul_le_mul_of_nonneg_right h2y_ge (Rat.le_of_lt h2x_pos))
    have h2 : (2 : Rat) ≤ (3 : Rat) / 2 * ((3 : Rat) / 2) := by
      have h9 : (3 : Rat) * 3 = 9 := rat_nat_mul (a := 3) (b := 3) (c := 9) rfl
      have h4 : (2 : Rat) * 2 = 4 := rat_nat_mul (a := 2) (b := 2) (c := 4) rfl
      rw [rat_div_mul_div (by decide) (by decide), h9, h4]
      exact rat_nat_le_frac (a := 2) (b := 9) (c := 4) (by decide) (by decide)
    exact Rat.le_trans h2 h1
  have h2y_ne : 2 - y ≠ 0 := rat_ne_zero_of_pos h2y_pos
  have h2x_ne : 2 - x ≠ 0 := rat_ne_zero_of_pos h2x_pos
  have hlhs : (pathF y - pathF x) * ((2 - y) * (2 - x)) = 2 * (y - x) := by
    unfold pathF
    rw [rat_sub_mul]
    have ht1 : y / (2 - y) * ((2 - y) * (2 - x)) = y * (2 - x) := by
      rw [← Rat.mul_assoc, rat_div_mul_cancel h2y_ne]
    have ht2 : x / (2 - x) * ((2 - y) * (2 - x)) = x * (2 - y) := by
      rw [Rat.mul_comm (2 - y) (2 - x), ← Rat.mul_assoc, rat_div_mul_cancel h2x_ne]
    rw [ht1, ht2, rat_mul_sub, rat_mul_sub, rat_mul_sub]
    rw [Rat.mul_comm y 2, Rat.mul_comm x 2, Rat.mul_comm x y]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    rw [Rat.neg_add, Rat.neg_neg]
    rw [Rat.add_assoc (2 * y), ← Rat.add_assoc (-(y * x)) (-(2 * x)),
        Rat.add_comm (-(y * x)) (-(2 * x)), Rat.add_assoc (-(2 * x)),
        Rat.neg_add_cancel, Rat.add_zero]
  have hdiff_nn : 0 ≤ y - x := rat_sub_nonneg_of_le hxy
  have hmul : (pathF y - pathF x) * ((2 - y) * (2 - x)) ≤ (y - x) * ((2 - y) * (2 - x)) := by
    rw [hlhs, Rat.mul_comm 2 (y - x)]
    exact Rat.mul_le_mul_of_nonneg_left hprod_ge hdiff_nn
  exact rat_le_of_mul_le_mul_right hprod_pos hmul

/-- `pathF (1 / 2) = 1 / 3`. -/
theorem pathF_half : pathF ((1 : Rat) / 2) = (1 : Rat) / 3 := by
  unfold pathF
  have h32 : (2 : Rat) - (1 : Rat) / 2 = (3 : Rat) / 2 :=
    rat_nat_sub_frac (n := 2) (a := 1) (b := 2) (by decide) (by decide)
  rw [h32]
  have h32_ne : (3 : Rat) / 2 ≠ 0 := rat_ne_zero_of_pos (rat_frac_pos (by decide) (by decide))
  apply rat_div_eq_of_eq_mul h32_ne
  have h13 : (1 : Rat) * 3 = 3 := rat_nat_mul (a := 1) (b := 3) (c := 3) rfl
  have h32' : (3 : Rat) * 2 = 6 := rat_nat_mul (a := 3) (b := 2) (c := 6) rfl
  rw [rat_div_mul_div (by decide) (by decide), h13, h32']
  apply (rat_div_eq_of_eq_mul (by decide : (6 : Rat) ≠ 0) ?_).symm
  exact (rat_nat_div_mul (a := 1) (b := 2) (c := 6) (d := 3) (by decide) (by decide)).symm

/-- Helper: `x / 2 + x * x / 4 ≤ pathF x` for `0 ≤ x < 2`. -/
theorem pathF_ge_quad {x : Rat} (h0 : 0 ≤ x) (h2 : x < 2) :
    x / 2 + x * x / 4 ≤ pathF x := by
  have h2x_pos : 0 < 2 - x := rat_sub_pos_of_lt h2
  have hc_pos : 0 < 4 * (2 - x) := Rat.mul_pos (by decide) h2x_pos
  have h2x_ne : 2 - x ≠ 0 := rat_ne_zero_of_pos h2x_pos
  have h4_ne : (4 : Rat) ≠ 0 := by decide
  have h2_ne : (2 : Rat) ≠ 0 := by decide
  have hlhs : (x / 2 + x * x / 4) * (4 * (2 - x)) = 4 * x - x * x * x := by
    rw [Rat.add_mul, ← Rat.mul_assoc (x / 2) 4, ← Rat.mul_assoc (x * x / 4) 4]
    have hx2 : x / 2 * 4 = 2 * x := by
      have h42 : (4 : Rat) = (2 : Rat) * (2 : Rat) := (rat_nat_mul (a := 2) (b := 2) (c := 4) rfl).symm
      rw [h42, ← Rat.mul_assoc, rat_div_mul_cancel h2_ne, Rat.mul_comm]
    rw [hx2, rat_div_mul_cancel h4_ne, rat_mul_sub, rat_mul_sub]
    have h22 : 2 * x * 2 = 4 * x := by
      have h22' : (2 : Rat) * 2 = 4 := rat_nat_mul (a := 2) (b := 2) (c := 4) rfl
      rw [Rat.mul_comm (2 * x) 2, ← Rat.mul_assoc, h22']
    have h2x2 : 2 * x * x = x * x * 2 := by
      rw [Rat.mul_assoc, Rat.mul_comm 2 (x * x)]
    rw [h22, h2x2, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    rw [Rat.add_assoc (4 * x), ← Rat.add_assoc (-(x * x * 2)), Rat.neg_add_cancel, Rat.zero_add]
  have hrhs : pathF x * (4 * (2 - x)) = 4 * x := by
    unfold pathF
    rw [Rat.mul_comm 4 (2 - x), ← Rat.mul_assoc, rat_div_mul_cancel h2x_ne, Rat.mul_comm]
  have hcube_nn : 0 ≤ x * x * x := Rat.mul_nonneg (Rat.mul_nonneg h0 h0) h0
  have hle : 4 * x - x * x * x ≤ 4 * x := by
    have h1 := rat_sub_le_sub_left hcube_nn (4 * x)
    have h2 : 4 * x - 0 = 4 * x := by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
    rwa [h2] at h1
  exact rat_le_of_mul_le_mul_right hc_pos (by rw [hlhs, hrhs]; exact hle)

/-- Helper: `x / 2 ≤ pathF x` for `0 ≤ x < 2`. -/
theorem pathF_ge_half {x : Rat} (h0 : 0 ≤ x) (h2 : x < 2) :
    x / 2 ≤ pathF x := by
  have hsq : 0 ≤ x * x / 4 := rat_div_nonneg (Rat.mul_nonneg h0 h0) (by decide)
  have h1 : x / 2 ≤ x / 2 + x * x / 4 := by
    have h := (Rat.add_le_add_left (c := x / 2)).mpr hsq
    rwa [Rat.add_zero] at h
  exact Rat.le_trans h1 (pathF_ge_quad h0 h2)

/-! ## `ratListSum` and `PairChain` -/

/-- Sum of `Rat` list. -/
def ratListSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + ratListSum xs

/-- Monotonicity predicate for a list of `(a_i, b_i)` pairs bounded above by `top` and below by `bot`:
`top ≥ a_0 ≥ b_0 ≥ a_1 ≥ b_1 ≥ ... ≥ bot`. -/
def PairChain (top bot : Rat) : List (Rat × Rat) → Prop
  | [] => bot ≤ top
  | (a, b) :: rest => a ≤ top ∧ b ≤ a ∧ PairChain b bot rest

private theorem pairChain_weaken_top {top top' bot : Rat} {pairs : List (Rat × Rat)}
    (hle : top ≤ top') (h : PairChain top bot pairs) : PairChain top' bot pairs := by
  cases pairs with
  | nil => exact Rat.le_trans h hle
  | cons p rest => exact ⟨Rat.le_trans h.1 hle, h.2.1, h.2.2⟩

private theorem pairChain_bot_le_top {top bot : Rat} {pairs : List (Rat × Rat)}
    (h : PairChain top bot pairs) : bot ≤ top := by
  induction pairs generalizing top with
  | nil => exact h
  | cons p rest ih =>
    exact Rat.le_trans (ih h.2.2) (Rat.le_trans h.2.1 h.1)

private theorem pairChain_bounds {top bot : Rat} {pairs : List (Rat × Rat)}
    (h : PairChain top bot pairs) :
    ∀ p ∈ pairs, bot ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ top := by
  induction pairs generalizing top with
  | nil => intro p hp; cases hp
  | cons hd rest ih =>
    intro p hp
    cases hp with
    | head =>
      exact ⟨pairChain_bot_le_top h.2.2, h.2.1, h.1⟩
    | tail _ hmem =>
      have ⟨h1, h2, h3⟩ := ih h.2.2 p hmem
      exact ⟨h1, h2, Rat.le_trans h3 (Rat.le_trans h.2.1 h.1)⟩

private theorem pairChain_tail_fst_add_bot_le_snd
    {top bot a1 b1 : Rat} {rest : List (Rat × Rat)}
    (h : PairChain top bot ((a1, b1) :: rest)) :
    ratListSum (rest.map Prod.fst) + bot ≤ ratListSum (((a1, b1) :: rest).map Prod.snd) := by
  induction rest generalizing top a1 b1 with
  | nil =>
    simp only [List.map_nil, List.map_cons, ratListSum, Rat.zero_add, Rat.add_zero]
    exact h.2.2
  | cons hd tl ih =>
    rcases hd with ⟨a2, b2⟩
    have hrest : PairChain b1 bot ((a2, b2) :: tl) := h.2.2
    have hih := ih hrest
    simp only [List.map_cons, ratListSum] at hih ⊢
    rw [Rat.add_assoc a2]
    exact rat_add_le_add hrest.1 hih

private theorem ratListSum_nonneg {xs : List Rat} (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ ratListSum xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [ratListSum]
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    have hadd := rat_add_le_add hx hxs
    rwa [Rat.add_zero] at hadd

private theorem ratListSum_map_le {α : Type} {xs : List α} {f g : α → Rat}
    (h : ∀ x ∈ xs, f x ≤ g x) :
    ratListSum (xs.map f) ≤ ratListSum (xs.map g) := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, ratListSum]
    exact rat_add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

private theorem ratListSum_map_add {α : Type} (xs : List α) (f g : α → Rat) :
    ratListSum (xs.map (fun x => f x + g x)) = ratListSum (xs.map f) + ratListSum (xs.map g) := by
  induction xs with
  | nil => simp [ratListSum, Rat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, ratListSum, ih]
    rw [Rat.add_assoc (f x), ← Rat.add_assoc (g x), Rat.add_comm (g x) (ratListSum (xs.map f)),
        Rat.add_assoc (ratListSum (xs.map f)), ← Rat.add_assoc (f x)]

private theorem ratListSum_map_div_two {α : Type} (xs : List α) (f : α → Rat) :
    ratListSum (xs.map (fun x => f x / 2)) = ratListSum (xs.map f) / 2 := by
  induction xs with
  | nil =>
    simp only [List.map_nil, ratListSum]
    rw [Rat.div_def, Rat.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, ratListSum, ih, rat_add_div]

private theorem pairChain_charge_nonneg {top bot : Rat} {pairs : List (Rat × Rat)}
    (hbot : 0 ≤ bot) (htop : top < 2) (hchain : PairChain top bot pairs) :
    0 ≤ ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) := by
  apply ratListSum_nonneg
  intro y hy
  rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
  have ⟨hb, hba, ha⟩ := pairChain_bounds hchain p hp
  have hp2_nn : 0 ≤ p.2 := Rat.le_trans hbot hb
  have hp1_nn : 0 ≤ p.1 := Rat.le_trans hp2_nn hba
  have hp1_lt : p.1 < 2 := rat_lt_of_le_of_lt ha htop
  have hp2_lt : p.2 < 2 := rat_lt_of_le_of_lt hba hp1_lt
  have hadd := rat_add_le_add (pathF_nonneg hp1_nn hp1_lt) (pathF_nonneg hp2_nn hp2_lt)
  rwa [Rat.add_zero] at hadd

private theorem pairChain_charge_ge_half_sum {top bot : Rat} {pairs : List (Rat × Rat)}
    (hbot : 0 ≤ bot) (htop : top < 2) (hchain : PairChain top bot pairs) :
    (ratListSum (pairs.map Prod.fst) + ratListSum (pairs.map Prod.snd)) / 2 ≤
      ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) := by
  rw [rat_add_div, ← ratListSum_map_div_two, ← ratListSum_map_div_two, ← ratListSum_map_add]
  apply ratListSum_map_le
  intro p hp
  have ⟨hb, hba, ha⟩ := pairChain_bounds hchain p hp
  have hp2_nn : 0 ≤ p.2 := Rat.le_trans hbot hb
  have hp1_nn : 0 ≤ p.1 := Rat.le_trans hp2_nn hba
  have hp1_lt : p.1 < 2 := rat_lt_of_le_of_lt ha htop
  have hp2_lt : p.2 < 2 := rat_lt_of_le_of_lt hba hp1_lt
  exact rat_add_le_add (pathF_ge_half hp1_nn hp1_lt) (pathF_ge_half hp2_nn hp2_lt)

/-! ## Closed-path branch helpers -/

/-- Algebraic identity for the tangent line at `x0 = 5 / 24`. -/
private theorem tangent_5_24_identity (x : Rat) :
    1849 * x - (1152 * x - 25) * (2 - x) = 2 * ((24 * x - 5) * (24 * x - 5)) := by
  have hL : (1152 * x - 25) * (2 - x) = 2329 * x - 1152 * (x * x) - 50 := by
    rw [rat_sub_mul, rat_mul_sub, rat_mul_sub]
    have h1 : 1152 * x * 2 = 2304 * x := by
      have hc : (2 : Rat) * 1152 = 2304 := rat_nat_mul (a := 2) (b := 1152) (c := 2304) rfl
      rw [Rat.mul_comm (1152 * x) 2, ← Rat.mul_assoc, hc]
    have h2 : 1152 * x * x = 1152 * (x * x) := Rat.mul_assoc 1152 x x
    have h3 : (25 : Rat) * 2 = 50 := rat_nat_mul (a := 25) (b := 2) (c := 50) rfl
    rw [h1, h2, h3]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    have hsum : 2304 * x + 25 * x = 2329 * x := by
      have hc : (2304 : Rat) + 25 = 2329 := rat_nat_add (a := 2304) (b := 25) (c := 2329) rfl
      rw [← Rat.add_mul, hc]
    rw [Rat.add_assoc (2304 * x), Rat.add_comm (-(1152 * (x * x))) (-(50 : Rat) + 25 * x),
        Rat.add_comm (-(50 : Rat)) (25 * x), Rat.add_assoc (25 * x),
        ← Rat.add_assoc (2304 * x), hsum, Rat.add_comm (-(50 : Rat)) (-(1152 * (x * x))),
        ← Rat.add_assoc]
  have hR : 2 * ((24 * x - 5) * (24 * x - 5)) = 1152 * (x * x) - 480 * x + 50 := by
    have hsq : (24 * x - 5) * (24 * x - 5) = 576 * (x * x) - 240 * x + 25 := by
      rw [rat_sub_mul, rat_mul_sub, rat_mul_sub]
      have h1 : 24 * x * (24 * x) = 576 * (x * x) := by
        have hc : (24 : Rat) * 24 = 576 := rat_nat_mul (a := 24) (b := 24) (c := 576) rfl
        rw [rat_mul_right_comm, ← Rat.mul_assoc 24 24, Rat.mul_assoc (24 * 24) x x, hc]
      have h2 : 24 * x * 5 = 120 * x := by
        have hc : (5 : Rat) * 24 = 120 := rat_nat_mul (a := 5) (b := 24) (c := 120) rfl
        rw [Rat.mul_comm (24 * x) 5, ← Rat.mul_assoc, hc]
      have h3 : 5 * (24 * x) = 120 * x := by
        have hc : (5 : Rat) * 24 = 120 := rat_nat_mul (a := 5) (b := 24) (c := 120) rfl
        rw [← Rat.mul_assoc, hc]
      have h4 : (5 : Rat) * 5 = 25 := rat_nat_mul (a := 5) (b := 5) (c := 25) rfl
      rw [h1, h2, h3, h4]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.neg_add, Rat.neg_neg]
      have h240 : -(120 * x) + -(120 * x) = -(240 * x) := by
        have hc : (120 : Rat) + 120 = 240 := rat_nat_add (a := 120) (b := 120) (c := 240) rfl
        rw [← Rat.neg_add, ← Rat.add_mul, hc]
      rw [Rat.add_assoc (576 * (x * x)), ← Rat.add_assoc (-(120 * x)) (-(120 * x)), h240,
          ← Rat.add_assoc]
    rw [hsq, Rat.mul_add, rat_mul_sub]
    have ha : 2 * (576 * (x * x)) = 1152 * (x * x) := by
      have hc : (2 : Rat) * 576 = 1152 := rat_nat_mul (a := 2) (b := 576) (c := 1152) rfl
      rw [← Rat.mul_assoc, hc]
    have hb : 2 * (240 * x) = 480 * x := by
      have hc : (2 : Rat) * 240 = 480 := rat_nat_mul (a := 2) (b := 240) (c := 480) rfl
      rw [← Rat.mul_assoc, hc]
    have hc : (2 : Rat) * 25 = 50 := rat_nat_mul (a := 2) (b := 25) (c := 50) rfl
    rw [ha, hb, hc]
  rw [hL, hR]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg]
  have hx : 1849 * x + -(2329 * x) = -(480 * x) := by
    have h2329 : (2329 : Rat) * x = 1849 * x + 480 * x := by
      have hc : (1849 : Rat) + 480 = 2329 := rat_nat_add (a := 1849) (b := 480) (c := 2329) rfl
      rw [← Rat.add_mul, hc]
    rw [h2329, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  rw [← Rat.add_assoc (1849 * x), ← Rat.add_assoc (1849 * x), hx,
      Rat.add_comm (-(480 * x)) (1152 * (x * x))]

/-- Tangent line lower bound for `pathF` at `x0 = 5 / 24`:
`(1152 * x - 25) / 1849 ≤ pathF x` for `x < 2`. -/
private theorem pathF_ge_tangent_5_24 {x : Rat} (h2 : x < 2) :
    (1152 * x - 25) / 1849 ≤ pathF x := by
  have h2x_pos : 0 < 2 - x := rat_sub_pos_of_lt h2
  have hc_pos : 0 < 1849 * (2 - x) := Rat.mul_pos (by decide) h2x_pos
  have h1849_ne : (1849 : Rat) ≠ 0 := by decide
  have h2x_ne : 2 - x ≠ 0 := rat_ne_zero_of_pos h2x_pos
  have hlhs : (1152 * x - 25) / 1849 * (1849 * (2 - x)) = (1152 * x - 25) * (2 - x) := by
    rw [← Rat.mul_assoc, rat_div_mul_cancel h1849_ne]
  have hrhs : pathF x * (1849 * (2 - x)) = 1849 * x := by
    unfold pathF
    rw [Rat.mul_comm 1849 (2 - x), ← Rat.mul_assoc, rat_div_mul_cancel h2x_ne, Rat.mul_comm]
  have hsq_nn : 0 ≤ 2 * ((24 * x - 5) * (24 * x - 5)) :=
    Rat.mul_nonneg (by decide) (rat_sq_nonneg (24 * x - 5))
  have hle : (1152 * x - 25) * (2 - x) ≤ 1849 * x :=
    rat_le_of_sub_nonneg (by rw [tangent_5_24_identity]; exact hsq_nn)
  exact rat_le_of_mul_le_mul_right hc_pos (by rw [hlhs, hrhs]; exact hle)

/-- Branch 1: single pair `[(a1, b1)]`. -/
private theorem closed_path_branch_one
    {l' aStar a1 b1 : Rat}
    (hl_half : l' ≤ (1 : Rat) / 2)
    (hchain : PairChain l' aStar [(a1, b1)])
    (hsum : (5 : Rat) / 8 < l' + ratListSum ([(a1, b1)].map Prod.fst) + aStar) :
    (1 : Rat) / 3 ≤ pathF l' + ratListSum ([(a1, b1)].map (fun p => pathF p.1 + pathF p.2)) := by
  have hl2 : l' < 2 := rat_lt_of_le_of_lt hl_half (rat_frac_lt_nat (a := 1) (b := 2) (c := 2) (by decide) (by decide))
  have ha1_le : a1 ≤ l' := hchain.1
  have hb1_le : b1 ≤ a1 := hchain.2.1
  have haStar_le : aStar ≤ b1 := hchain.2.2
  have ha1_lt : a1 < 2 := rat_lt_of_le_of_lt ha1_le hl2
  have hb1_lt : b1 < 2 := rat_lt_of_le_of_lt hb1_le ha1_lt
  have hsum' : (5 : Rat) / 8 ≤ l' + a1 + b1 := by
    simp only [List.map_cons, List.map_nil, ratListSum, Rat.add_zero] at hsum
    exact Rat.le_trans (Rat.le_of_lt hsum) ((Rat.add_le_add_left (c := l' + a1)).mpr haStar_le)
  have ht_l := pathF_ge_tangent_5_24 hl2
  have ht_a := pathF_ge_tangent_5_24 ha1_lt
  have ht_b := pathF_ge_tangent_5_24 hb1_lt
  simp only [List.map_cons, List.map_nil, ratListSum, Rat.add_zero]
  have hsum_t : (1152 * l' - 25) / 1849 + ((1152 * a1 - 25) / 1849 + (1152 * b1 - 25) / 1849) ≤
      pathF l' + (pathF a1 + pathF b1) :=
    rat_add_le_add ht_l (rat_add_le_add ht_a ht_b)
  have hcomb : (1152 * l' - 25) / 1849 + ((1152 * a1 - 25) / 1849 + (1152 * b1 - 25) / 1849) =
      (1152 * (l' + a1 + b1) - 75) / 1849 := by
    rw [← rat_add_div, ← rat_add_div]
    congr 1
    rw [Rat.mul_add, Rat.mul_add]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    rw [Rat.add_assoc (1152 * a1), Rat.add_comm (-(25 : Rat)) (1152 * b1 + -(25 : Rat)),
        Rat.add_assoc (1152 * b1), ← Rat.add_assoc (1152 * a1)]
    rw [Rat.add_assoc (1152 * l'), Rat.add_comm (-(25 : Rat)) (1152 * a1 + 1152 * b1 + _),
        Rat.add_assoc (1152 * a1 + 1152 * b1), ← Rat.add_assoc (1152 * l'),
        ← Rat.add_assoc (1152 * l')]
    have h75 : -(25 : Rat) + -(25 : Rat) + -(25 : Rat) = -(75 : Rat) := by
      have h50 : (25 : Rat) + 25 = 50 := rat_nat_add (a := 25) (b := 25) (c := 50) rfl
      have h75' : (50 : Rat) + 25 = 75 := rat_nat_add (a := 50) (b := 25) (c := 75) rfl
      rw [← Rat.neg_add, ← Rat.neg_add, h50, h75']
    rw [h75]
  have hnum : (645 : Rat) ≤ 1152 * (l' + a1 + b1) - 75 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hsum' (by decide : (0 : Rat) ≤ 1152)
    have hsub := rat_sub_le_sub_right hm 75
    have h720 : (1152 : Rat) * ((5 : Rat) / 8) = (720 : Rat) := by
      rw [Rat.mul_comm]
      exact rat_nat_div_mul (a := 5) (b := 8) (c := 1152) (d := 720) (by decide) (by decide)
    have h645 : (720 : Rat) - 75 = (645 : Rat) := by
      have hadd : (645 : Rat) + 75 = 720 := rat_nat_add (a := 645) (b := 75) (c := 720) rfl
      rw [← hadd, rat_add_sub_cancel]
    rwa [h720, h645] at hsub
  have h13 : (1 : Rat) / 3 ≤ (645 : Rat) / 1849 :=
    rat_frac_le (a := 1) (b := 3) (c := 645) (d := 1849) (by decide) (by decide) (by decide)
  have hdiv : (645 : Rat) / 1849 ≤ (1152 * (l' + a1 + b1) - 75) / 1849 :=
    rat_div_le_div_of_le_left (by decide) hnum
  exact Rat.le_trans h13 (Rat.le_trans hdiv (by rw [← hcomb]; exact hsum_t))

/-- Branch 2: at least two pairs and `3 / 10 ≤ l'`. -/
private theorem closed_path_branch_ge_3_10
    {l' aStar a1 b1 a2 b2 : Rat} {rest : List (Rat × Rat)}
    (hl_ge : (3 : Rat) / 10 ≤ l') (hl_half : l' ≤ (1 : Rat) / 2)
    (haStar : 0 < aStar)
    (hchain : PairChain l' aStar ((a1, b1) :: (a2, b2) :: rest))
    (hsum : (5 : Rat) / 8 <
      l' + ratListSum (((a1, b1) :: (a2, b2) :: rest).map Prod.fst) + aStar) :
    (1 : Rat) / 3 ≤
      pathF l' +
        ratListSum (((a1, b1) :: (a2, b2) :: rest).map (fun p => pathF p.1 + pathF p.2)) := by
  let pairs := (a1, b1) :: (a2, b2) :: rest
  have h310_nn : (0 : Rat) ≤ (3 : Rat) / 10 := rat_frac_nonneg (a := 3) (b := 10) (by decide)
  have hl0 : 0 ≤ l' := Rat.le_trans h310_nn hl_ge
  have hl2 : l' < 2 := rat_lt_of_le_of_lt hl_half (rat_frac_lt_nat (a := 1) (b := 2) (c := 2) (by decide) (by decide))
  have htail_nn : 0 ≤ ratListSum (((a2, b2) :: rest).map Prod.fst) := by
    apply ratListSum_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have ⟨hb, hba, _⟩ := pairChain_bounds hchain.2.2 p hp
    exact Rat.le_trans (Rat.le_of_lt haStar) (Rat.le_trans hb hba)
  have hsnd_ge : aStar ≤ ratListSum (pairs.map Prod.snd) := by
    have ht := pairChain_tail_fst_add_bot_le_snd hchain
    have h0 := (Rat.add_le_add_right (c := aStar)).mpr htail_nn
    rw [Rat.zero_add] at h0
    exact Rat.le_trans h0 ht
  have htot_ge : (5 : Rat) / 8 - l' ≤
      ratListSum (pairs.map Prod.fst) + ratListSum (pairs.map Prod.snd) := by
    have h1 : (5 : Rat) / 8 - l' ≤ ratListSum (pairs.map Prod.fst) + aStar := by
      have hlt : (5 : Rat) / 8 < (ratListSum (pairs.map Prod.fst) + aStar) + l' := by
        rw [Rat.add_comm _ l', ← Rat.add_assoc]; exact hsum
      exact Rat.le_of_lt (rat_sub_lt_of_lt_add hlt)
    exact Rat.le_trans h1 ((Rat.add_le_add_left (c := ratListSum (pairs.map Prod.fst))).mpr hsnd_ge)
  have hpairs_ge : ((5 : Rat) / 8 - l') / 2 ≤
      ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) :=
    Rat.le_trans (rat_div_le_div_of_le_left (by decide) htot_ge)
      (pairChain_charge_ge_half_sum (Rat.le_of_lt haStar) hl2 hchain)
  have hsum_ge : l' / 2 + l' * l' / 4 + ((5 : Rat) / 8 - l') / 2 ≤
      pathF l' + ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) :=
    rat_add_le_add (pathF_ge_quad hl0 hl2) hpairs_ge
  have hcancel : l' / 2 + l' * l' / 4 + ((5 : Rat) / 8 - l') / 2 =
      (5 : Rat) / 16 + l' * l' / 4 := by
    have h82 : (8 : Rat) * 2 = 16 := rat_nat_mul (a := 8) (b := 2) (c := 16) rfl
    rw [rat_sub_div, rat_div_div (by decide) (by decide), h82]
    rw [Rat.sub_eq_add_neg, Rat.add_assoc (l' / 2), Rat.add_comm (l' * l' / 4),
        ← Rat.add_assoc (l' / 2), Rat.add_comm ((5 : Rat) / 16) (-(l' / 2)),
        ← Rat.add_assoc (l' / 2), Rat.add_neg_cancel, Rat.zero_add, Rat.add_comm]
  have hsq : (3 : Rat) / 10 * ((3 : Rat) / 10) ≤ l' * l' := rat_sq_mono h310_nn hl_ge
  have hsq4 : (3 : Rat) / 10 * ((3 : Rat) / 10) / 4 ≤ l' * l' / 4 :=
    rat_div_le_div_of_le_left (by decide) hsq
  have h13 : (1 : Rat) / 3 ≤ (5 : Rat) / 16 + (3 : Rat) / 10 * ((3 : Rat) / 10) / 4 := by
    have h33 : (3 : Rat) * 3 = 9 := rat_nat_mul (a := 3) (b := 3) (c := 9) rfl
    have h1010 : (10 : Rat) * 10 = 100 := rat_nat_mul (a := 10) (b := 10) (c := 100) rfl
    have h1004 : (100 : Rat) * 4 = 400 := rat_nat_mul (a := 100) (b := 4) (c := 400) rfl
    have h5400 : (5 : Rat) * 400 = 2000 := rat_nat_mul (a := 5) (b := 400) (c := 2000) rfl
    have h916 : (9 : Rat) * 16 = 144 := rat_nat_mul (a := 9) (b := 16) (c := 144) rfl
    have hadd : (2000 : Rat) + 144 = 2144 := rat_nat_add (a := 2000) (b := 144) (c := 2144) rfl
    have h16400 : (16 : Rat) * 400 = 6400 := rat_nat_mul (a := 16) (b := 400) (c := 6400) rfl
    rw [rat_div_mul_div (by decide) (by decide), h33, h1010,
        rat_div_div (by decide) (by decide), h1004,
        rat_div_add_div (by decide) (by decide), h5400, h916, hadd, h16400]
    exact rat_frac_le (a := 1) (b := 3) (c := 2144) (d := 6400) (by decide) (by decide) (by decide)
  have h516_le : (5 : Rat) / 16 + (3 : Rat) / 10 * ((3 : Rat) / 10) / 4 ≤
      (5 : Rat) / 16 + l' * l' / 4 :=
    (Rat.add_le_add_left (c := (5 : Rat) / 16)).mpr hsq4
  exact Rat.le_trans h13 (Rat.le_trans h516_le (by rw [← hcancel]; exact hsum_ge))

/-- Quadratic algebraic identity for Branch 3. -/
private theorem branch3_quad_identity (l' : Rat) :
    l' / 2 + l' * l' / 4 + ((15 : Rat) / 16 - 2 * l') / 2 =
      (1 - l') * (1 - l') / 4 + (7 : Rat) / 32 := by
  have h162 : (16 : Rat) * 2 = 32 := rat_nat_mul (a := 16) (b := 2) (c := 32) rfl
  rw [rat_sub_div, rat_div_div (by decide) (by decide), h162]
  have h2l : (2 * l') / 2 = l' := by
    rw [Rat.mul_comm 2 l', rat_mul_div_cancel_right (by decide)]
  rw [h2l]
  have hexp : (1 - l') * (1 - l') = 1 - 2 * l' + l' * l' := by
    rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Rat.one_mul, Rat.one_mul, Rat.mul_one]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    rw [Rat.neg_add, Rat.neg_neg]
    rw [Rat.add_assoc 1 (-l'), ← Rat.add_assoc (-l') (-l') (l' * l'),
        ← Rat.neg_add, ← rat_two_mul l', ← Rat.add_assoc 1]
  rw [hexp, rat_add_div, rat_sub_div]
  have h2l4 : (2 * l') / 4 = l' / 2 := by
    have h4 : (4 : Rat) = (2 : Rat) * (2 : Rat) := (rat_nat_mul (a := 2) (b := 2) (c := 4) rfl).symm
    rw [h4, Rat.mul_comm 2 l', rat_div_mul_cancel_right (by decide) (by decide)]
  rw [h2l4, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  have h14_732 : (1 : Rat) / 4 + (7 : Rat) / 32 = (15 : Rat) / 32 := by
    have h132 : (1 : Rat) * 32 = 32 := rat_nat_mul (a := 1) (b := 32) (c := 32) rfl
    have h74 : (7 : Rat) * 4 = 28 := rat_nat_mul (a := 7) (b := 4) (c := 28) rfl
    have hadd : (32 : Rat) + 28 = 60 := rat_nat_add (a := 32) (b := 28) (c := 60) rfl
    have h432 : (4 : Rat) * 32 = 128 := rat_nat_mul (a := 4) (b := 32) (c := 128) rfl
    rw [rat_div_add_div (by decide) (by decide), h132, h74, hadd, h432]
    apply rat_div_eq_of_eq_mul (by decide : (128 : Rat) ≠ 0)
    exact (rat_nat_div_mul (a := 15) (b := 32) (c := 128) (d := 60) (by decide) (by decide)).symm
  have hl_half_neg : l' / 2 + -l' = -(l' / 2) := by
    have h2 : l' = l' / 2 + l' / 2 := by
      rw [← rat_two_mul, rat_mul_div_cancel (by decide)]
    conv => lhs; rhs; rw [h2]
    rw [Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  rw [Rat.add_assoc (l' / 2), Rat.add_comm (l' * l' / 4), ← Rat.add_assoc (l' / 2),
      Rat.add_comm ((15 : Rat) / 32) (-l'), ← Rat.add_assoc (l' / 2), hl_half_neg]
  rw [Rat.add_comm (-(l' / 2)) ((15 : Rat) / 32), Rat.add_assoc ((15 : Rat) / 32),
      Rat.add_comm (-(l' / 2)) (l' * l' / 4), ← Rat.add_assoc]
  rw [Rat.add_assoc ((1 : Rat) / 4), Rat.add_comm (-(l' / 2)) (l' * l' / 4),
      ← Rat.add_assoc ((1 : Rat) / 4), Rat.add_assoc ((1 : Rat) / 4 + l' * l' / 4),
      Rat.add_comm (-(l' / 2)) ((7 : Rat) / 32), ← Rat.add_assoc ((1 : Rat) / 4 + l' * l' / 4),
      Rat.add_assoc ((1 : Rat) / 4), Rat.add_comm (l' * l' / 4) ((7 : Rat) / 32),
      ← Rat.add_assoc ((1 : Rat) / 4), h14_732]

/-- Branch 3: at least two pairs and `l' < 3 / 10`. -/
private theorem closed_path_branch_lt_3_10
    {l' aStar a1 b1 a2 b2 : Rat} {rest : List (Rat × Rat)}
    (hl0 : 0 ≤ l') (hl_lt : l' < (3 : Rat) / 10)
    (haStar : 0 < aStar)
    (hchain : PairChain l' aStar ((a1, b1) :: (a2, b2) :: rest))
    (hsum : (5 : Rat) / 8 <
      l' + ratListSum (((a1, b1) :: (a2, b2) :: rest).map Prod.fst) + aStar) :
    (1 : Rat) / 3 ≤
      pathF l' +
        ratListSum (((a1, b1) :: (a2, b2) :: rest).map (fun p => pathF p.1 + pathF p.2)) := by
  let tail := (a2, b2) :: rest
  let pairs := (a1, b1) :: tail
  let S2 := ratListSum (tail.map Prod.fst)
  have hl2 : l' < 2 := rat_lt_trans hl_lt (rat_frac_lt_nat (a := 3) (b := 10) (c := 2) (by decide) (by decide))
  have ha1_le : a1 ≤ l' := hchain.1
  have hrest_nn : 0 ≤ ratListSum (rest.map Prod.fst) := by
    apply ratListSum_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have ⟨hb, hba, _⟩ := pairChain_bounds hchain.2.2.2.2 p hp
    exact Rat.le_trans (Rat.le_of_lt haStar) (Rat.le_trans hb hba)
  have haStar_le_S2 : aStar ≤ S2 := by
    have ha2_ge : aStar ≤ a2 :=
      Rat.le_trans (pairChain_bot_le_top hchain.2.2.2.2) hchain.2.2.2.1
    have hadd : aStar + 0 ≤ a2 + ratListSum (rest.map Prod.fst) :=
      rat_add_le_add ha2_ge hrest_nn
    rw [Rat.add_zero] at hadd
    exact hadd
  have hS2_add_snd : S2 + aStar ≤ ratListSum (pairs.map Prod.snd) :=
    pairChain_tail_fst_add_bot_le_snd hchain
  have hfst_eq : ratListSum (pairs.map Prod.fst) = a1 + S2 := rfl
  have hsum_le : (5 : Rat) / 8 ≤ 2 * l' + 2 * S2 := by
    have h1 : l' + (a1 + S2) + aStar ≤ l' + (l' + S2) + S2 := by
      have h_inner := rat_add_le_add ha1_le (Rat.le_refl (a := S2))
      have h_l := (Rat.add_le_add_left (c := l')).mpr h_inner
      exact rat_add_le_add h_l haStar_le_S2
    have h2 : l' + (l' + S2) + S2 = 2 * l' + 2 * S2 := by
      rw [rat_two_mul l', rat_two_mul S2, ← Rat.add_assoc l' l' S2, Rat.add_assoc (l' + l')]
    exact Rat.le_trans (Rat.le_of_lt hsum) (by rw [← h2]; exact h1)
  have hS2_ge : ((5 : Rat) / 8 - 2 * l') / 2 ≤ S2 := by
    have h1 : (5 : Rat) / 8 - 2 * l' ≤ 2 * S2 := by
      have hcomm : (5 : Rat) / 8 ≤ 2 * S2 + 2 * l' := by
        rw [Rat.add_comm]; exact hsum_le
      exact rat_sub_le_of_le_add hcomm
    have h2 : ((5 : Rat) / 8 - 2 * l') / 2 ≤ (2 * S2) / 2 :=
      rat_div_le_div_of_le_left (by decide) h1
    have hcancel : (2 * S2) / 2 = S2 := by
      rw [Rat.mul_comm 2 S2, rat_mul_div_cancel_right (by decide)]
    rwa [hcancel] at h2
  have hc_le : (5 : Rat) / 8 - l' ≤ a1 + S2 + aStar := by
    have hlt : (5 : Rat) / 8 < (a1 + S2 + aStar) + l' := by
      rw [Rat.add_comm _ l', ← Rat.add_assoc, ← Rat.add_assoc, Rat.add_assoc l' a1 S2]
      exact hsum
    exact Rat.le_of_lt (rat_sub_lt_of_lt_add hlt)
  have htot_ge : (15 : Rat) / 16 - 2 * l' ≤
      ratListSum (pairs.map Prod.fst) + ratListSum (pairs.map Prod.snd) := by
    have h1 : (a1 + S2 + aStar) + S2 ≤
        ratListSum (pairs.map Prod.fst) + ratListSum (pairs.map Prod.snd) := by
      rw [hfst_eq]
      have hre : a1 + S2 + aStar + S2 = (a1 + S2) + (S2 + aStar) := by
        rw [Rat.add_assoc (a1 + S2), Rat.add_comm aStar S2]
      rw [hre]
      exact (Rat.add_le_add_left (c := a1 + S2)).mpr hS2_add_snd
    have h2 : ((5 : Rat) / 8 - l') + ((5 : Rat) / 8 - 2 * l') / 2 ≤ (a1 + S2 + aStar) + S2 :=
      rat_add_le_add hc_le hS2_ge
    have heq : ((5 : Rat) / 8 - l') + ((5 : Rat) / 8 - 2 * l') / 2 = (15 : Rat) / 16 - 2 * l' := by
      have h82 : (8 : Rat) * 2 = 16 := rat_nat_mul (a := 8) (b := 2) (c := 16) rfl
      rw [rat_sub_div, rat_div_div (by decide) (by decide), h82]
      have h2l : (2 * l') / 2 = l' := by
        rw [Rat.mul_comm 2 l', rat_mul_div_cancel_right (by decide)]
      rw [h2l, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      rw [Rat.add_assoc ((5 : Rat) / 8), ← Rat.add_assoc (-l') ((5 : Rat) / 16),
          Rat.add_comm (-l') ((5 : Rat) / 16), Rat.add_assoc ((5 : Rat) / 16),
          ← Rat.add_assoc ((5 : Rat) / 8)]
      have h15 : (5 : Rat) / 8 + (5 : Rat) / 16 = (15 : Rat) / 16 := by
        have h516 : (5 : Rat) * 16 = 80 := rat_nat_mul (a := 5) (b := 16) (c := 80) rfl
        have h58 : (5 : Rat) * 8 = 40 := rat_nat_mul (a := 5) (b := 8) (c := 40) rfl
        have hadd : (80 : Rat) + 40 = 120 := rat_nat_add (a := 80) (b := 40) (c := 120) rfl
        have h816 : (8 : Rat) * 16 = 128 := rat_nat_mul (a := 8) (b := 16) (c := 128) rfl
        rw [rat_div_add_div (by decide) (by decide), h516, h58, hadd, h816]
        apply rat_div_eq_of_eq_mul (by decide : (128 : Rat) ≠ 0)
        exact (rat_nat_div_mul (a := 15) (b := 16) (c := 128) (d := 120) (by decide) (by decide)).symm
      have hneg2 : -l' + -l' = -(2 * l') := by rw [rat_two_mul, Rat.neg_add]
      rw [h15, hneg2]
    exact Rat.le_trans (by rw [← heq]; exact h2) h1
  have hpairs_ge : ((15 : Rat) / 16 - 2 * l') / 2 ≤
      ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) :=
    Rat.le_trans (rat_div_le_div_of_le_left (by decide) htot_ge)
      (pairChain_charge_ge_half_sum (Rat.le_of_lt haStar) hl2 hchain)
  have hsum_ge : l' / 2 + l' * l' / 4 + ((15 : Rat) / 16 - 2 * l') / 2 ≤
      pathF l' + ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) :=
    rat_add_le_add (pathF_ge_quad hl0 hl2) hpairs_ge
  have h1l_ge : (7 : Rat) / 10 ≤ 1 - l' := by
    have h1 := rat_sub_le_sub_left (Rat.le_of_lt hl_lt) 1
    have h710 : (1 : Rat) - (3 : Rat) / 10 = (7 : Rat) / 10 :=
      rat_nat_sub_frac (n := 1) (a := 3) (b := 10) (by decide) (by decide)
    rwa [h710] at h1
  have hsq : (7 : Rat) / 10 * ((7 : Rat) / 10) ≤ (1 - l') * (1 - l') :=
    rat_sq_mono (rat_frac_nonneg (a := 7) (b := 10) (by decide)) h1l_ge
  have hsq4 : (7 : Rat) / 10 * ((7 : Rat) / 10) / 4 ≤ (1 - l') * (1 - l') / 4 :=
    rat_div_le_div_of_le_left (by decide) hsq
  have h13 : (1 : Rat) / 3 ≤ (7 : Rat) / 10 * ((7 : Rat) / 10) / 4 + (7 : Rat) / 32 := by
    have h77 : (7 : Rat) * 7 = 49 := rat_nat_mul (a := 7) (b := 7) (c := 49) rfl
    have h1010 : (10 : Rat) * 10 = 100 := rat_nat_mul (a := 10) (b := 10) (c := 100) rfl
    have h1004 : (100 : Rat) * 4 = 400 := rat_nat_mul (a := 100) (b := 4) (c := 400) rfl
    have h4932 : (49 : Rat) * 32 = 1568 := rat_nat_mul (a := 49) (b := 32) (c := 1568) rfl
    have h7400 : (7 : Rat) * 400 = 2800 := rat_nat_mul (a := 7) (b := 400) (c := 2800) rfl
    have hadd : (1568 : Rat) + 2800 = 4368 := rat_nat_add (a := 1568) (b := 2800) (c := 4368) rfl
    have h40032 : (400 : Rat) * 32 = 12800 := rat_nat_mul (a := 400) (b := 32) (c := 12800) rfl
    rw [rat_div_mul_div (by decide) (by decide), h77, h1010,
        rat_div_div (by decide) (by decide), h1004,
        rat_div_add_div (by decide) (by decide), h4932, h7400, hadd, h40032]
    exact rat_frac_le (a := 1) (b := 3) (c := 4368) (d := 12800) (by decide) (by decide) (by decide)
  have hstep := (Rat.add_le_add_right (c := (7 : Rat) / 32)).mpr hsq4
  exact Rat.le_trans h13 (Rat.le_trans hstep (by rw [← branch3_quad_identity l']; exact hsum_ge))

/-- Unshifted closed-path lower bound (`eps = 0`). -/
private theorem closed_path_charge_ge_zero_eps
    {l' aStar : Rat} {pairs : List (Rat × Rat)}
    (hl0 : 0 ≤ l') (hl_half : l' ≤ (1 : Rat) / 2)
    (haStar : 0 < aStar)
    (hne : pairs ≠ [])
    (hchain : PairChain l' aStar pairs)
    (hsum : (5 : Rat) / 8 < l' + ratListSum (pairs.map Prod.fst) + aStar) :
    (1 : Rat) / 3 ≤
      pathF l' + ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) := by
  cases pairs with
  | nil => exact absurd rfl hne
  | cons p1 rest =>
    rcases p1 with ⟨a1, b1⟩
    cases rest with
    | nil =>
      exact closed_path_branch_one hl_half hchain hsum
    | cons p2 tl =>
      rcases p2 with ⟨a2, b2⟩
      by_cases h310 : (3 : Rat) / 10 ≤ l'
      · exact closed_path_branch_ge_3_10 h310 hl_half haStar hchain hsum
      · have hlt : l' < (3 : Rat) / 10 := Rat.not_le.mp h310
        exact closed_path_branch_lt_3_10 hl0 hlt haStar hchain hsum

/-! ## Main theorem -/

/-- **Closed-path lower bound (`shifted_guards.md`, lines 411–437)**:
For `0 ≤ l ≤ 1/2`, `0 ≤ eps`, `0 < aStar`, a nonempty chain of pairs `pairs` with
`PairChain l aStar pairs`, and `5/8 - eps < l + ratListSum (pairs.map Prod.fst) + aStar`,
the path charge satisfies
`(1 : Rat) / 3 - eps ≤ pathF l + ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2))`. -/
theorem closed_path_charge_ge
    {l eps aStar : Rat} {pairs : List (Rat × Rat)}
    (hl0 : 0 ≤ l) (hl_half : l ≤ (1 : Rat) / 2)
    (heps : 0 ≤ eps) (haStar : 0 < aStar)
    (hne : pairs ≠ [])
    (hchain : PairChain l aStar pairs)
    (hsum : (5 : Rat) / 8 - eps < l + ratListSum (pairs.map Prod.fst) + aStar) :
    (1 : Rat) / 3 - eps ≤
      pathF l + ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) := by
  by_cases hle : l + eps ≤ (1 : Rat) / 2
  · let l' := l + eps
    have hl_le_l' : l ≤ l' := by
      have h := (Rat.add_le_add_left (c := l)).mpr heps
      rwa [Rat.add_zero] at h
    have hl'0 : 0 ≤ l' := Rat.le_trans hl0 hl_le_l'
    have hlip : pathF l' - pathF l ≤ eps := by
      have h := pathF_lipschitz_half hl0 hl_le_l' hle
      have hdiff : l' - l = eps := by
        show l + eps - l = eps
        rw [Rat.add_comm, rat_add_sub_cancel]
      rwa [hdiff] at h
    have hfl' : pathF l' - eps ≤ pathF l := by
      have h2 := (Rat.add_le_add_right (c := pathF l)).mpr hlip
      rw [rat_sub_add_cancel, Rat.add_comm eps] at h2
      exact rat_sub_le_of_le_add h2
    have hchain' : PairChain l' aStar pairs := pairChain_weaken_top hl_le_l' hchain
    have hsum' : (5 : Rat) / 8 < l' + ratListSum (pairs.map Prod.fst) + aStar := by
      have h1 := (Rat.add_lt_add_right (c := eps)).mpr hsum
      rw [rat_sub_add_cancel] at h1
      have hre : l + ratListSum (pairs.map Prod.fst) + aStar + eps =
          (l + eps) + ratListSum (pairs.map Prod.fst) + aStar := by
        rw [Rat.add_assoc (l + ratListSum (pairs.map Prod.fst)),
            Rat.add_comm aStar eps, ← Rat.add_assoc (l + ratListSum (pairs.map Prod.fst)),
            Rat.add_assoc l (ratListSum (pairs.map Prod.fst)) eps,
            Rat.add_comm (ratListSum (pairs.map Prod.fst)) eps, ← Rat.add_assoc l]
      rwa [hre] at h1
    have hmain := closed_path_charge_ge_zero_eps hl'0 hle haStar hne hchain' hsum'
    have hsub := rat_sub_le_sub_right hmain eps
    have hstep : pathF l' + ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) - eps ≤
        pathF l + ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) := by
      have hre : pathF l' + ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) - eps =
          (pathF l' - eps) + ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc (pathF l'),
            Rat.add_comm (ratListSum _) (-eps), ← Rat.add_assoc]
      rw [hre]
      exact (Rat.add_le_add_right (c := ratListSum _)).mpr hfl'
    exact Rat.le_trans hsub hstep
  · have hgt : (1 : Rat) / 2 < l + eps := Rat.not_le.mp hle
    have hlip := pathF_lipschitz_half hl0 hl_half Rat.le_refl
    rw [pathF_half] at hlip
    have hhalf_l : (1 : Rat) / 2 - l ≤ eps := by
      have h1 := rat_sub_le_sub_right (Rat.le_of_lt hgt) l
      rwa [Rat.add_comm l eps, rat_add_sub_cancel] at h1
    have hfl : (1 : Rat) / 3 - eps ≤ pathF l := by
      have h1 : (1 : Rat) / 3 - pathF l ≤ eps := Rat.le_trans hlip hhalf_l
      have h2 := (Rat.add_le_add_right (c := pathF l)).mpr h1
      rw [rat_sub_add_cancel, Rat.add_comm eps] at h2
      exact rat_sub_le_of_le_add h2
    have hcharge_nn : 0 ≤ ratListSum (pairs.map (fun p => pathF p.1 + pathF p.2)) :=
      pairChain_charge_nonneg (Rat.le_of_lt haStar)
        (rat_lt_of_le_of_lt hl_half (rat_frac_lt_nat (a := 1) (b := 2) (c := 2) (by decide) (by decide))) hchain
    have hadd := rat_add_le_add hfl hcharge_nn
    rwa [Rat.add_zero] at hadd

end Pinwheel.ThreeVisits.ShiftedGuards
