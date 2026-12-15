import Pinwheel.ThreeVisits.MixedPaths.InitCols

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Greedy path selection and Slow Pairs (`mixed_paths.md`, Section 5, Part 2)

Proves the 3-case Slow Pairs convexity bound for `slowF x = x / (2 - x)`,
runs the greedy partition of positive pairs `0 .. Ppos - 1` across the `M`
available guards, proves completeness against Eq. (5), and exports `PathPlan`.
-/

namespace MixedInput

/-! ### Elementary `Rat` and `finSum` helpers -/

private theorem rat_add_interchange (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  ac_rfl

private theorem rat_eq_of_mul_eq_mul_right {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * c⁻¹) h
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hc, Rat.mul_one,
       Rat.mul_assoc, Rat.mul_inv_cancel _ hc, Rat.mul_one] at h1

private theorem rat_lt_of_mul_lt_mul_right {a b c : Rat} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  have hi : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  have hm := Rat.mul_lt_mul_of_pos_right h hi
  have hne : c ≠ 0 := rat_ne_zero_of_pos hc
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one,
       Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hm

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem rat_neg_nonpos {x : Rat} (hx : 0 ≤ x) : -x ≤ 0 := by
  have := Rat.neg_le_neg hx
  simpa using this

private theorem rat_mul_self_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hx : 0 ≤ -x := by
      have := Rat.neg_le_neg (Rat.le_of_lt (Rat.not_le.mp h))
      simpa using this
    have heq : (-x) * (-x) = x * x := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← heq]; exact Rat.mul_nonneg hx hx

private theorem rat_sub_div (a b c : Rat) : (a - b) / c = a / c - b / c := by
  rw [Rat.sub_eq_add_neg, rat_add_div, Rat.sub_eq_add_neg]
  congr 1
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]

private theorem finSum_congr_eq {m : Nat} {f g : Fin m → Rat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [finSum_succ, finSum_succ, h 0, ih (fun i => h i.succ)]

private theorem finSum_div_const {m : Nat} (f : Fin m → Rat) (c : Rat) :
    finSum (fun i => f i / c) = finSum f / c := by
  induction m with
  | zero => simp [finSum, Rat.div_def]
  | succ m ih => rw [finSum_succ, finSum_succ, ih, rat_add_div]

private theorem finSum_snoc {m : Nat} (f : Fin (m + 1) → Rat) :
    finSum f = finSum (fun i : Fin m => f ⟨i.val, by omega⟩) + f ⟨m, by omega⟩ := by
  induction m with
  | zero =>
    rw [finSum_succ, finSum_zero, finSum_zero, Rat.add_zero, Rat.zero_add]; rfl
  | succ m ih =>
    rw [finSum_succ, ih (fun i => f i.succ), finSum_succ, Rat.add_assoc]
    rfl

private theorem finSum_one (f : Fin 1 → Rat) : finSum f = f ⟨0, by omega⟩ := by
  rw [finSum_succ, finSum_zero, Rat.add_zero]; rfl

private theorem finSum_two_mul (d : Nat) (f : Nat → Rat) :
    finSum (fun j : Fin (2 * d) => f j.val) =
      finSum (fun k : Fin d => f (2 * k.val) + f (2 * k.val + 1)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h1 : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    rw [finSum_congr_len h1 (f1 := fun j : Fin (2 * (d + 1)) => f j.val)
          (f2 := fun j : Fin ((2 * d + 1) + 1) => f j.val) (fun _ => rfl),
        finSum_snoc, finSum_snoc, ih, finSum_snoc, Rat.add_assoc]

private theorem finSum_two_split (f : Nat → Rat) (G p1 p2 : Nat) (hle : p1 ≤ p2) :
    finSum (fun k : Fin (2 * p2) => f (G + k.val)) =
      finSum (fun k : Fin (2 * p1) => f (G + k.val)) +
      finSum (fun k : Fin (p2 - p1) => f (G + 2 * (p1 + k.val)) + f (G + 2 * (p1 + k.val) + 1)) := by
  rw [finSum_split (k := 2 * p1) (by omega)]
  congr 1
  have hlen_sub : 2 * p2 - 2 * p1 = 2 * (p2 - p1) := by omega
  rw [finSum_congr_len hlen_sub
        (f1 := fun j : Fin (2 * p2 - 2 * p1) => f (G + (2 * p1 + j.val)))
        (f2 := fun j : Fin (2 * (p2 - p1)) => f (G + (2 * p1 + j.val))) (fun _ => rfl),
      finSum_two_mul (p2 - p1) (fun j => f (G + (2 * p1 + j)))]
  apply finSum_congr_eq; intro k
  congr 1 <;> (congr 1; omega)

private theorem finSum_four_split (f : Nat → Rat) (G M cur N : Nat)
    (hM : M ≤ G) (hN : G + 2 * cur + 1 ≤ N) :
    finSum (fun k : Fin N => f k.val) =
      (finSum (fun k : Fin (G - M) => f k.val) +
       finSum (fun k : Fin M => f (G - M + k.val)) +
       finSum (fun k : Fin (2 * cur) => f (G + k.val)) +
       f (G + 2 * cur)) +
      finSum (fun k : Fin (N - (G + 2 * cur + 1)) => f (G + 2 * cur + 1 + k.val)) := by
  rw [finSum_split (k := G + 2 * cur + 1) hN, finSum_snoc,
      finSum_split (k := G) (by omega), finSum_split (k := G - M) (by omega)]
  congr 1; congr 1; congr 1
  · congr 1
    exact finSum_congr_len (by omega)
      (f1 := fun k : Fin (G - (G - M)) => f (G - M + k.val))
      (f2 := fun k : Fin M => f (G - M + k.val)) (fun _ => rfl)
  · exact finSum_congr_len (by omega)
      (f1 := fun k : Fin (G + 2 * cur - G) => f (G + k.val))
      (f2 := fun k : Fin (2 * cur) => f (G + k.val)) (fun _ => rfl)

private theorem rat_frac_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) := by
  have hb' : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have hd' : (0 : Rat) < (d : Rat) := rat_natCast_pos hd
  apply rat_lt_of_mul_lt_mul_right (Rat.mul_pos hb' hd')
  rw [← Rat.mul_assoc, rat_div_mul_cancel (rat_ne_zero_of_pos hb'),
      Rat.mul_comm (b : Rat) (d : Rat), ← Rat.mul_assoc, rat_div_mul_cancel (rat_ne_zero_of_pos hd'),
      ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact_mod_cast h

private theorem rat_frac_add {a b c d e f : Nat} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * d + c * b) * f = e * (b * d)) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat) := by
  have hb' : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have hd' : (0 : Rat) < (d : Rat) := rat_natCast_pos hd
  have hf' : (0 : Rat) < (f : Rat) := rat_natCast_pos hf
  have hpos : (0 : Rat) < ((b : Rat) * (d : Rat)) * (f : Rat) := Rat.mul_pos (Rat.mul_pos hb' hd') hf'
  apply rat_eq_of_mul_eq_mul_right (rat_ne_zero_of_pos hpos)
  have hl : ((a : Rat) / (b : Rat) + (c : Rat) / (d : Rat)) * (((b : Rat) * (d : Rat)) * (f : Rat)) =
      (((a * d + c * b) * f : Nat) : Rat) := by
    rw [Rat.add_mul, ← Rat.mul_assoc ((a : Rat) / (b : Rat)), ← Rat.mul_assoc ((a : Rat) / (b : Rat)),
        rat_div_mul_cancel (rat_ne_zero_of_pos hb'),
        ← Rat.mul_assoc ((c : Rat) / (d : Rat)), Rat.mul_comm (b : Rat) (d : Rat),
        ← Rat.mul_assoc ((c : Rat) / (d : Rat)), rat_div_mul_cancel (rat_ne_zero_of_pos hd'),
        ← Rat.add_mul, ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_add, ← Rat.natCast_mul]
  have hr : (e : Rat) / (f : Rat) * (((b : Rat) * (d : Rat)) * (f : Rat)) =
      ((e * (b * d) : Nat) : Rat) := by
    rw [Rat.mul_comm ((b : Rat) * (d : Rat)) (f : Rat), ← Rat.mul_assoc,
        rat_div_mul_cancel (rat_ne_zero_of_pos hf'), ← Rat.natCast_mul, ← Rat.natCast_mul]
  rw [hl, hr, h]

private theorem rat_frac_mul {a b c d e f : Nat} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : a * c * f = e * (b * d)) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat) := by
  have hb' : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have hd' : (0 : Rat) < (d : Rat) := rat_natCast_pos hd
  have hf' : (0 : Rat) < (f : Rat) := rat_natCast_pos hf
  have hpos : (0 : Rat) < ((b : Rat) * (d : Rat)) * (f : Rat) := Rat.mul_pos (Rat.mul_pos hb' hd') hf'
  apply rat_eq_of_mul_eq_mul_right (rat_ne_zero_of_pos hpos)
  have hl : ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) * (((b : Rat) * (d : Rat)) * (f : Rat)) =
      ((a * c * f : Nat) : Rat) := by
    rw [← Rat.mul_assoc (((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)))]
    have hbd : ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat)) =
        (a : Rat) * (c : Rat) := by
      rw [Rat.mul_assoc ((a : Rat) / (b : Rat)), Rat.mul_comm ((c : Rat) / (d : Rat)) ((b : Rat) * (d : Rat)),
          ← Rat.mul_assoc ((a : Rat) / (b : Rat)), ← Rat.mul_assoc ((a : Rat) / (b : Rat)),
          rat_div_mul_cancel (rat_ne_zero_of_pos hb'), Rat.mul_assoc (a : Rat),
          Rat.mul_comm (d : Rat), rat_div_mul_cancel (rat_ne_zero_of_pos hd')]
    rw [hbd, ← Rat.natCast_mul, ← Rat.natCast_mul]
  have hr : (e : Rat) / (f : Rat) * (((b : Rat) * (d : Rat)) * (f : Rat)) =
      ((e * (b * d) : Nat) : Rat) := by
    rw [Rat.mul_comm ((b : Rat) * (d : Rat)) (f : Rat), ← Rat.mul_assoc,
        rat_div_mul_cancel (rat_ne_zero_of_pos hf'), ← Rat.natCast_mul, ← Rat.natCast_mul]
  rw [hl, hr, h]

private theorem rat_frac_div_nat {a b c : Nat} (hb : 0 < b) (hc : 0 < c) :
    ((a : Rat) / (b : Rat)) / (c : Rat) = (a : Rat) / ((b * c : Nat) : Rat) := by
  have hb' : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have hc' : (0 : Rat) < (c : Rat) := rat_natCast_pos hc
  have hbc : (0 : Rat) < ((b * c : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos hb hc)
  apply rat_eq_of_mul_eq_mul_right (rat_ne_zero_of_pos hbc)
  rw [rat_div_mul_cancel (rat_ne_zero_of_pos hbc), Rat.natCast_mul, Rat.mul_comm (b : Rat) (c : Rat),
      ← Rat.mul_assoc, rat_div_mul_cancel (rat_ne_zero_of_pos hc'),
      rat_div_mul_cancel (rat_ne_zero_of_pos hb')]

/-! ### Part 1: Slow Pairs 3-case convexity bound -/

/-- `f(x) = x / (2 - x)` for normalized displacements `x ∈ [0, 1]`. -/
def slowF (x : Rat) : Rat := x / (2 - x)

private theorem two_sub_pos {x : Rat} (hx2 : x < 2) : (0 : Rat) < 2 - x := by
  have h := (Rat.add_lt_add_right (c := -x)).mpr hx2
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h; exact h

private theorem slowF_ge_half {x : Rat} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    x / 2 ≤ slowF x := by
  unfold slowF
  have h2x : (0 : Rat) < 2 - x := two_sub_pos hx2
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 2) h2x)
  rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide),
      Rat.mul_comm (2 : Rat) (2 - x), ← Rat.mul_assoc _ (2 - x),
      rat_div_mul_cancel (rat_ne_zero_of_pos h2x), rat_mul_sub]
  have h := (Rat.add_le_add_left (c := x * 2)).mpr (rat_neg_nonpos (Rat.mul_nonneg hx0 hx0))
  rw [Rat.add_zero, ← Rat.sub_eq_add_neg] at h; exact h

private theorem slowF_ge_quad {x : Rat} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    x / 2 + x * x / 4 ≤ slowF x := by
  unfold slowF
  have h2x : (0 : Rat) < 2 - x := two_sub_pos hx2
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 4) h2x)
  have h4eq : (4 : Rat) = 2 * 2 := by
    change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul]
  have h2x4 : x / 2 * 4 = 2 * x := by
    rw [h4eq, ← Rat.mul_assoc, rat_div_mul_cancel (by decide), Rat.mul_comm]
  rw [Rat.add_mul, ← Rat.mul_assoc (x / 2), ← Rat.mul_assoc (x * x / 4),
      rat_div_mul_cancel (by decide), h2x4,
      Rat.mul_comm (4 : Rat) (2 - x), ← Rat.mul_assoc _ (2 - x),
      rat_div_mul_cancel (rat_ne_zero_of_pos h2x), rat_mul_sub, rat_mul_sub]
  have h1 : 2 * x * 2 = x * 4 := by rw [Rat.mul_comm 2 x, Rat.mul_assoc, h4eq]
  have h2 : 2 * x * x = x * x * 2 := by
    rw [Rat.mul_comm 2 x, Rat.mul_assoc, Rat.mul_comm 2 x, ← Rat.mul_assoc]
  have h3 : 0 ≤ x * x * x := Rat.mul_nonneg (Rat.mul_nonneg hx0 hx0) hx0
  rw [h1, h2]
  have hcancel : x * 4 - x * x * 2 + (x * x * 2 - x * x * x) = x * 4 - x * x * x := by
    simp only [Rat.sub_eq_add_neg]
    calc x * 4 + -(x * x * 2) + (x * x * 2 + -(x * x * x))
        = x * 4 + (-(x * x * 2) + x * x * 2) + -(x * x * x) := by ac_rfl
      _ = x * 4 + -(x * x * x) := by rw [Rat.neg_add_cancel, Rat.add_zero]
  rw [hcancel]
  have h := (Rat.add_le_add_left (c := x * 4)).mpr (rat_neg_nonpos h3)
  rw [Rat.add_zero, ← Rat.sub_eq_add_neg] at h; exact h

/-- Tangent line lower bound for `slowF` at `x0 = 5/24`:
`(1152 * x - 25) / 1849 ≤ slowF x` for `x < 2`. -/
private theorem slowF_tangent_5_24 {x : Rat} (hx2 : x < 2) :
    (1152 * x - 25) / 1849 ≤ slowF x := by
  unfold slowF
  have h2x : (0 : Rat) < 2 - x := two_sub_pos hx2
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 1849) h2x)
  rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide),
      Rat.mul_comm (1849 : Rat) (2 - x), ← Rat.mul_assoc _ (2 - x),
      rat_div_mul_cancel (rat_ne_zero_of_pos h2x), Rat.mul_comm x 1849]
  have hsq : (0 : Rat) ≤ 2 * ((24 * x - 5) * (24 * x - 5)) :=
    Rat.mul_nonneg (by decide) (rat_mul_self_nonneg _)
  have hid : (1152 * x - 25) * (2 - x) + 2 * ((24 * x - 5) * (24 * x - 5)) = 1849 * x := by
    rw [rat_mul_sub, rat_sub_mul, rat_sub_mul, rat_mul_sub, rat_sub_mul, rat_sub_mul,
        rat_mul_sub, rat_mul_sub, rat_mul_sub]
    have natMul : ∀ a b c : Nat, a * b = c → ((a : Nat) : Rat) * ((b : Nat) : Rat) = ((c : Nat) : Rat) :=
      fun a b c h => by rw [← Rat.natCast_mul, h]
    have c1 : (1152 : Rat) * x * 2 = ((2304 : Nat) : Rat) * x := by
      rw [Rat.mul_comm (1152 : Rat) x, Rat.mul_assoc, Rat.mul_comm x]
      exact congrArg (· * x) (natMul 1152 2 2304 rfl)
    have c2 : (1152 : Rat) * x * x = 1152 * (x * x) := Rat.mul_assoc 1152 x x
    have c3 : (25 : Rat) * 2 = ((50 : Nat) : Rat) := natMul 25 2 50 rfl
    have c4 : (2 : Rat) * (24 * x * (24 * x)) = 1152 * (x * x) := by
      have h576 : (24 : Rat) * 24 = ((576 : Nat) : Rat) := natMul 24 24 576 rfl
      have h1152 : (2 : Rat) * ((576 : Nat) : Rat) = 1152 := natMul 2 576 1152 rfl
      rw [Rat.mul_assoc 24 x, Rat.mul_comm x (24 * x), Rat.mul_assoc 24 x x,
          ← Rat.mul_assoc 24 24, h576, ← Rat.mul_assoc 2, h1152]
    have c5 : (2 : Rat) * (5 * (24 * x)) = ((240 : Nat) : Rat) * x := by
      have h120 : (5 : Rat) * 24 = ((120 : Nat) : Rat) := natMul 5 24 120 rfl
      have h240 : (2 : Rat) * ((120 : Nat) : Rat) = ((240 : Nat) : Rat) := natMul 2 120 240 rfl
      rw [← Rat.mul_assoc 5 24, h120, ← Rat.mul_assoc 2, h240]
    have c6 : (2 : Rat) * (24 * x * 5) = ((240 : Nat) : Rat) * x := by
      rw [Rat.mul_comm (24 * x) 5]; exact c5
    have c7 : (2 : Rat) * ((5 : Rat) * 5) = ((50 : Nat) : Rat) := by
      have h25 : (5 : Rat) * 5 = ((25 : Nat) : Rat) := natMul 5 5 25 rfl
      rw [h25]; exact natMul 2 25 50 rfl
    rw [c1, c2, c3, c4, c5, c6, c7]
    have hcoeff : ((2304 : Nat) : Rat) * x + 25 * x + -(((240 : Nat) : Rat) * x) + -(((240 : Nat) : Rat) * x) =
        1849 * x := by
      have hadd : ((2304 : Nat) : Rat) * x + 25 * x = ((2329 : Nat) : Rat) * x := by
        rw [← Rat.add_mul]
        exact congrArg (· * x) (by change ((2304 : Nat) : Rat) + ((25 : Nat) : Rat) = ((2329 : Nat) : Rat); rw [← Rat.natCast_add])
      have hneg : -(((240 : Nat) : Rat) * x) + -(((240 : Nat) : Rat) * x) = -(((480 : Nat) : Rat) * x) := by
        rw [← Rat.neg_add, ← Rat.add_mul]
        exact congrArg (fun t => -(t * x)) (by rw [← Rat.natCast_add])
      have hsub : ((2329 : Nat) : Rat) * x + -(((480 : Nat) : Rat) * x) = 1849 * x := by
        have h1849 : ((2329 : Nat) : Rat) = ((1849 : Nat) : Rat) + ((480 : Nat) : Rat) := by
          rw [← Rat.natCast_add]
        rw [h1849, Rat.add_mul, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]; rfl
      calc ((2304 : Nat) : Rat) * x + 25 * x + -(((240 : Nat) : Rat) * x) + -(((240 : Nat) : Rat) * x)
          = (((2304 : Nat) : Rat) * x + 25 * x) + (-(((240 : Nat) : Rat) * x) + -(((240 : Nat) : Rat) * x)) := by ac_rfl
        _ = ((2329 : Nat) : Rat) * x + -(((480 : Nat) : Rat) * x) := by rw [hadd, hneg]
        _ = 1849 * x := hsub
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    calc (((2304 : Nat) : Rat) * x + -((50 : Nat) : Rat)) + (-(1152 * (x * x)) + 25 * x) +
          ((1152 * (x * x) + -(((240 : Nat) : Rat) * x)) + (-(((240 : Nat) : Rat) * x) + ((50 : Nat) : Rat)))
        = (((2304 : Nat) : Rat) * x + 25 * x + -(((240 : Nat) : Rat) * x) + -(((240 : Nat) : Rat) * x)) +
          (-(1152 * (x * x)) + 1152 * (x * x)) + (-((50 : Nat) : Rat) + ((50 : Nat) : Rat)) := by ac_rfl
      _ = 1849 * x := by rw [hcoeff, Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
  have h := (Rat.add_le_add_left (c := (1152 * x - 25) * (2 - x))).mpr hsq
  rwa [Rat.add_zero, hid] at h

/-- Connection between `slowF` and Eq. (5) terms when `2 * Sval ≥ D`. -/
private theorem slowF_eq_min_cost (D Sval : Nat) (hD : 0 < D) (hS_le : Sval ≤ D) (hS_ge : D ≤ 2 * Sval) :
    slowF (((D - Sval : Nat) : Rat) / (D : Rat)) =
      min (((D - Sval : Nat) : Rat) / ((D + Sval : Nat) : Rat)) ((1 : Rat) / 3) := by
  have hDpos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
  have hDSpos : (0 : Rat) < ((D + Sval : Nat) : Rat) := rat_natCast_pos (by omega)
  have hsub : (2 : Rat) - ((D - Sval : Nat) : Rat) / (D : Rat) =
      ((D + Sval : Nat) : Rat) / (D : Rat) := by
    apply rat_eq_of_mul_eq_mul_right (rat_ne_zero_of_pos hDpos)
    rw [rat_sub_mul, rat_div_mul_cancel (rat_ne_zero_of_pos hDpos),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDpos)]
    have hnat : D + Sval + (D - Sval) = 2 * D := by omega
    have hcast : ((D + Sval : Nat) : Rat) + ((D - Sval : Nat) : Rat) = 2 * (D : Rat) := by
      rw [← Rat.natCast_add, hnat, Rat.natCast_mul]; rfl
    rw [← hcast, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  have hfeq : slowF (((D - Sval : Nat) : Rat) / (D : Rat)) =
      ((D - Sval : Nat) : Rat) / ((D + Sval : Nat) : Rat) := by
    unfold slowF
    rw [hsub]
    apply rat_eq_of_mul_eq_mul_right (rat_ne_zero_of_pos (rat_div_pos hDSpos hDpos))
    rw [rat_div_mul_cancel (rat_ne_zero_of_pos (rat_div_pos hDSpos hDpos))]
    apply rat_eq_of_mul_eq_mul_right (rat_ne_zero_of_pos hDpos)
    rw [rat_div_mul_cancel (rat_ne_zero_of_pos hDpos), Rat.mul_assoc,
        rat_div_mul_cancel (rat_ne_zero_of_pos hDpos),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDSpos)]
  have hle13 : ((D - Sval : Nat) : Rat) / ((D + Sval : Nat) : Rat) ≤ (1 : Rat) / 3 := by
    apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 3) hDSpos)
    have hl : ((D - Sval : Nat) : Rat) / ((D + Sval : Nat) : Rat) * (3 * ((D + Sval : Nat) : Rat)) =
        (((D - Sval) * 3 : Nat) : Rat) := by
      rw [Rat.mul_comm (3 : Rat), ← Rat.mul_assoc, rat_div_mul_cancel (rat_ne_zero_of_pos hDSpos),
          Rat.natCast_mul (D - Sval) 3]; rfl
    have hr : (1 : Rat) / 3 * (3 * ((D + Sval : Nat) : Rat)) = ((D + Sval : Nat) : Rat) := by
      rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide), Rat.one_mul]
    rw [hl, hr]
    exact_mod_cast (by omega : (D - Sval) * 3 ≤ D + Sval)
  rw [hfeq]
  change _ = if _ ≤ _ then _ else _
  simp only [hle13, ↓reduceIte]

/-- Slow Pairs Case 1 (one pair): `l + a1 + b1 > 5/8` implies `f(l) + f(a1) + f(b1) > 1/3`. -/
private theorem slow_pairs_case1 {l a1 b1 : Rat}
    (hl2 : l < 2) (ha2 : a1 < 2) (hb2 : b1 < 2)
    (hsum : (5 : Rat) / 8 < l + a1 + b1) :
    (1 : Rat) / 3 < slowF l + slowF a1 + slowF b1 := by
  have hadd := rat_add_le_add (rat_add_le_add (slowF_tangent_5_24 hl2) (slowF_tangent_5_24 ha2))
    (slowF_tangent_5_24 hb2)
  have hre : (1152 * l - 25) / 1849 + (1152 * a1 - 25) / 1849 + (1152 * b1 - 25) / 1849 =
      (1152 * (l + a1 + b1) - 75) / 1849 := by
    rw [← rat_add_div, ← rat_add_div]
    congr 1
    rw [Rat.mul_add, Rat.mul_add]
    have h75 : (25 : Rat) + 25 + 25 = 75 := by
      change ((25 : Nat) : Rat) + ((25 : Nat) : Rat) + ((25 : Nat) : Rat) = ((75 : Nat) : Rat)
      rw [← Rat.natCast_add, ← Rat.natCast_add]
    simp only [Rat.sub_eq_add_neg]
    calc 1152 * l + -25 + (1152 * a1 + -25) + (1152 * b1 + -25)
        = (1152 * l + 1152 * a1 + 1152 * b1) + (-((25 : Rat) + 25 + 25)) := by
            rw [Rat.neg_add, Rat.neg_add]; ac_rfl
      _ = 1152 * l + 1152 * a1 + 1152 * b1 + -75 := by rw [h75]
  rw [hre] at hadd
  have hgt : (1 : Rat) / 3 < (1152 * (l + a1 + b1) - 75) / 1849 := by
    have hmul : (720 : Rat) < 1152 * (l + a1 + b1) := by
      have h := Rat.mul_lt_mul_of_pos_left hsum (by decide : (0 : Rat) < 1152)
      have h720 : (1152 : Rat) * ((5 : Rat) / 8) = 720 := by
        rw [Rat.mul_comm]
        exact rat_div_mul_eq (by decide) (by
          change ((5 : Nat) : Rat) * ((1152 : Nat) : Rat) = ((720 : Nat) : Rat) * ((8 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul])
      rwa [h720] at h
    have hsub : (645 : Rat) < 1152 * (l + a1 + b1) - 75 := by
      have h := (Rat.add_lt_add_right (c := (-75 : Rat))).mpr hmul
      have h645 : (720 : Rat) + -75 = 645 := by
        have : (720 : Rat) = (645 : Rat) + 75 := by
          change ((720 : Nat) : Rat) = ((645 : Nat) : Rat) + ((75 : Nat) : Rat); rw [← Rat.natCast_add]
        rw [this, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rwa [h645, ← Rat.sub_eq_add_neg] at h
    have hdiv := rat_div_lt_div_of_lt_left (by decide : (0 : Rat) < 1849) hsub
    exact rat_lt_trans (rat_frac_lt (a := 1) (b := 3) (c := 645) (d := 1849) (by omega) (by omega) (by omega)) hdiv
  exact rat_lt_of_lt_of_le hgt hadd

/-- Slow Pairs Case 2 (`l ≥ 3/10`): `5/8 - l < Spairs` implies `1/3 < slowF l + Spairs / 2`. -/
private theorem slow_pairs_case2 {l Spairs : Rat}
    (hl0 : 0 ≤ l) (hl2 : l < 2) (hl310 : (3 : Rat) / 10 ≤ l)
    (hS : (5 : Rat) / 8 - l < Spairs) :
    (1 : Rat) / 3 < slowF l + Spairs / 2 := by
  have hq := slowF_ge_quad hl0 hl2
  have hS2 := rat_div_lt_div_of_lt_left (by decide : (0 : Rat) < 2) hS
  have hstep : l / 2 + l * l / 4 + ((5 : Rat) / 8 - l) / 2 < slowF l + Spairs / 2 :=
    rat_lt_of_lt_of_le ((Rat.add_lt_add_left (c := l / 2 + l * l / 4)).mpr hS2)
      ((Rat.add_le_add_right (c := Spairs / 2)).mpr hq)
  have hre : l / 2 + l * l / 4 + ((5 : Rat) / 8 - l) / 2 = (5 : Rat) / 16 + l * l / 4 := by
    have h516 : ((5 : Rat) / 8) / 2 = (5 : Rat) / 16 :=
      rat_frac_div_nat (a := 5) (b := 8) (c := 2) (by omega) (by omega)
    rw [rat_sub_div, h516, Rat.sub_eq_add_neg]
    calc l / 2 + l * l / 4 + ((5 : Rat) / 16 + -(l / 2))
        = (5 : Rat) / 16 + l * l / 4 + (l / 2 + -(l / 2)) := by ac_rfl
      _ = (5 : Rat) / 16 + l * l / 4 := by rw [Rat.add_neg_cancel, Rat.add_zero]
  have hll : (9 : Rat) / 100 ≤ l * l := by
    have h310_nn : (0 : Rat) ≤ (3 : Rat) / 10 := rat_div_nonneg (by decide) (by decide)
    have h1 := Rat.mul_le_mul_of_nonneg_left hl310 h310_nn
    have h2 := Rat.mul_le_mul_of_nonneg_right hl310 hl0
    have h9 : (3 : Rat) / 10 * ((3 : Rat) / 10) = (9 : Rat) / 100 :=
      rat_frac_mul (a := 3) (b := 10) (c := 3) (d := 10) (e := 9) (f := 100) (by omega) (by omega) (by omega) rfl
    rw [h9] at h1; exact Rat.le_trans h1 h2
  have hlow : (1 : Rat) / 3 < (5 : Rat) / 16 + l * l / 4 := by
    have hdiv := rat_div_le_div_of_le_left (by decide : (0 : Rat) < 4) hll
    have h94 : ((9 : Rat) / 100) / 4 = (9 : Rat) / 400 :=
      rat_frac_div_nat (a := 9) (b := 100) (c := 4) (by omega) (by omega)
    rw [h94] at hdiv
    have hadd := (Rat.add_le_add_left (c := (5 : Rat) / 16)).mpr hdiv
    have h134 : (5 : Rat) / 16 + (9 : Rat) / 400 = (134 : Rat) / 400 :=
      rat_frac_add (a := 5) (b := 16) (c := 9) (d := 400) (e := 134) (f := 400) (by omega) (by omega) (by omega) rfl
    rw [h134] at hadd
    exact rat_lt_of_lt_of_le (rat_frac_lt (a := 1) (b := 3) (c := 134) (d := 400) (by omega) (by omega) (by omega)) hadd
  rw [hre] at hstep; exact rat_lt_trans hlow hstep

/-- Slow Pairs Case 3 (`l ≤ 3/10`): `15/16 - 2*l < Spairs` implies `1/3 < slowF l + Spairs / 2`. -/
private theorem slow_pairs_case3 {l Spairs : Rat}
    (hl0 : 0 ≤ l) (hl310 : l ≤ (3 : Rat) / 10)
    (hS : (15 : Rat) / 16 - 2 * l < Spairs) :
    (1 : Rat) / 3 < slowF l + Spairs / 2 := by
  have h310_2 : (3 : Rat) / 10 < 2 := by
    have h : (3 : Rat) / 10 < (2 : Rat) / 1 :=
      rat_frac_lt (a := 3) (b := 10) (c := 2) (d := 1) (by omega) (by omega) (by omega)
    have h21 : (2 : Rat) / 1 = 2 := rat_div_eq_of_eq_mul (by decide) (Rat.mul_one 2).symm
    rwa [h21] at h
  have hl2 : l < 2 := rat_lt_of_le_of_lt hl310 h310_2
  have hq := slowF_ge_quad hl0 hl2
  have hS2 := rat_div_lt_div_of_lt_left (by decide : (0 : Rat) < 2) hS
  have hstep : l / 2 + l * l / 4 + ((15 : Rat) / 16 - 2 * l) / 2 < slowF l + Spairs / 2 :=
    rat_lt_of_lt_of_le ((Rat.add_lt_add_left (c := l / 2 + l * l / 4)).mpr hS2)
      ((Rat.add_le_add_right (c := Spairs / 2)).mpr hq)
  have hre : l / 2 + l * l / 4 + ((15 : Rat) / 16 - 2 * l) / 2 =
      (7 : Rat) / 32 + (1 - l) * (1 - l) / 4 := by
    have hsq : (1 - l) * (1 - l) / 4 = (1 : Rat) / 4 - l / 2 + l * l / 4 := by
      rw [rat_mul_sub, rat_sub_mul, rat_sub_mul, Rat.one_mul, Rat.one_mul, Rat.mul_one]
      have h1 : (1 - l - (l - l * l)) = 1 - 2 * l + l * l := by
        have h2l : l + l = 2 * l := (rat_two_mul l).symm
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        calc 1 + -l + (-l + l * l) = 1 + -(l + l) + l * l := by rw [Rat.neg_add]; ac_rfl
          _ = 1 + -(2 * l) + l * l := by rw [h2l]
      rw [h1, rat_add_div, rat_sub_div]
      have h2l4 : 2 * l / 4 = l / 2 := by
        apply rat_eq_of_mul_eq_mul_right (by decide : (4 : Rat) ≠ 0)
        have h4eq : (4 : Rat) = 2 * 2 := by
          change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul]
        rw [rat_div_mul_cancel (by decide), h4eq, ← Rat.mul_assoc,
            rat_div_mul_cancel (by decide), Rat.mul_comm]
      rw [h2l4]
    have h1532 : ((15 : Rat) / 16) / 2 = (15 : Rat) / 32 :=
      rat_frac_div_nat (a := 15) (b := 16) (c := 2) (by omega) (by omega)
    have hc2 : (7 : Rat) / 32 + (1 : Rat) / 4 = (15 : Rat) / 32 :=
      rat_frac_add (a := 7) (b := 32) (c := 1) (d := 4) (e := 15) (f := 32) (by omega) (by omega) (by omega) rfl
    have hc3 : 2 * l / 2 = l := rat_div_eq_of_eq_mul (by decide) (Rat.mul_comm 2 l)
    have hc4 : l / 2 + -l = -(l / 2) := by
      have h2 : l / 2 + l / 2 = l := by rw [← rat_add_div, ← rat_two_mul, hc3]
      have hcalc : l / 2 + -(l / 2 + l / 2) = -(l / 2) := by
        rw [Rat.neg_add]
        calc l / 2 + (-(l / 2) + -(l / 2)) = (l / 2 + -(l / 2)) + -(l / 2) := by ac_rfl
          _ = -(l / 2) := by rw [Rat.add_neg_cancel, Rat.zero_add]
      rwa [h2] at hcalc
    rw [hsq, rat_sub_div, h1532, hc3]
    simp only [Rat.sub_eq_add_neg]
    calc l / 2 + l * l / 4 + ((15 : Rat) / 32 + -l)
        = (15 : Rat) / 32 + (l / 2 + -l) + l * l / 4 := by ac_rfl
      _ = ((7 : Rat) / 32 + (1 : Rat) / 4) + -(l / 2) + l * l / 4 := by rw [hc2, hc4]
      _ = (7 : Rat) / 32 + ((1 : Rat) / 4 + -(l / 2) + l * l / 4) := by ac_rfl
  have h710_nn : (0 : Rat) ≤ (7 : Rat) / 10 := rat_div_nonneg (by decide) (by decide)
  have h1l : (7 : Rat) / 10 ≤ 1 - l := by
    have h := (Rat.add_le_add_left (c := (1 : Rat))).mpr (Rat.neg_le_neg hl310)
    have hc : (1 : Rat) + -((3 : Rat) / 10) = (7 : Rat) / 10 := by
      have h10 : (7 : Rat) / 10 + (3 : Rat) / 10 = 1 := by
        have h1 : (7 : Rat) / 10 + (3 : Rat) / 10 = (1 : Rat) / 1 :=
          rat_frac_add (a := 7) (b := 10) (c := 3) (d := 10) (e := 1) (f := 1) (by omega) (by omega) (by omega) rfl
        have h11 : (1 : Rat) / 1 = 1 := rat_div_eq_of_eq_mul (by decide) (Rat.mul_one 1).symm
        rwa [h11] at h1
      rw [← h10, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    rw [hc, ← Rat.sub_eq_add_neg] at h; exact h
  have h1l_nn : (0 : Rat) ≤ 1 - l := Rat.le_trans h710_nn h1l
  have hsq_ge : (49 : Rat) / 100 ≤ (1 - l) * (1 - l) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left h1l h710_nn
    have h2 := Rat.mul_le_mul_of_nonneg_right h1l h1l_nn
    have h49 : (7 : Rat) / 10 * ((7 : Rat) / 10) = (49 : Rat) / 100 :=
      rat_frac_mul (a := 7) (b := 10) (c := 7) (d := 10) (e := 49) (f := 100) (by omega) (by omega) (by omega) rfl
    rw [h49] at h1; exact Rat.le_trans h1 h2
  have hlow : (1 : Rat) / 3 < (7 : Rat) / 32 + (1 - l) * (1 - l) / 4 := by
    have hdiv := rat_div_le_div_of_le_left (by decide : (0 : Rat) < 4) hsq_ge
    have h494 : ((49 : Rat) / 100) / 4 = (49 : Rat) / 400 :=
      rat_frac_div_nat (a := 49) (b := 100) (c := 4) (by omega) (by omega)
    rw [h494] at hdiv
    have hadd := (Rat.add_le_add_left (c := (7 : Rat) / 32)).mpr hdiv
    have h273 : (7 : Rat) / 32 + (49 : Rat) / 400 = (273 : Rat) / 800 :=
      rat_frac_add (a := 7) (b := 32) (c := 49) (d := 400) (e := 273) (f := 800) (by omega) (by omega) (by omega) rfl
    rw [h273] at hadd
    exact rat_lt_of_lt_of_le (rat_frac_lt (a := 1) (b := 3) (c := 273) (d := 800) (by omega) (by omega) (by omega)) hadd
  rw [hre] at hstep; exact rat_lt_trans hlow hstep

/-! ### Part 2: Greedy path selection and completeness -/

/-- Sum of `A_i` for `i ∈ [start, stop)` (clamped to `P`). -/
def sumA (I : MixedInput) (ha : I.a < 2 * I.t) (start stop : Nat) : Nat :=
  ((List.range (stop - start)).map (fun k =>
    if h : start + k < I.P then I.A ha ⟨start + k, h⟩ else 0)).sum

private theorem sumA_zero (I : MixedInput) (ha : I.a < 2 * I.t) (start : Nat) :
    I.sumA ha start start = 0 := by
  unfold sumA; simp

private theorem sumA_succ (I : MixedInput) (ha : I.a < 2 * I.t) {start stop : Nat}
    (hle : start ≤ stop) (hlt : stop < I.P) :
    I.sumA ha start (stop + 1) = I.sumA ha start stop + I.A ha ⟨stop, hlt⟩ := by
  unfold sumA
  have heq : stop + 1 - start = (stop - start) + 1 := by omega
  rw [heq, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hidx : start + (stop - start) = stop := by omega
  simp only [hidx, hlt, ↓reduceDIte]

/-- Longest prefix `[cur, stop)` of `[cur, Ppos)` with `sumA cur stop ≤ cap`. -/
def greedyStopAux (I : MixedInput) (ha : I.a < 2 * I.t) (cap cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
      if I.greedyStopAux ha cap cur fuel < I.Ppos ha then
        if I.sumA ha cur (I.greedyStopAux ha cap cur fuel + 1) ≤ cap then
          I.greedyStopAux ha cap cur fuel + 1
        else
          I.greedyStopAux ha cap cur fuel
      else
        I.greedyStopAux ha cap cur fuel

def greedyStop (I : MixedInput) (ha : I.a < 2 * I.t) (cap cur : Nat) : Nat :=
  I.greedyStopAux ha cap cur (I.Ppos ha - cur)

private theorem greedyStopAux_props (I : MixedInput) (ha : I.a < 2 * I.t) (cap cur : Nat)
    (hcur : cur ≤ I.Ppos ha) :
    ∀ fuel : Nat,
      let stop := I.greedyStopAux ha cap cur fuel
      cur ≤ stop ∧ stop ≤ I.Ppos ha ∧ stop ≤ cur + fuel ∧
      I.sumA ha cur stop ≤ cap ∧
      (stop < cur + fuel → stop < I.Ppos ha → cap < I.sumA ha cur (stop + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    dsimp only [greedyStopAux]
    exact ⟨Nat.le_refl _, hcur, Nat.le_refl _, by rw [I.sumA_zero ha]; exact Nat.zero_le _, by omega⟩
  | succ fuel ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    dsimp only [greedyStopAux]
    split
    · rename_i hlt
      split
      · rename_i hle
        refine ⟨by omega, by omega, by omega, hle, ?_⟩
        intro hltf _
        have := h5 (by omega) hlt; omega
      · rename_i hle
        exact ⟨h1, h2, by omega, h4, fun _ _ => by omega⟩
    · rename_i hlt
      exact ⟨h1, h2, by omega, h4, fun _ h => absurd h hlt⟩

private theorem greedyStop_props (I : MixedInput) (ha : I.a < 2 * I.t) (cap cur : Nat)
    (hcur : cur ≤ I.Ppos ha) :
    let stop := I.greedyStop ha cap cur
    cur ≤ stop ∧ stop ≤ I.Ppos ha ∧ I.sumA ha cur stop ≤ cap ∧
    (stop < I.Ppos ha → cap < I.sumA ha cur (stop + 1)) := by
  have h := I.greedyStopAux_props ha cap cur hcur (I.Ppos ha - cur)
  dsimp only [greedyStop]
  refine ⟨h.1, h.2.1, h.2.2.2.1, fun hlt => h.2.2.2.2 (by omega) hlt⟩

/-- Greedy path assignment for the first `m` available guards (`m ≤ M`). -/
def greedyLoop (I : MixedInput) (ha : I.a < 2 * I.t) : Nat → Nat × List (Nat × Nat × Bool)
  | 0 => (0, [])
  | m + 1 =>
      let (cur, ps) := I.greedyLoop ha m
      if hm : m < I.M ha then
        if cur < I.Ppos ha then
          let s_m := I.S ⟨I.G - I.M ha + m, by have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha
          let cap := s_m - (I.R + I.q + I.H)
          let stop := I.greedyStop ha cap cur
          if cur < stop then
            (stop, ps ++ [(cur, stop, false)])
          else
            (cur + 1, ps ++ [(cur, cur + 1, true)])
        else
          (cur, ps)
      else (cur, ps)

/-- Charge of a single closed path `[start, stop)` on available guard `m < M` when `stop < Ppos`. -/
private theorem closed_path_charge_gt_third (I : MixedInput) (ha : I.a < 2 * I.t)
    (h9 : 8 * (I.R + I.q + I.H) ≤ 3 * I.D)
    (m : Fin (I.M ha)) (start stop : Nat)
    (hstart_lt : start < stop) (hstop_lt : stop < I.Ppos ha)
    (hmax : let s_m := I.S ⟨I.G - I.M ha + m.val, by have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha
            s_m - (I.R + I.q + I.H) < I.sumA ha start (stop + 1)) :
    let gIdx : Fin (I.a + I.C) := ⟨I.G - I.M ha + m.val, by have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩
    let term := fun k : Fin (I.a + I.C) =>
      min (((I.D - I.S k ha : Nat) : Rat) / ((I.D + I.S k ha : Nat) : Rat)) ((1 : Rat) / 3)
    (1 : Rat) / 3 < term gIdx +
      finSum (fun k : Fin (stop - start) =>
        term ⟨I.G + 2 * (start + k.val), by have := I.Ppos_le_P ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ +
        term ⟨I.G + 2 * (start + k.val) + 1, by have := I.Ppos_le_P ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩) := by
  intro gIdx term
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have hPpos := I.Ppos_le_P ha
  have hcnt := I.count_identities ha
  have hM := I.M_le_G ha
  have hPH : 0 < I.P + I.H := by omega
  have hav : I.D ≤ 2 * I.S gIdx ha := by
    have h := (I.availGuard_iff ha ⟨I.G - I.M ha + m.val, by omega⟩).mpr (by dsimp only; omega)
    unfold availGuard at h; rw [decide_eq_true_iff] at h; exact h
  have hSg_le : I.S gIdx ha ≤ I.D := Nat.min_le_left _ _
  have hterm_g : term gIdx = slowF (((I.D - I.S gIdx ha : Nat) : Rat) / (I.D : Rat)) :=
    (slowF_eq_min_cost I.D (I.S gIdx ha) I.hD_pos hSg_le hav).symm
  have hterm_A : ∀ (i : Fin I.P),
      term ⟨I.G + 2 * i.val, by omega⟩ = slowF ((I.A ha i : Rat) / (I.D : Rat)) := by
    intro i
    exact (slowF_eq_min_cost I.D _ I.hD_pos (Nat.min_le_left _ _)
      (I.after_guards_ge_half_D ha hPH ⟨I.G + 2 * i.val, by omega⟩ (by dsimp only; omega))).symm
  have hterm_B : ∀ (i : Fin I.P),
      term ⟨I.G + 2 * i.val + 1, by omega⟩ = slowF ((I.B ha i : Rat) / (I.D : Rat)) := by
    intro i
    exact (slowF_eq_min_cost I.D _ I.hD_pos (Nat.min_le_left _ _)
      (I.after_guards_ge_half_D ha hPH ⟨I.G + 2 * i.val + 1, by omega⟩ (by dsimp only; omega))).symm
  let l : Rat := ((I.D - I.S gIdx ha : Nat) : Rat) / (I.D : Rat)
  have hl0 : 0 ≤ l := rat_div_nonneg Rat.natCast_nonneg hDpos
  have hl2 : l < 2 := by
    have h1 : l ≤ 1 := by
      apply rat_le_of_mul_le_mul_right hDpos
      rw [rat_div_mul_cancel (rat_ne_zero_of_pos hDpos), Rat.one_mul]; exact_mod_cast (Nat.sub_le _ _)
    exact rat_lt_of_le_of_lt h1 (by decide)
  have hsum_nat : 5 * I.D < 8 * ((I.D - I.S gIdx ha) + I.sumA ha start (stop + 1)) := by
    dsimp only [gIdx] at hmax ⊢; omega
  have hsumA_fin : (I.sumA ha start stop : Rat) =
      finSum (fun k : Fin (stop - start) => (I.A ha ⟨start + k.val, by omega⟩ : Rat)) := by
    have hgen : ∀ (n : Nat) (hle : start + n ≤ I.P),
        (I.sumA ha start (start + n) : Rat) =
          finSum (fun k : Fin n => (I.A ha ⟨start + k.val, by omega⟩ : Rat)) := by
      intro n
      induction n with
      | zero => intro _; rw [Nat.add_zero, I.sumA_zero ha]; rfl
      | succ n ih =>
        intro hle
        rw [← Nat.add_assoc, I.sumA_succ ha (by omega) (by omega), Rat.natCast_add,
            ih (by omega), finSum_snoc]
    have h := hgen (stop - start) (by omega)
    have heq : start + (stop - start) = stop := by omega
    exact (congrArg (fun x => (I.sumA ha start x : Rat)) heq).symm.trans h
  have hsum_gt_58 : (5 : Rat) / 8 < l +
      finSum (fun k : Fin (stop - start) => (I.A ha ⟨start + k.val, by omega⟩ : Rat) / (I.D : Rat)) +
      (I.A ha ⟨stop, by omega⟩ : Rat) / (I.D : Rat) := by
    have h1 : ((5 * I.D : Nat) : Rat) < ((8 * ((I.D - I.S gIdx ha) + I.sumA ha start (stop + 1)) : Nat) : Rat) := by
      exact_mod_cast hsum_nat
    rw [I.sumA_succ ha (by omega) (by omega)] at h1
    rw [Rat.natCast_mul 5 I.D, Rat.natCast_mul 8, Rat.natCast_add, Rat.natCast_add, hsumA_fin] at h1
    rw [finSum_div_const]
    apply rat_lt_of_mul_lt_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 8) hDpos)
    rw [← Rat.mul_assoc ((5 : Rat) / 8), rat_div_mul_cancel (by decide),
        Rat.add_mul, Rat.add_mul]
    simp only [l]
    rw [Rat.mul_comm (8 : Rat) (I.D : Rat), ← Rat.mul_assoc _ (I.D : Rat), ← Rat.mul_assoc _ (I.D : Rat),
        ← Rat.mul_assoc _ (I.D : Rat),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDpos),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDpos),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDpos),
        ← Rat.add_mul, ← Rat.add_mul, Rat.mul_comm _ (8 : Rat), Rat.add_assoc]
    exact h1
  have hA_lt2 : ∀ i : Fin I.P, (I.A ha i : Rat) / (I.D : Rat) < 2 := fun i => by
    have h1 : (I.A ha i : Rat) / (I.D : Rat) ≤ 1 := by
      apply rat_le_of_mul_le_mul_right hDpos
      rw [rat_div_mul_cancel (rat_ne_zero_of_pos hDpos), Rat.one_mul]; exact_mod_cast (Nat.sub_le _ _)
    exact rat_lt_of_le_of_lt h1 (by decide)
  have hB_lt2 : ∀ i : Fin I.P, (I.B ha i : Rat) / (I.D : Rat) < 2 := fun i => by
    have h1 : (I.B ha i : Rat) / (I.D : Rat) ≤ 1 := by
      apply rat_le_of_mul_le_mul_right hDpos
      rw [rat_div_mul_cancel (rat_ne_zero_of_pos hDpos), Rat.one_mul]; exact_mod_cast (Nat.sub_le _ _)
    exact rat_lt_of_le_of_lt h1 (by decide)
  -- Abstract `aF, bF, pF : Nat → Rat` to avoid `whnf` unfolding `I.S` under `finSum_congr_len`
  let aF : Nat → Rat := fun j => if h : j < I.P then (I.A ha ⟨j, h⟩ : Rat) / (I.D : Rat) else 0
  let bF : Nat → Rat := fun j => if h : j < I.P then (I.B ha ⟨j, h⟩ : Rat) / (I.D : Rat) else 0
  let pF : Nat → Rat := fun j =>
    if h : I.G + 2 * j + 1 < I.a + I.C then
      term ⟨I.G + 2 * j, by omega⟩ + term ⟨I.G + 2 * j + 1, h⟩
    else 0
  have haF_eq : ∀ (k : Fin (stop - start)), (I.A ha ⟨start + k.val, by omega⟩ : Rat) / (I.D : Rat) = aF (start + k.val) :=
    fun k => by dsimp only [aF]; rw [dite_eq_left (by omega)]
  have hpF_eq : finSum (fun k : Fin (stop - start) =>
      term ⟨I.G + 2 * (start + k.val), by omega⟩ + term ⟨I.G + 2 * (start + k.val) + 1, by omega⟩) =
      finSum (fun k : Fin (stop - start) => pF (start + k.val)) :=
    finSum_congr_eq (fun k => by dsimp only [pF]; rw [dite_eq_left (by omega)])
  by_cases hlen1 : stop = start + 1
  · subst hlen1
    have hsub1 : start + 1 - start = 1 := by omega
    rw [hterm_g, hpF_eq]
    have hfs1 : finSum (fun k : Fin (start + 1 - start) => pF (start + k.val)) =
        slowF ((I.A ha ⟨start, by omega⟩ : Rat) / (I.D : Rat)) +
        slowF ((I.B ha ⟨start, by omega⟩ : Rat) / (I.D : Rat)) := by
      rw [finSum_congr_len hsub1 (f1 := fun k : Fin (start + 1 - start) => pF (start + k.val))
            (f2 := fun k : Fin 1 => pF (start + k.val)) (fun _ => rfl), finSum_one]
      dsimp only [pF]; rw [dite_eq_left (by omega)]
      have hf1 : (⟨I.G + 2 * (start + (⟨0, by omega⟩ : Fin 1).val), by omega⟩ : Fin (I.a + I.C)) =
          ⟨I.G + 2 * start, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hf2 : (⟨I.G + 2 * (start + (⟨0, by omega⟩ : Fin 1).val) + 1, by omega⟩ : Fin (I.a + I.C)) =
          ⟨I.G + 2 * start + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hf1, hf2, hterm_A ⟨start, by omega⟩, hterm_B ⟨start, by omega⟩]
    rw [hfs1, ← Rat.add_assoc]
    have hA_eq : finSum (fun k : Fin (start + 1 - start) => (I.A ha ⟨start + k.val, by omega⟩ : Rat) / (I.D : Rat)) =
        (I.A ha ⟨start, by omega⟩ : Rat) / (I.D : Rat) := by
      rw [finSum_congr_eq haF_eq,
          finSum_congr_len hsub1 (f1 := fun k : Fin (start + 1 - start) => aF (start + k.val))
            (f2 := fun k : Fin 1 => aF (start + k.val)) (fun _ => rfl), finSum_one]
      dsimp only [aF]; rw [dite_eq_left (by omega)]; rfl
    rw [hA_eq] at hsum_gt_58
    have hAB : (I.A ha ⟨start + 1, by omega⟩ : Rat) / (I.D : Rat) ≤
        (I.B ha ⟨start, by omega⟩ : Rat) / (I.D : Rat) :=
      rat_div_le_div_of_le_left hDpos (by exact_mod_cast I.A_succ_le_B ha ⟨start, by omega⟩ ⟨start + 1, by omega⟩ (by dsimp only; omega))
    exact slow_pairs_case1 hl2 (hA_lt2 _) (hB_lt2 _)
      (rat_lt_of_lt_of_le hsum_gt_58 ((Rat.add_le_add_left (c := l + (I.A ha ⟨start, by omega⟩ : Rat) / (I.D : Rat))).mpr hAB))
  · have hlen2 : 2 ≤ stop - start := by omega
    let Spairs : Rat := finSum (fun k : Fin (stop - start) => aF (start + k.val) + bF (start + k.val))
    have hpair_ge : Spairs / 2 ≤ finSum (fun k : Fin (stop - start) =>
        term ⟨I.G + 2 * (start + k.val), by omega⟩ + term ⟨I.G + 2 * (start + k.val) + 1, by omega⟩) := by
      dsimp only [Spairs]
      rw [← finSum_div_const]
      apply finSum_le; intro k
      dsimp only [aF, bF]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      rw [hterm_A ⟨start + k.val, by omega⟩, hterm_B ⟨start + k.val, by omega⟩, rat_add_div]
      exact rat_add_le_add
        (slowF_ge_half (rat_div_nonneg Rat.natCast_nonneg hDpos) (hA_lt2 _))
        (slowF_ge_half (rat_div_nonneg Rat.natCast_nonneg hDpos) (hB_lt2 _))
    have hB_ge : finSum (fun k : Fin (stop - start - 1) => aF (start + 1 + k.val)) + aF stop ≤
        finSum (fun k : Fin (stop - start) => bF (start + k.val)) := by
      have hlen_eq : stop - start = (stop - start - 1) + 1 := by omega
      rw [finSum_congr_len hlen_eq (f1 := fun k : Fin (stop - start) => bF (start + k.val))
            (f2 := fun k : Fin ((stop - start - 1) + 1) => bF (start + k.val)) (fun _ => rfl), finSum_snoc]
      apply rat_add_le_add
      · apply finSum_le; intro k
        dsimp only [aF, bF]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        exact rat_div_le_div_of_le_left hDpos
          (by exact_mod_cast I.A_succ_le_B ha ⟨start + k.val, by omega⟩ ⟨start + 1 + k.val, by omega⟩ (by dsimp only; omega))
      · dsimp only [aF, bF]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        exact rat_div_le_div_of_le_left hDpos
          (by exact_mod_cast I.A_succ_le_B ha ⟨start + (stop - start - 1), by omega⟩ ⟨stop, by omega⟩ (by dsimp only; omega))
    have hSpairs_eq : Spairs =
        finSum (fun k : Fin (stop - start) => aF (start + k.val)) +
        finSum (fun k : Fin (stop - start) => bF (start + k.val)) := by
      dsimp only [Spairs]; exact finSum_add _ _
    have hsum_aF : (5 : Rat) / 8 < l +
        finSum (fun k : Fin (stop - start) => aF (start + k.val)) + aF stop := by
      rw [← finSum_congr_eq haF_eq]
      have haStop : aF stop = (I.A ha ⟨stop, by omega⟩ : Rat) / (I.D : Rat) := by
        dsimp only [aF]; rw [dite_eq_left (by omega)]
      rwa [haStop]
    have h58_l : (5 : Rat) / 8 - l <
        finSum (fun k : Fin (stop - start) => aF (start + k.val)) + aF stop := by
      have h := (Rat.add_lt_add_left (c := -l)).mpr hsum_aF
      rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h
      rwa [Rat.add_comm (-l), ← Rat.sub_eq_add_neg] at h
    rw [hterm_g]
    by_cases hl310 : (3 : Rat) / 10 ≤ l
    · have hnn : (0 : Rat) ≤ finSum (fun k : Fin (stop - start - 1) => aF (start + 1 + k.val)) :=
        finSum_nonneg (fun k => by dsimp only [aF]; rw [dite_eq_left (by omega)]; exact rat_div_nonneg Rat.natCast_nonneg hDpos)
      have hB_ge_a : aF stop ≤ finSum (fun k : Fin (stop - start) => bF (start + k.val)) := by
        have h := (Rat.add_le_add_right (c := aF stop)).mpr hnn
        rw [Rat.zero_add] at h; exact Rat.le_trans h hB_ge
      have hS_gt : (5 : Rat) / 8 - l < Spairs := by
        rw [hSpairs_eq]; exact rat_lt_of_lt_of_le h58_l ((Rat.add_le_add_left).mpr hB_ge_a)
      exact rat_lt_of_lt_of_le (slow_pairs_case2 hl0 hl2 hl310 hS_gt)
        ((Rat.add_le_add_left (c := slowF l)).mpr hpair_ge)
    · have hl_le : l ≤ (3 : Rat) / 10 := Rat.le_of_lt (Rat.not_le.mp hl310)
      let Stail : Rat := finSum (fun k : Fin (stop - start - 1) => aF (start + 1 + k.val))
      have hA_split : finSum (fun k : Fin (stop - start) => aF (start + k.val)) = aF start + Stail := by
        rw [finSum_split (k := 1) (by omega), finSum_one]
        congr 1
        apply finSum_congr_eq; intro k; congr 1; dsimp only; omega
      have ha1_le_l : aF start ≤ l := by
        dsimp only [aF]; rw [dite_eq_left (by omega)]
        have hS := I.s_sorted ⟨I.dOff + gIdx.val, by have := I.dOff_add_a; have := I.C_le_t ha; omega⟩
          ⟨I.dOff + (I.G + 2 * start), by have := I.dOff_add_a; have := I.C_le_t ha; omega⟩
          (by dsimp only [gIdx]; omega)
        have hnat : I.A ha ⟨start, by omega⟩ ≤ I.D - I.S gIdx ha := by
          unfold A S at *; dsimp only [gIdx] at *; omega
        exact rat_div_le_div_of_le_left hDpos (by exact_mod_cast hnat)
      have hastar_le : aF stop ≤ Stail := by
        dsimp only [Stail]
        rw [finSum_split (k := 1) (by omega), finSum_one]
        have h1 : aF stop ≤ aF (start + 1 + 0) := by
          dsimp only [aF]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
          exact rat_div_le_div_of_le_left hDpos
            (by exact_mod_cast I.A_nonincreasing ha ⟨start + 1 + 0, by omega⟩ ⟨stop, by omega⟩ (by dsimp only; omega))
        have h2 : (0 : Rat) ≤ finSum (fun k : Fin (stop - start - 1 - 1) => aF (start + 1 + (1 + k.val))) :=
          finSum_nonneg (fun k => by dsimp only [aF]; rw [dite_eq_left (by omega)]; exact rat_div_nonneg Rat.natCast_nonneg hDpos)
        have h := rat_add_le_add h1 h2; rwa [Rat.add_zero] at h
      have hStail_gt : ((5 : Rat) / 8 - 2 * l) / 2 < Stail := by
        rw [hA_split] at hsum_aF
        have hle := (Rat.add_le_add_right (c := aF stop)).mpr
          ((Rat.add_le_add_left (c := l)).mpr ((Rat.add_le_add_right (c := Stail)).mpr ha1_le_l))
        have hsub := (Rat.add_lt_add_left (c := -(2 * l))).mpr (rat_lt_of_lt_of_le hsum_aF hle)
        have hc : -(2 * l) + (l + (l + Stail) + aF stop) = Stail + aF stop := by
          rw [rat_two_mul l]
          calc -(l + l) + (l + (l + Stail) + aF stop)
              = (-(l + l) + (l + l)) + (Stail + aF stop) := by ac_rfl
            _ = Stail + aF stop := by rw [Rat.neg_add_cancel, Rat.zero_add]
        rw [hc, Rat.add_comm (-(2 * l)), ← Rat.sub_eq_add_neg] at hsub
        have h2S : (5 : Rat) / 8 - 2 * l < 2 * Stail := by
          rw [rat_two_mul Stail]; exact rat_lt_of_lt_of_le hsub ((Rat.add_le_add_left (c := Stail)).mpr hastar_le)
        have h := rat_div_lt_div_of_lt_left (by decide : (0 : Rat) < 2) h2S
        have h2d : 2 * Stail / 2 = Stail := rat_div_eq_of_eq_mul (by decide) (Rat.mul_comm 2 Stail)
        rwa [h2d] at h
      have hS_gt : (15 : Rat) / 16 - 2 * l < Spairs := by
        have hadd := rat_lt_of_lt_of_le ((Rat.add_lt_add_right (c := ((5 : Rat) / 8 - 2 * l) / 2)).mpr h58_l)
          (Rat.le_of_lt ((Rat.add_lt_add_left).mpr hStail_gt))
        have hre : (5 : Rat) / 8 - l + ((5 : Rat) / 8 - 2 * l) / 2 = (15 : Rat) / 16 - 2 * l := by
          have h516 : ((5 : Rat) / 8) / 2 = (5 : Rat) / 16 :=
            rat_frac_div_nat (a := 5) (b := 8) (c := 2) (by omega) (by omega)
          have hc2 : (5 : Rat) / 8 + (5 : Rat) / 16 = (15 : Rat) / 16 :=
            rat_frac_add (a := 5) (b := 8) (c := 5) (d := 16) (e := 15) (f := 16) (by omega) (by omega) (by omega) rfl
          have hc3 : 2 * l / 2 = l := rat_div_eq_of_eq_mul (by decide) (Rat.mul_comm 2 l)
          have hc4 : -l + -l = -(2 * l) := by rw [rat_two_mul, Rat.neg_add]
          rw [rat_sub_div, h516, hc3]; simp only [Rat.sub_eq_add_neg]
          calc (5 : Rat) / 8 + -l + ((5 : Rat) / 16 + -l)
              = ((5 : Rat) / 8 + (5 : Rat) / 16) + (-l + -l) := by ac_rfl
            _ = (15 : Rat) / 16 + -(2 * l) := by rw [hc2, hc4]
        rw [hre] at hadd
        have hSp_ge : finSum (fun k : Fin (stop - start) => aF (start + k.val)) + aF stop + Stail ≤ Spairs := by
          rw [hSpairs_eq]
          have hre2 : finSum (fun k : Fin (stop - start) => aF (start + k.val)) + aF stop + Stail =
              finSum (fun k : Fin (stop - start) => aF (start + k.val)) + (Stail + aF stop) := by ac_rfl
          rw [hre2]; exact (Rat.add_le_add_left).mpr hB_ge
        exact rat_lt_of_lt_of_le hadd hSp_ge
      exact rat_lt_of_lt_of_le (slow_pairs_case3 hl0 hl_le hS_gt)
        ((Rat.add_le_add_left (c := slowF l)).mpr hpair_ge)

/-- Structural invariants of `greedyLoop m` for `m ≤ M`. -/
private theorem greedyLoop_invariants (I : MixedInput) (ha : I.a < 2 * I.t) :
    ∀ m : Nat, m ≤ I.M ha →
      let cur := (I.greedyLoop ha m).1
      let ps := (I.greedyLoop ha m).2
      cur ≤ I.Ppos ha ∧ ps.length ≤ m ∧
      (∀ p ∈ ps, p.1 < p.2.1 ∧ p.2.1 ≤ cur) ∧
      (∀ (idx : Nat) (hidx : idx < ps.length) (hM : idx < I.M ha),
        let p := ps[idx]
        (p.2.2 = true → p.2.1 = p.1 + 1) ∧
        (p.2.2 = false → I.sumA ha p.1 p.2.1 ≤
          I.S ⟨I.G - I.M ha + idx, by have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha -
            (I.R + I.q + I.H))) ∧
      (cur < I.Ppos ha → ps.length = m ∧
        ∀ (idx : Nat) (hidx : idx < ps.length) (hM : idx < I.M ha),
          let p := ps[idx]
          I.S ⟨I.G - I.M ha + idx, by have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha -
            (I.R + I.q + I.H) < I.sumA ha p.1 (p.2.1 + 1)) ∧
      (∀ (idx : Nat) (hidx : idx < ps.length),
        if idx = 0 then ps[idx].1 = 0 else ps[idx].1 = ps[idx - 1].2.1) ∧
      (ps = [] ∧ cur = 0 ∨ ∃ h : 0 < ps.length, ps[ps.length - 1].2.1 = cur) := by
  intro m
  induction m with
  | zero =>
    intro _
    dsimp only [greedyLoop]
    refine ⟨Nat.zero_le _, Nat.le_refl _, (fun _ h => by cases h),
      (fun _ h _ => by simp at h), (fun _ => ⟨rfl, (fun _ h _ => by simp at h)⟩),
      (fun _ h => by simp at h), Or.inl ⟨rfl, rfl⟩⟩
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨hcur, hlen, hmem, hspec, hfail, hchain, hlast⟩
    have hm_lt : m < I.M ha := by omega
    have hM := I.M_le_G ha
    have hG_le : I.G ≤ I.a + I.C := by have := (I.count_identities ha).2.2.2.2.1; omega
    have hext_chain : ∀ (next : Nat) (isSp : Bool) (idx : Nat)
        (hidx : idx < ((I.greedyLoop ha m).2 ++ [((I.greedyLoop ha m).1, next, isSp)]).length),
        if idx = 0 then ((I.greedyLoop ha m).2 ++ [((I.greedyLoop ha m).1, next, isSp)])[idx].1 = 0
        else ((I.greedyLoop ha m).2 ++ [((I.greedyLoop ha m).1, next, isSp)])[idx].1 =
          ((I.greedyLoop ha m).2 ++ [((I.greedyLoop ha m).1, next, isSp)])[idx - 1].2.1 := by
      intro next isSp idx hidx
      have hlt' : idx < (I.greedyLoop ha m).2.length + 1 := by simp at hidx; exact hidx
      by_cases hlti : idx < (I.greedyLoop ha m).2.length
      · rw [List.getElem_append_left hlti]
        have hc := hchain idx hlti
        by_cases h0 : idx = 0
        · simp only [h0, ↓reduceIte] at hc ⊢; exact hc
        · simp only [h0, ↓reduceIte] at hc ⊢
          rw [List.getElem_append_left (by omega)]; exact hc
      · have heqi : idx = (I.greedyLoop ha m).2.length := by omega
        have hget : ((I.greedyLoop ha m).2 ++ [((I.greedyLoop ha m).1, next, isSp)])[idx] =
            ((I.greedyLoop ha m).1, next, isSp) := by
          rw [List.getElem_append_right (by omega)]; simp [heqi]
        rw [hget]
        by_cases h0 : idx = 0
        · simp only [h0, ↓reduceIte]
          have hps0 : (I.greedyLoop ha m).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          rcases hlast with ⟨_, hc0⟩ | ⟨hpos, _⟩
          · exact hc0
          · rw [hps0] at hpos; simp at hpos
        · simp only [h0, ↓reduceIte]
          rw [List.getElem_append_left (by omega)]
          rcases hlast with ⟨hps0, _⟩ | ⟨_, hl⟩
          · rw [hps0] at heqi; simp at heqi; omega
          · have heq1 : idx - 1 = (I.greedyLoop ha m).2.length - 1 := by omega
            simp only [heq1]; exact hl.symm
    dsimp only [greedyLoop]
    simp only [hm_lt, ↓reduceDIte]
    split
    · rename_i hlt
      rcases hfail hlt with ⟨hlen_eq, hmax_prev⟩
      let cap := I.S ⟨I.G - I.M ha + m, by omega⟩ ha - (I.R + I.q + I.H)
      let stop := I.greedyStop ha cap (I.greedyLoop ha m).1
      have hsp := I.greedyStop_props ha cap (I.greedyLoop ha m).1 hcur
      split
      · rename_i hord
        refine ⟨hsp.2.1, by simp [hlen_eq], ?_, ?_, ?_, hext_chain stop false, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · have := hmem p hp; omega
          · simp only [List.mem_singleton] at hp; subst hp; dsimp only; omega
        · intro idx hidx hidxM
          have hlt' : idx < (I.greedyLoop ha m).2.length + 1 := by simp at hidx; exact hidx
          by_cases hlti : idx < (I.greedyLoop ha m).2.length
          · rw [List.getElem_append_left hlti]; exact hspec idx hlti hidxM
          · have heqi : idx = (I.greedyLoop ha m).2.length := by omega
            have hget : ((I.greedyLoop ha m).2 ++ [((I.greedyLoop ha m).1, stop, false)])[idx] =
                ((I.greedyLoop ha m).1, stop, false) := by
              rw [List.getElem_append_right (by omega)]; simp [heqi]
            dsimp only; rw [hget]
            refine ⟨(fun h => by cases h), fun _ => ?_⟩
            have hfin : (⟨I.G - I.M ha + idx, by omega⟩ : Fin (I.a + I.C)) =
                ⟨I.G - I.M ha + m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hfin]; exact hsp.2.2.1
        · intro hstop_lt
          refine ⟨by simp [hlen_eq], fun idx hidx hidxM => ?_⟩
          have hlt' : idx < (I.greedyLoop ha m).2.length + 1 := by simp at hidx; exact hidx
          by_cases hlti : idx < (I.greedyLoop ha m).2.length
          · rw [List.getElem_append_left hlti]; exact hmax_prev idx hlti hidxM
          · have heqi : idx = (I.greedyLoop ha m).2.length := by omega
            have hget : ((I.greedyLoop ha m).2 ++ [((I.greedyLoop ha m).1, stop, false)])[idx] =
                ((I.greedyLoop ha m).1, stop, false) := by
              rw [List.getElem_append_right (by omega)]; simp [heqi]
            dsimp only; rw [hget]
            have hfin : (⟨I.G - I.M ha + idx, by omega⟩ : Fin (I.a + I.C)) =
                ⟨I.G - I.M ha + m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hfin]; exact hsp.2.2.2 hstop_lt
        · right; refine ⟨by simp, ?_⟩
          rw [List.getElem_append_right (by simp)]; simp
      · rename_i hord
        have hstop_eq : I.greedyStop ha cap (I.greedyLoop ha m).1 = (I.greedyLoop ha m).1 := by
          have hle1 := hsp.1
          dsimp only [cap] at hord hle1 ⊢; omega
        have hcap_lt : cap < I.A ha ⟨(I.greedyLoop ha m).1, by have := I.Ppos_le_P ha; omega⟩ := by
          have h := hsp.2.2.2 (by rw [hstop_eq]; exact hlt)
          rw [hstop_eq, I.sumA_succ ha (Nat.le_refl _) (by have := I.Ppos_le_P ha; omega),
              I.sumA_zero ha, Nat.zero_add] at h
          exact h
        refine ⟨by omega, by simp [hlen_eq], ?_, ?_, ?_, hext_chain ((I.greedyLoop ha m).1 + 1) true, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · have := hmem p hp; omega
          · simp only [List.mem_singleton] at hp; subst hp; dsimp only; omega
        · intro idx hidx hidxM
          have hlt' : idx < (I.greedyLoop ha m).2.length + 1 := by simp at hidx; exact hidx
          by_cases hlti : idx < (I.greedyLoop ha m).2.length
          · rw [List.getElem_append_left hlti]; exact hspec idx hlti hidxM
          · have heqi : idx = (I.greedyLoop ha m).2.length := by omega
            have hget : ((I.greedyLoop ha m).2 ++ [((I.greedyLoop ha m).1, (I.greedyLoop ha m).1 + 1, true)])[idx] =
                ((I.greedyLoop ha m).1, (I.greedyLoop ha m).1 + 1, true) := by
              rw [List.getElem_append_right (by omega)]; simp [heqi]
            dsimp only; rw [hget]; exact ⟨fun _ => rfl, (fun h => by cases h)⟩
        · intro hcur1_lt
          refine ⟨by simp [hlen_eq], fun idx hidx hidxM => ?_⟩
          have hlt' : idx < (I.greedyLoop ha m).2.length + 1 := by simp at hidx; exact hidx
          by_cases hlti : idx < (I.greedyLoop ha m).2.length
          · rw [List.getElem_append_left hlti]; exact hmax_prev idx hlti hidxM
          · have heqi : idx = (I.greedyLoop ha m).2.length := by omega
            have hget : ((I.greedyLoop ha m).2 ++ [((I.greedyLoop ha m).1, (I.greedyLoop ha m).1 + 1, true)])[idx] =
                ((I.greedyLoop ha m).1, (I.greedyLoop ha m).1 + 1, true) := by
              rw [List.getElem_append_right (by omega)]; simp [heqi]
            dsimp only; rw [hget]; dsimp only
            have hfin : (⟨I.G - I.M ha + idx, by omega⟩ : Fin (I.a + I.C)) =
                ⟨I.G - I.M ha + m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hfin, I.sumA_succ ha (by omega) (by have := I.Ppos_le_P ha; omega),
                I.sumA_succ ha (Nat.le_refl _) (by have := I.Ppos_le_P ha; omega),
                I.sumA_zero ha, Nat.zero_add]
            dsimp only [cap] at hcap_lt; omega
        · right; refine ⟨by simp, ?_⟩
          rw [List.getElem_append_right (by simp)]; simp
    · rename_i hlt
      exact ⟨hcur, Nat.le_trans hlen (Nat.le_succ m), hmem, hspec, fun h => absurd h hlt, hchain, hlast⟩

/-- The greedy loop covers all `Ppos` positive pairs when `M < Ppos`. -/
theorem greedyLoop_complete (I : MixedInput) (ha : I.a < 2 * I.t) (hMP : I.M ha < I.Ppos ha) :
    (I.greedyLoop ha (I.M ha)).1 = I.Ppos ha := by
  have hinv := I.greedyLoop_invariants ha (I.M ha) (Nat.le_refl _)
  rcases hinv with ⟨hcur_le, _, hmem, _, hfail, hchain, hlast⟩
  by_cases heq : (I.greedyLoop ha (I.M ha)).1 = I.Ppos ha
  · exact heq
  · exfalso
    have hcur_lt : (I.greedyLoop ha (I.M ha)).1 < I.Ppos ha := by omega
    rcases hfail hcur_lt with ⟨hlen_eq, hmax⟩
    let cur := (I.greedyLoop ha (I.M ha)).1
    let ps := (I.greedyLoop ha (I.M ha)).2
    have hps_len : ps.length = I.M ha := hlen_eq
    have hPpos_le := I.Ppos_le_P ha
    have h9 := I.eq9 ha (by omega : I.M ha < I.P)
    have hcnt := I.count_identities ha
    have hM := I.M_le_G ha
    have hPH : 0 < I.P + I.H := by omega
    have h5 := I.eq5 ha (I.C_eq_C0_of_P_add_H_pos hPH)
    let term : Fin (I.a + I.C) → Rat := fun k =>
      min (((I.D - I.S k ha : Nat) : Rat) / ((I.D + I.S k ha : Nat) : Rat)) ((1 : Rat) / 3)
    -- Plain `Nat → Rat` wrapper to avoid `whnf` unfolding `I.S` inside `finSum_congr_len`
    let tF : Nat → Rat := fun j => if h : j < I.a + I.C then term ⟨j, h⟩ else 0
    have htF_eq : ∀ (j : Nat) (hj : j < I.a + I.C), term ⟨j, hj⟩ = tF j := fun j hj => by
      dsimp only [tF]; rw [dite_eq_left hj]
    have hterm_nn : ∀ k, 0 ≤ term k := fun k => by
      dsimp only [term]
      have h1 : (0 : Rat) ≤ ((I.D - I.S k ha : Nat) : Rat) / ((I.D + I.S k ha : Nat) : Rat) :=
        rat_div_nonneg Rat.natCast_nonneg (rat_natCast_pos (by have := I.hD_pos; omega))
      change 0 ≤ if _ ≤ _ then _ else _
      split
      · exact h1
      · exact rat_div_nonneg (by decide) (by decide)
    have hpart1 : ((I.G - I.M ha : Nat) : Rat) / 3 =
        finSum (fun k : Fin (I.G - I.M ha) => tF k.val) := by
      rw [show ((I.G - I.M ha : Nat) : Rat) / 3 = finSum (fun _ : Fin (I.G - I.M ha) => (1 : Rat) / 3) by
        rw [finSum_const, rat_mul_div_assoc, Rat.mul_one]]
      apply finSum_congr_eq; intro k
      rw [← htF_eq k.val (by omega)]
      have hnot : I.availGuard ha ⟨k.val, by omega⟩ = false := by
        cases h : I.availGuard ha ⟨k.val, by omega⟩ with
        | false => rfl
        | true => have := (I.availGuard_iff ha ⟨k.val, by omega⟩).mp h; dsimp only at this; omega
      have hlt : 2 * I.S ⟨k.val, by omega⟩ ha < I.D := by
        unfold availGuard at hnot; rw [decide_eq_false_iff_not] at hnot; dsimp only at hnot; omega
      have h13 : (1 : Rat) / 3 ≤ ((I.D - I.S ⟨k.val, by omega⟩ ha : Nat) : Rat) /
          ((I.D + I.S ⟨k.val, by omega⟩ ha : Nat) : Rat) := by
        have hDS : (0 : Rat) < ((I.D + I.S ⟨k.val, by omega⟩ ha : Nat) : Rat) :=
          rat_natCast_pos (by have := I.hD_pos; omega)
        apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 3) hDS)
        rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide), Rat.one_mul,
            Rat.mul_comm (3 : Rat), ← Rat.mul_assoc _ ((I.D + I.S ⟨k.val, by omega⟩ ha : Nat) : Rat),
            rat_div_mul_cancel (rat_ne_zero_of_pos hDS)]
        have hnat : I.D + I.S ⟨k.val, by omega⟩ ha ≤ (I.D - I.S ⟨k.val, by omega⟩ ha) * 3 := by omega
        have hcast : ((I.D + I.S ⟨k.val, by omega⟩ ha : Nat) : Rat) ≤
            (((I.D - I.S ⟨k.val, by omega⟩ ha) * 3 : Nat) : Rat) := by exact_mod_cast hnat
        rwa [Rat.natCast_mul _ 3] at hcast
      dsimp only [term]
      change (1 : Rat) / 3 = if _ ≤ _ then _ else _
      split
      · rename_i h; exact Rat.le_antisymm h13 h
      · rfl
    have hpart2 : ((I.M ha : Nat) : Rat) / 3 ≤
        finSum (fun k : Fin (I.M ha) => tF (I.G - I.M ha + k.val)) +
        finSum (fun k : Fin (2 * cur) => tF (I.G + k.val)) := by
      have hind : ∀ m : Nat, (hm : m ≤ I.M ha) →
          let endM : Nat := if h0 : m = 0 then 0 else (ps[m - 1]'(by omega)).2.1
          (m : Rat) / 3 ≤
            finSum (fun k : Fin m => tF (I.G - I.M ha + k.val)) +
            finSum (fun k : Fin (2 * endM) => tF (I.G + k.val)) := by
        intro m
        induction m with
        | zero =>
          intro _; dsimp only; rw [finSum_zero, finSum_zero, Rat.add_zero]
          have : ((0 : Nat) : Rat) / 3 = 0 := by change (0 : Rat) / 3 = 0; rw [Rat.div_def, Rat.zero_mul]
          rw [this]; exact Rat.le_refl
        | succ m ihm =>
          intro hm
          have hprev := ihm (by omega)
          let p := ps[m]'(by omega)
          have hp_lt := hmem p (List.getElem_mem (by omega))
          have hp_max := hmax m (by omega) (by omega)
          have hstart_eq : p.1 = (if h0 : m = 0 then 0 else (ps[m - 1]'(by omega)).2.1) := by
            have hc := hchain m (by omega)
            by_cases h0 : m = 0
            · subst h0; simp only [↓reduceIte] at hc; simp only [↓reduceDIte]; dsimp only [p, ps]; exact hc
            · simp only [h0, ↓reduceIte] at hc; simp only [h0, ↓reduceDIte]; dsimp only [p, ps]; exact hc
          have hch := I.closed_path_charge_gt_third ha h9 ⟨m, by omega⟩ p.1 p.2.1
            hp_lt.1 (by omega) hp_max
          have hch_tF : (1 : Rat) / 3 < tF (I.G - I.M ha + m) +
              finSum (fun k : Fin (p.2.1 - p.1) =>
                tF (I.G + 2 * (p.1 + k.val)) + tF (I.G + 2 * (p.1 + k.val) + 1)) := by
            rw [← htF_eq (I.G - I.M ha + m) (by omega)]
            have hcongr : finSum (fun k : Fin (p.2.1 - p.1) =>
                tF (I.G + 2 * (p.1 + k.val)) + tF (I.G + 2 * (p.1 + k.val) + 1)) =
                finSum (fun k : Fin (p.2.1 - p.1) =>
                  term ⟨I.G + 2 * (p.1 + k.val), by omega⟩ +
                  term ⟨I.G + 2 * (p.1 + k.val) + 1, by omega⟩) :=
              finSum_congr_eq (fun k => by rw [← htF_eq _ (by omega), ← htF_eq _ (by omega)])
            rw [hcongr]; exact hch
          have hpair_split := finSum_two_split tF I.G p.1 p.2.1 (by omega)
          dsimp only
          have hm1 : (if h0 : m + 1 = 0 then 0 else (ps[m + 1 - 1]'(by omega)).2.1) = p.2.1 := by
            rw [dite_eq_right (Nat.add_one_ne_zero m)]; rfl
          rw [hm1, finSum_snoc, hpair_split]
          have hstep_m : ((m + 1 : Nat) : Rat) / 3 = (m : Rat) / 3 + (1 : Rat) / 3 := by
            rw [Rat.natCast_add, rat_add_div]; rfl
          dsimp only at hprev
          rw [← hstart_eq] at hprev
          rw [hstep_m]
          have hadd := rat_add_le_add hprev (Rat.le_of_lt hch_tF)
          rwa [rat_add_interchange] at hadd
      have hM_res := hind (I.M ha) (Nat.le_refl _)
      have hend_eq : (if h0 : I.M ha = 0 then 0 else (ps[I.M ha - 1]'(by omega)).2.1) = cur := by
        by_cases h0 : I.M ha = 0
        · simp only [h0, ↓reduceDIte]
          have hps0 : (I.greedyLoop ha (I.M ha)).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          rcases hlast with ⟨_, hc0⟩ | ⟨hpos, _⟩
          · exact hc0.symm
          · rw [hps0] at hpos; simp at hpos
        · simp only [h0, ↓reduceDIte]
          rcases hlast with ⟨hps0, _⟩ | ⟨_, h⟩
          · rw [hps0] at hlen_eq; simp at hlen_eq; omega
          · have heq : I.M ha - 1 = ps.length - 1 := by omega
            have hget : ps[I.M ha - 1]'(by omega) = ps[ps.length - 1]'(by omega) := by
              congr 1
            exact (congrArg (fun x => x.2.1) hget).trans h
      rwa [hend_eq] at hM_res
    have hpart3 : (0 : Rat) < tF (I.G + 2 * cur) := by
      rw [← htF_eq (I.G + 2 * cur) (by omega)]
      have hApos : 0 < I.A ha ⟨cur, by omega⟩ := (I.A_pos_iff ha ⟨cur, by omega⟩).mpr hcur_lt
      have hSge := I.after_guards_ge_half_D ha hPH ⟨I.G + 2 * cur, by omega⟩ (by dsimp only; omega)
      have hSle : I.S ⟨I.G + 2 * cur, by omega⟩ ha ≤ I.D := Nat.min_le_left _ _
      have hfeq := slowF_eq_min_cost I.D (I.S ⟨I.G + 2 * cur, by omega⟩ ha) I.hD_pos hSle hSge
      dsimp only [term]; rw [← hfeq]; unfold slowF
      have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
      have hpos_num : (0 : Rat) < ((I.D - I.S ⟨I.G + 2 * cur, by omega⟩ ha : Nat) : Rat) / (I.D : Rat) :=
        rat_div_pos (rat_natCast_pos (by unfold A at hApos; omega)) hDpos
      have hlt2 : ((I.D - I.S ⟨I.G + 2 * cur, by omega⟩ ha : Nat) : Rat) / (I.D : Rat) < 2 := by
        have h1 : ((I.D - I.S ⟨I.G + 2 * cur, by omega⟩ ha : Nat) : Rat) / (I.D : Rat) ≤ 1 := by
          apply rat_le_of_mul_le_mul_right hDpos
          rw [rat_div_mul_cancel (rat_ne_zero_of_pos hDpos), Rat.one_mul]; exact_mod_cast (Nat.sub_le _ _)
        exact rat_lt_of_le_of_lt h1 (by decide)
      exact rat_div_pos hpos_num (two_sub_pos hlt2)
    have htotal : (I.G : Rat) / 3 < finSum term := by
      have hterm_tF : finSum term = finSum (fun k : Fin (I.a + I.C) => tF k.val) :=
        finSum_congr_eq (fun k => htF_eq k.val k.isLt)
      rw [hterm_tF, finSum_four_split tF I.G (I.M ha) cur (I.a + I.C) hM (by omega)]
      have hrest_nn : (0 : Rat) ≤ finSum (fun k : Fin (I.a + I.C - (I.G + 2 * cur + 1)) =>
          tF (I.G + 2 * cur + 1 + k.val)) :=
        finSum_nonneg (fun k => by rw [← htF_eq _ (by omega)]; exact hterm_nn _)
      have hG_split : (I.G : Rat) / 3 = ((I.G - I.M ha : Nat) : Rat) / 3 + ((I.M ha : Nat) : Rat) / 3 := by
        rw [← rat_add_div, ← Rat.natCast_add, Nat.sub_add_cancel hM]
      rw [hG_split]
      have hstep1 : ((I.G - I.M ha : Nat) : Rat) / 3 + ((I.M ha : Nat) : Rat) / 3 ≤
          finSum (fun k : Fin (I.G - I.M ha) => tF k.val) +
          finSum (fun k : Fin (I.M ha) => tF (I.G - I.M ha + k.val)) +
          finSum (fun k : Fin (2 * cur) => tF (I.G + k.val)) := by
        rw [← hpart1, Rat.add_assoc]; exact (Rat.add_le_add_left).mpr hpart2
      have hstep2 := rat_lt_of_le_of_lt hstep1 (by
        have h := (Rat.add_lt_add_left (c := finSum (fun k : Fin (I.G - I.M ha) => tF k.val) +
            finSum (fun k : Fin (I.M ha) => tF (I.G - I.M ha + k.val)) +
            finSum (fun k : Fin (2 * cur) => tF (I.G + k.val)))).mpr hpart3
        rwa [Rat.add_zero] at h)
      have hstep3 := (Rat.add_le_add_left (c := finSum (fun k : Fin (I.G - I.M ha) => tF k.val) +
          finSum (fun k : Fin (I.M ha) => tF (I.G - I.M ha + k.val)) +
          finSum (fun k : Fin (2 * cur) => tF (I.G + k.val)) +
          tF (I.G + 2 * cur))).mpr hrest_nn
      rw [Rat.add_zero] at hstep3
      exact rat_lt_of_lt_of_le hstep2 hstep3
    have h5_le : finSum term ≤ (I.G : Rat) / 3 := by
      have h314_nn : (0 : Rat) ≤ (3 : Rat) / 14 := rat_div_nonneg (by decide) (by decide)
      have hbeta_nn : (0 : Rat) ≤ I.beta := Rat.le_trans h314_nn (by
        have hnn := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := I.a)))
          (Rat.mul_pos (by decide : (0 : Rat) < 7) (rat_natCast_pos I.hr))
        have h := (Rat.add_le_add_left (c := (3 : Rat) / 14)).mpr hnn
        rw [Rat.add_zero] at h; exact Rat.le_trans h I.beta_bounds.1)
      have hU_nn : (0 : Rat) ≤ (I.U : Rat) / 9 := rat_div_nonneg Rat.natCast_nonneg (by decide)
      have hbq_nn : (0 : Rat) ≤ I.beta * (I.q : Rat) := Rat.mul_nonneg hbeta_nn Rat.natCast_nonneg
      have hH_nn : (0 : Rat) ≤ (I.H : Rat) / 3 := rat_div_nonneg Rat.natCast_nonneg (by decide)
      have h1 : finSum term ≤ finSum term + (I.U : Rat) / 9 := by
        have h := (Rat.add_le_add_left (c := finSum term)).mpr hU_nn; rwa [Rat.add_zero] at h
      have h2 : finSum term + (I.U : Rat) / 9 ≤ finSum term + (I.U : Rat) / 9 + I.beta * (I.q : Rat) := by
        have h := (Rat.add_le_add_left (c := finSum term + (I.U : Rat) / 9)).mpr hbq_nn; rwa [Rat.add_zero] at h
      have h3 : finSum term + (I.U : Rat) / 9 + I.beta * (I.q : Rat) ≤
          finSum term + (I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 := by
        have h := (Rat.add_le_add_left (c := finSum term + (I.U : Rat) / 9 + I.beta * (I.q : Rat))).mpr hH_nn
        rwa [Rat.add_zero] at h
      exact Rat.le_trans (Rat.le_trans (Rat.le_trans h1 h2) h3) h5
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le htotal h5_le)

/-! ### Part 3: Unified `PathPlan` structure -/

/-- Unified output of Section 5: a partition of `0 .. Ppos - 1` into `paths.length ≤ min P M`
non-empty contiguous paths, each either a special singleton (`isSpecial = true`) or an
ordinary path (`isSpecial = false`) with `sumA ≤ s(guard) - R - q - H`. -/
structure PathPlan (I : MixedInput) (ha : I.a < 2 * I.t) where
  paths : List (Nat × Nat × Bool)
  length_le : paths.length ≤ min I.P (I.M ha)
  nonempty_mem : ∀ p ∈ paths, p.1 < p.2.1 ∧ p.2.1 ≤ I.Ppos ha
  chain : ∀ (idx : Nat) (hidx : idx < paths.length),
    if idx = 0 then paths[idx].1 = 0 else paths[idx].1 = paths[idx - 1].2.1
  covers_all : paths = [] ∧ I.Ppos ha = 0 ∨ ∃ h : 0 < paths.length, paths[paths.length - 1].2.1 = I.Ppos ha
  special_len : ∀ (idx : Nat) (hidx : idx < paths.length),
    paths[idx].2.2 = true → paths[idx].2.1 = paths[idx].1 + 1
  ordinary_cap : ∀ (idx : Nat) (hidx : idx < paths.length),
    paths[idx].2.2 = false →
    8 * (I.R + I.q + I.H) ≤ 3 * I.D ∧
    I.sumA ha paths[idx].1 paths[idx].2.1 ≤
      I.S ⟨I.G - I.M ha + idx, by have := length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha -
        (I.R + I.q + I.H)

/-- Construct the Section 5 `PathPlan` covering both `Ppos ≤ M` and `M < Ppos`. -/
def buildPathPlan (I : MixedInput) (ha : I.a < 2 * I.t) : PathPlan I ha :=
  if hle : I.Ppos ha ≤ I.M ha then
    { paths := (List.range (I.Ppos ha)).map (fun i => (i, i + 1, true))
      length_le := by
        simp only [List.length_map, List.length_range]
        have := I.Ppos_le_P ha; omega
      nonempty_mem := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi; dsimp only; omega
      chain := by
        intro idx hidx
        have hlt : idx < I.Ppos ha := by simp at hidx; exact hidx
        by_cases h0 : idx = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, List.getElem_map, List.getElem_range]; omega
      covers_all := by
        by_cases h0 : I.Ppos ha = 0
        · left; simp [h0]
        · right; refine ⟨by simp; omega, ?_⟩
          simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
          omega
      special_len := by
        intro idx hidx _
        simp only [List.getElem_map, List.getElem_range]
      ordinary_cap := by
        intro idx hidx hfalse
        simp only [List.getElem_map, List.getElem_range] at hfalse
        cases hfalse }
  else
    have hMP : I.M ha < I.Ppos ha := by omega
    have hinv := I.greedyLoop_invariants ha (I.M ha) (Nat.le_refl _)
    have hcomp := I.greedyLoop_complete ha hMP
    have h9 := I.eq9 ha (by have := I.Ppos_le_P ha; omega)
    { paths := (I.greedyLoop ha (I.M ha)).2
      length_le := by
        have hlen := hinv.2.1
        have := I.Ppos_le_P ha; omega
      nonempty_mem := fun p hp => by
        have h := hinv.2.2.1 p hp; omega
      chain := hinv.2.2.2.2.2.1
      covers_all := by
        rcases hinv.2.2.2.2.2.2 with ⟨he, hc⟩ | ⟨hpos, hl⟩
        · left; exact ⟨he, by rw [← hcomp]; exact hc⟩
        · right; exact ⟨hpos, by rw [← hcomp]; exact hl⟩
      special_len := fun idx hidx ht =>
        (hinv.2.2.2.1 idx hidx (by have := hinv.2.1; omega)).1 ht
      ordinary_cap := fun idx hidx hf =>
        ⟨h9, (hinv.2.2.2.1 idx hidx (by have := hinv.2.1; omega)).2 hf⟩ }

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
