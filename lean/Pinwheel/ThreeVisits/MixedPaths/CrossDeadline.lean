import Pinwheel.ThreeVisits.MixedPaths.Margins

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Outer deadline at a crossing (`mixed_paths.md`, end of Section 4)

Proves `cross_outer_deadline`: for every crossing task `j : Fin I.H`,
`2 * I.D + I.crossX ha j ≤ I.E ⟨I.a + j.val, _⟩`.
-/

namespace MixedInput

/-- Helper: `a < b → c - b < c - a` in `Rat`. -/
private theorem rat_sub_lt_sub_left {a b : Rat} (h : a < b) (c : Rat) : c - b < c - a := by
  have hneg : -b < -a := by
    have h1 := (Rat.add_lt_add_right (c := -a + -b)).mpr h
    have hl : a + (-a + -b) = -b := by rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    have hr : b + (-a + -b) = -a := by rw [Rat.add_comm (-a), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rwa [hl, hr] at h1
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact (Rat.add_lt_add_left (c := c)).mpr hneg

/-- Helper: `4 * x * y ≤ (x + y) * (x + y)` in `Nat`. -/
private theorem nat_four_mul_le_sq (x y : Nat) : 4 * x * y ≤ (x + y) * (x + y) := by
  have hgen : ∀ a b : Nat, 4 * (a + b) * b ≤ ((a + b) + b) * ((a + b) + b) := by
    intro a b
    have h1 : ((a + b) + b) * ((a + b) + b) = a * a + 4 * a * b + 4 * b * b := by
      repeat rw [Nat.add_mul]
      repeat rw [Nat.mul_add]
      have hba : b * a = a * b := Nat.mul_comm b a
      have h4a : 4 * a * b = 4 * (a * b) := Nat.mul_assoc 4 a b
      have h4b : 4 * b * b = 4 * (b * b) := Nat.mul_assoc 4 b b
      omega
    have h2 : 4 * (a + b) * b = 4 * a * b + 4 * b * b := by rw [Nat.mul_add, Nat.add_mul]
    omega
  by_cases h : y ≤ x
  · have := hgen (x - y) y
    rwa [Nat.sub_add_cancel h] at this
  · have := hgen (y - x) x
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [Nat.add_comm x y, Nat.mul_assoc 4 x y, Nat.mul_comm x y, ← Nat.mul_assoc 4 y x]
    exact this

/-- AM-HM for two positive naturals: `8D / (x + y) ≤ 2D / x + 2D / y`. -/
private theorem am_hm_two (D x y : Nat) (hx : 0 < x) (hy : 0 < y) :
    (8 * (D : Rat)) / ((x + y : Nat) : Rat) ≤ (2 * (D : Rat)) / (x : Rat) + (2 * (D : Rat)) / (y : Rat) := by
  have hxpos : (0 : Rat) < (x : Rat) := rat_natCast_pos hx
  have hypos : (0 : Rat) < (y : Rat) := rat_natCast_pos hy
  have hxypos : (0 : Rat) < ((x + y : Nat) : Rat) := rat_natCast_pos (by omega)
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos hxypos (Rat.mul_pos hxpos hypos))
  have hl : (8 * (D : Rat)) / ((x + y : Nat) : Rat) * (((x + y : Nat) : Rat) * ((x : Rat) * (y : Rat))) =
      ((8 * D * x * y : Nat) : Rat) := by
    rw [← Rat.mul_assoc, rat_div_mul_cancel (rat_ne_zero_of_pos hxypos),
        ← Rat.mul_assoc (8 * (D : Rat)), Rat.natCast_mul (8 * D * x), Rat.natCast_mul (8 * D), Rat.natCast_mul 8 D]
    rfl
  have hr : ((2 * (D : Rat)) / (x : Rat) + (2 * (D : Rat)) / (y : Rat)) *
      (((x + y : Nat) : Rat) * ((x : Rat) * (y : Rat))) =
      ((2 * D * (x + y) * (x + y) : Nat) : Rat) := by
    have ht1 : (2 * (D : Rat)) / (x : Rat) * (((x + y : Nat) : Rat) * ((x : Rat) * (y : Rat))) =
        2 * (D : Rat) * ((x + y : Nat) : Rat) * (y : Rat) := by
      calc (2 * (D : Rat)) / (x : Rat) * (((x + y : Nat) : Rat) * ((x : Rat) * (y : Rat)))
          = ((2 * (D : Rat)) / (x : Rat) * (x : Rat)) * (((x + y : Nat) : Rat) * (y : Rat)) := by
            rw [← Rat.mul_assoc ((x + y : Nat) : Rat), Rat.mul_comm ((x + y : Nat) : Rat) (x : Rat),
                Rat.mul_assoc (x : Rat), ← Rat.mul_assoc ((2 * (D : Rat)) / (x : Rat))]
        _ = 2 * (D : Rat) * (((x + y : Nat) : Rat) * (y : Rat)) := by rw [rat_div_mul_cancel (rat_ne_zero_of_pos hxpos)]
        _ = 2 * (D : Rat) * ((x + y : Nat) : Rat) * (y : Rat) := by rw [← Rat.mul_assoc]
    have ht2 : (2 * (D : Rat)) / (y : Rat) * (((x + y : Nat) : Rat) * ((x : Rat) * (y : Rat))) =
        2 * (D : Rat) * ((x + y : Nat) : Rat) * (x : Rat) := by
      calc (2 * (D : Rat)) / (y : Rat) * (((x + y : Nat) : Rat) * ((x : Rat) * (y : Rat)))
          = ((2 * (D : Rat)) / (y : Rat) * (y : Rat)) * (((x + y : Nat) : Rat) * (x : Rat)) := by
            rw [Rat.mul_comm (x : Rat) (y : Rat), ← Rat.mul_assoc ((x + y : Nat) : Rat),
                Rat.mul_comm ((x + y : Nat) : Rat) (y : Rat), Rat.mul_assoc (y : Rat),
                ← Rat.mul_assoc ((2 * (D : Rat)) / (y : Rat))]
        _ = 2 * (D : Rat) * (((x + y : Nat) : Rat) * (x : Rat)) := by rw [rat_div_mul_cancel (rat_ne_zero_of_pos hypos)]
        _ = 2 * (D : Rat) * ((x + y : Nat) : Rat) * (x : Rat) := by rw [← Rat.mul_assoc]
    rw [Rat.add_mul, ht1, ht2, ← Rat.mul_add, Rat.add_comm (y : Rat) (x : Rat), ← Rat.natCast_add,
        Rat.natCast_mul (2 * D * (x + y)), Rat.natCast_mul (2 * D), Rat.natCast_mul 2 D]
    rfl
  rw [hl, hr]
  have hnat : 8 * D * x * y ≤ 2 * D * (x + y) * (x + y) := by
    have hmul := Nat.mul_le_mul_left (2 * D) (nat_four_mul_le_sq x y)
    have h8 : 2 * D * (4 * x * y) = 8 * D * x * y := by
      have : 8 = 2 * 4 := rfl; rw [this]; ac_rfl
    have h2 : 2 * D * ((x + y) * (x + y)) = 2 * D * (x + y) * (x + y) := (Nat.mul_assoc _ _ _).symm
    omega
  exact_mod_cast hnat

/-- Helper: `2 - m / (2D) ≤ 8D / (4D + m)` for `0 < D`. -/
private theorem two_sub_eps_le (D m : Nat) (hD : 0 < D) :
    (2 : Rat) - (m : Rat) / (2 * (D : Rat)) ≤ (8 * (D : Rat)) / ((4 * D + m : Nat) : Rat) := by
  have hDpos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
  have h2Dpos : (0 : Rat) < 2 * (D : Rat) := Rat.mul_pos (by decide) hDpos
  have h4Dm_pos : (0 : Rat) < ((4 * D + m : Nat) : Rat) := rat_natCast_pos (by omega)
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos h2Dpos h4Dm_pos)
  rw [rat_sub_mul, ← Rat.mul_assoc ((m : Rat) / _), rat_div_mul_cancel (rat_ne_zero_of_pos h2Dpos),
      rat_div_mul_eq (rat_ne_zero_of_pos h4Dm_pos) (show (8 * (D : Rat)) * (2 * (D : Rat) * ((4 * D + m : Nat) : Rat)) =
        (8 * (D : Rat) * (2 * (D : Rat))) * ((4 * D + m : Nat) : Rat) by rw [← Rat.mul_assoc])]
  have h4Dm : ((4 * D + m : Nat) : Rat) = 4 * (D : Rat) + (m : Rat) := by
    rw [Rat.natCast_add, Rat.natCast_mul 4 D]; rfl
  rw [h4Dm]
  have hl : 2 * (2 * (D : Rat) * (4 * (D : Rat) + (m : Rat))) - (m : Rat) * (4 * (D : Rat) + (m : Rat)) =
      8 * (D : Rat) * (2 * (D : Rat)) - (m : Rat) * (m : Rat) := by
    have h16 : 2 * (2 * (D : Rat) * (4 * (D : Rat))) = 8 * (D : Rat) * (2 * (D : Rat)) := by
      have hnat : 2 * (2 * D * (4 * D)) = 8 * D * (2 * D) := by
        have : 8 = 2 * 4 := rfl; rw [this]; ac_rfl
      have hcast : ((2 * (2 * D * (4 * D)) : Nat) : Rat) = ((8 * D * (2 * D) : Nat) : Rat) := by exact_mod_cast hnat
      rw [Rat.natCast_mul 2, Rat.natCast_mul (2 * D), Rat.natCast_mul 2 D, Rat.natCast_mul 4 D,
          Rat.natCast_mul (8 * D), Rat.natCast_mul 8 D, Rat.natCast_mul 2 D] at hcast
      exact hcast
    have h4m : 2 * (2 * (D : Rat) * (m : Rat)) = (m : Rat) * (4 * (D : Rat)) := by
      have hnat : 2 * (2 * D * m) = m * (4 * D) := by
        have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
      have hcast : ((2 * (2 * D * m) : Nat) : Rat) = ((m * (4 * D) : Nat) : Rat) := by exact_mod_cast hnat
      rw [Rat.natCast_mul 2, Rat.natCast_mul (2 * D), Rat.natCast_mul 2 D,
          Rat.natCast_mul m, Rat.natCast_mul 4 D] at hcast
      exact hcast
    rw [Rat.mul_add (2 * (D : Rat)), Rat.mul_add 2, h16, h4m, Rat.mul_add (m : Rat),
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.add_assoc (8 * (D : Rat) * (2 * (D : Rat))),
        ← Rat.add_assoc ((m : Rat) * (4 * (D : Rat))),
        Rat.add_neg_cancel, Rat.zero_add]
  rw [hl, Rat.sub_eq_add_neg]
  have hm2 : (0 : Rat) ≤ (m : Rat) * (m : Rat) := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have hneg : -((m : Rat) * (m : Rat)) ≤ 0 := by
    have := (Rat.add_le_add_right (c := -((m : Rat) * (m : Rat)))).mpr hm2
    rwa [Rat.zero_add, Rat.add_neg_cancel] at this
  have hle := (Rat.add_le_add_left (c := 8 * (D : Rat) * (2 * (D : Rat)))).mpr hneg
  rwa [Rat.add_zero] at hle

/-- Unconditional bound on any `I_ded` from `prefix_adjustment`: `I_ded ≤ 2 * a`. -/
private theorem prefix_ded_le_two_a (I : MixedInput) {I_ded : Nat}
    (hIded_le : I_ded ≤ I.r + I.t - I.dOff)
    (hle_Di : ∀ k : Fin (I.r + I.n), k.val < I.dOff + I_ded → I.dVal k ≤ I.D + I_ded) :
    I_ded ≤ 2 * I.a := by
  apply Classical.byContradiction
  intro hgt
  have hDpos := I.hD_pos
  have h2Dnn : (0 : Rat) ≤ 2 * (I.D : Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have hda := I.dOff_add_a
  have h2t := I.two_t_le_three_a
  have hDr := I.hDr
  have hsplit : I.dOff + I_ded ≤ I.r + I.n := by have := I.t_le_n; omega
  have hbudget := I.hbudget
  rw [finSum_split hsplit] at hbudget
  have htail_nn : (0 : Rat) ≤ finSum (fun k : Fin (I.r + I.n - (I.dOff + I_ded)) =>
      (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + I_ded + k.val, by omega⟩ : Rat)) :=
    finSum_nonneg (fun k => rat_div_nonneg h2Dnn (rat_natCast_pos (I.hd_pos _)))
  have hpref_le : finSum (fun k : Fin (I.dOff + I_ded) => (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by omega⟩ : Rat)) ≤
      2 * (I.r : Rat) := by
    have hadd := (Rat.add_le_add_left (c := finSum (fun k : Fin (I.dOff + I_ded) =>
      (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by omega⟩ : Rat)))).mpr htail_nn
    rw [Rat.add_zero] at hadd; exact Rat.le_trans hadd hbudget
  have hsum_ge : ((I.dOff + I_ded : Nat) : Rat) * ((2 * (I.D : Rat)) / ((I.D + I_ded : Nat) : Rat)) ≤
      finSum (fun k : Fin (I.dOff + I_ded) => (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by omega⟩ : Rat)) := by
    rw [← finSum_const]; apply finSum_le; intro k
    exact rat_div_le_div_of_le_right h2Dnn (rat_natCast_pos (I.hd_pos _))
      (by exact_mod_cast hle_Di ⟨k.val, by omega⟩ k.isLt)
  have hle := Rat.le_trans hsum_ge hpref_le
  have hDi_pos : (0 : Rat) < ((I.D + I_ded : Nat) : Rat) := rat_natCast_pos (by omega)
  have hmul := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hDi_pos)
  rw [Rat.mul_assoc ((I.dOff + I_ded : Nat) : Rat), rat_div_mul_cancel (rat_ne_zero_of_pos hDi_pos)] at hmul
  have hnat : (I.dOff + I_ded) * (2 * I.D) ≤ 2 * I.r * (I.D + I_ded) := by
    have hcast : (((I.dOff + I_ded) * (2 * I.D) : Nat) : Rat) ≤ ((2 * I.r * (I.D + I_ded) : Nat) : Rat) := by
      rw [Rat.natCast_mul (I.dOff + I_ded), Rat.natCast_mul 2 I.D,
          Rat.natCast_mul (2 * I.r), Rat.natCast_mul 2 I.r]
      exact hmul
    exact_mod_cast hcast
  have h1 : (I.dOff + I_ded) * I.D ≤ I.r * (I.D + I_ded) :=
    Nat.le_of_mul_le_mul_left
      (by
        rw [show 2 * ((I.dOff + I_ded) * I.D) = (I.dOff + I_ded) * (2 * I.D) by ac_rfl,
            show 2 * (I.r * (I.D + I_ded)) = 2 * I.r * (I.D + I_ded) by ac_rfl]
        exact hnat)
      (by decide)
  have hnat2 : (I_ded - I.a) * I.D ≤ I.r * I_ded := by
    rw [Nat.add_mul, Nat.mul_add] at h1
    have h2 : I.r * I.D = I.dOff * I.D + I.a * I.D := by rw [← Nat.add_mul, hda]
    have h3 : (I_ded - I.a) * I.D + I.a * I.D = I_ded * I.D := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hnat3 : I.r * I_ded < (I_ded - I.a) * I.D := by
    have h1' : I_ded < 7 * (I_ded - I.a) := by omega
    have h2 : I.r * I_ded < I.r * (7 * (I_ded - I.a)) := Nat.mul_lt_mul_of_pos_left h1' I.hr
    have h3 : I.r * (7 * (I_ded - I.a)) = (I_ded - I.a) * (7 * I.r) := by ac_rfl
    have h4 : (I_ded - I.a) * (7 * I.r) ≤ (I_ded - I.a) * I.D := Nat.mul_le_mul_left _ hDr
    omega
  omega

/-- Lower bound for deducted or urgent tasks: `1 + 5/9 ≤ 2D / d - ded` when `I_ded ≤ 2a`. -/
private theorem adjusted_ge_14_9 (I : MixedInput) {I_ded d : Nat}
    (hI_le : I_ded ≤ 2 * I.a) (hd_pos : 0 < d) (hd_le : d ≤ I.D + I_ded) :
    (1 : Rat) + (5 : Rat) / 9 ≤ (2 * (I.D : Rat)) / (d : Rat) - (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
  have hDpos := I.hD_pos
  have hda := I.dOff_add_a
  have hDr := I.hDr
  have h2Dnn : (0 : Rat) ≤ 2 * (I.D : Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have hDI_pos : (0 : Rat) < ((I.D + I_ded : Nat) : Rat) := rat_natCast_pos (by omega)
  have h1 : (2 * (I.D : Rat)) / ((I.D + I_ded : Nat) : Rat) ≤ (2 * (I.D : Rat)) / (d : Rat) :=
    rat_div_le_div_of_le_right h2Dnn (rat_natCast_pos hd_pos) (by exact_mod_cast hd_le)
  have h2 : (1 : Rat) + (5 : Rat) / 9 ≤ (2 * (I.D : Rat)) / ((I.D + I_ded : Nat) : Rat) -
      (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
    apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 9) hDI_pos)
    have h14 : ((1 : Rat) + (5 : Rat) / 9) * (9 * ((I.D + I_ded : Nat) : Rat)) =
        ((14 * (I.D + I_ded) : Nat) : Rat) := by
      rw [Rat.add_mul, Rat.one_mul, ← Rat.mul_assoc ((5 : Rat) / 9), rat_div_mul_cancel (by decide),
          ← Rat.add_mul, Rat.natCast_mul 14]
      apply congrArg (· * ((I.D + I_ded : Nat) : Rat))
      change ((9 : Nat) : Rat) + ((5 : Nat) : Rat) = ((14 : Nat) : Rat); rw [← Rat.natCast_add]
    have hr : ((2 * (I.D : Rat)) / ((I.D + I_ded : Nat) : Rat) - (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat)) *
        (9 * ((I.D + I_ded : Nat) : Rat)) =
        ((18 * I.D : Nat) : Rat) - ((18 * I.dOff : Nat) : Rat) := by
      rw [rat_sub_mul, Rat.mul_comm (9 : Rat),
          ← Rat.mul_assoc _ ((I.D + I_ded : Nat) : Rat), rat_div_mul_cancel (rat_ne_zero_of_pos hDI_pos),
          ← Rat.mul_assoc _ ((I.D + I_ded : Nat) : Rat), rat_div_mul_cancel (rat_ne_zero_of_pos hDI_pos)]
      have h18 : ∀ x : Nat, 2 * (x : Rat) * 9 = ((18 * x : Nat) : Rat) := fun x => by
        rw [rat_mul_right_comm 2 (x : Rat) 9, Rat.natCast_mul 18 x]
        apply congrArg (· * (x : Rat))
        change ((2 : Nat) : Rat) * ((9 : Nat) : Rat) = ((18 : Nat) : Rat); rw [← Rat.natCast_mul]
      rw [h18 I.D, h18 I.dOff]
    rw [h14, hr]
    have hnat : 14 * (I.D + I_ded) + 18 * I.dOff ≤ 18 * I.D := by omega
    have hcast : ((14 * (I.D + I_ded) + 18 * I.dOff : Nat) : Rat) ≤ ((18 * I.D : Nat) : Rat) := by exact_mod_cast hnat
    rw [Rat.natCast_add] at hcast
    have hsub := rat_sub_le_sub_right hcast ((18 * I.dOff : Nat) : Rat)
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
  exact Rat.le_trans h2 (rat_sub_le_sub_right h1 _)

/-- Helper: strict positivity of the crossing contradiction expression. -/
private theorem cross_pos_contradiction (I : MixedInput) (j : Fin I.H) {δ ε : Rat}
    (hδ_lt : δ < (1 : Rat) / 3) (hε_nn : 0 ≤ ε)
    (hε_eq : ε = ((I.q + I.u + (j.val + 1) : Nat) : Rat) / (2 * (I.D : Rat))) :
    (0 : Rat) < ((j.val + 1 : Nat) : Rat) - ((2 * j.val + 1 : Nat) : Rat) * δ +
      (2 * ((I.H - (j.val + 1) : Nat) : Rat)) / 3 + I.beta * (I.q : Rat) + (I.u : Rat) * ((2 : Rat) / 9) -
      ((I.a - j.val : Nat) : Rat) * ε := by
  let m := I.q + I.u + (j.val + 1)
  have hDpos := I.hD_pos
  have hda := I.dOff_add_a
  have hDr := I.hDr
  have haε_le : ((I.a - j.val : Nat) : Rat) * ε ≤ (m : Rat) / 14 := by
    have h1 : ((I.a - j.val : Nat) : Rat) * ε ≤ (I.a : Rat) * ε :=
      Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le I.a j.val)) hε_nn
    apply Rat.le_trans h1
    rw [hε_eq]
    have h2Dpos : (0 : Rat) < 2 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hDpos)
    rw [rat_mul_div_assoc, rat_div_le_iff h2Dpos]
    apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 14)
    rw [Rat.mul_assoc ((m : Rat) / 14), Rat.mul_comm (2 * (I.D : Rat)) 14, ← Rat.mul_assoc,
        rat_div_mul_cancel (by decide)]
    have hnat : I.a * m * 14 ≤ m * (2 * I.D) := by
      have h14a : 14 * I.a ≤ 2 * I.D := by omega
      have := Nat.mul_le_mul_left m h14a
      have hcomm : I.a * m * 14 = m * (14 * I.a) := by ac_rfl
      omega
    have hcast : ((I.a * m * 14 : Nat) : Rat) ≤ ((m * (2 * I.D) : Nat) : Rat) := by exact_mod_cast hnat
    rwa [Rat.natCast_mul (I.a * m), Rat.natCast_mul I.a m, Rat.natCast_mul m, Rat.natCast_mul 2 I.D] at hcast
  have hj_gt : ((j.val + 1 : Nat) : Rat) / 14 < ((j.val + 1 : Nat) : Rat) - ((2 * j.val + 1 : Nat) : Rat) * δ := by
    have h1 : ((2 * j.val + 1 : Nat) : Rat) * δ < ((2 * j.val + 1 : Nat) : Rat) * ((1 : Rat) / 3) :=
      Rat.mul_lt_mul_of_pos_left hδ_lt (rat_natCast_pos (by omega))
    have h2 := rat_sub_lt_sub_left h1 ((j.val + 1 : Nat) : Rat)
    apply rat_lt_of_le_of_lt _ h2
    apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 42)
    rw [rat_div_mul_eq (by decide) (by
          rw [Rat.mul_comm _ 42, rat_mul_right_comm 3 _ 14]
          apply congrArg (· * ((j.val + 1 : Nat) : Rat))
          change ((42 : Nat) : Rat) = ((3 : Nat) : Rat) * ((14 : Nat) : Rat); rw [← Rat.natCast_mul]),
        rat_sub_mul, Rat.mul_assoc ((2 * j.val + 1 : Nat) : Rat),
        rat_div_mul_eq (by decide) (by
          change ((1 : Nat) : Rat) * ((42 : Nat) : Rat) = ((14 : Nat) : Rat) * ((3 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul])]
    have hnat : 3 * (j.val + 1) + (2 * j.val + 1) * 14 ≤ (j.val + 1) * 42 := by omega
    have hcast : ((3 * (j.val + 1) + (2 * j.val + 1) * 14 : Nat) : Rat) ≤ (((j.val + 1) * 42 : Nat) : Rat) := by
      exact_mod_cast hnat
    rw [Rat.natCast_add, Rat.natCast_mul 3, Rat.natCast_mul (2 * j.val + 1), Rat.natCast_mul (j.val + 1)] at hcast
    have hsub := rat_sub_le_sub_right hcast (((2 * j.val + 1 : Nat) : Rat) * ((14 : Nat) : Rat))
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
  have hq_le : (I.q : Rat) / 14 ≤ I.beta * (I.q : Rat) := by
    have h114 : (1 : Rat) / 14 ≤ I.beta := by
      have h13 : (1 : Rat) / 14 ≤ (3 : Rat) / 14 := rat_div_le_div_of_le_left (by decide) (by decide)
      have hnn := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := I.a)))
        (Rat.mul_pos (by decide : (0 : Rat) < 7) (rat_natCast_pos I.hr))
      have h := (Rat.add_le_add_left (c := (3 : Rat) / 14)).mpr hnn
      rw [Rat.add_zero] at h
      exact Rat.le_trans h13 (Rat.le_trans h I.beta_bounds.1)
    have hm := Rat.mul_le_mul_of_nonneg_right h114 (Rat.natCast_nonneg (a := I.q))
    rwa [Rat.mul_comm ((1 : Rat) / 14), rat_mul_div_assoc, Rat.mul_one] at hm
  have hu_le : (I.u : Rat) / 14 ≤ (I.u : Rat) * ((2 : Rat) / 9) := by
    apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 126)
    rw [rat_div_mul_eq (by decide) (by
          rw [Rat.mul_comm (I.u : Rat) 126, rat_mul_right_comm 9 (I.u : Rat) 14]
          apply congrArg (· * (I.u : Rat))
          change ((126 : Nat) : Rat) = ((9 : Nat) : Rat) * ((14 : Nat) : Rat); rw [← Rat.natCast_mul]),
        Rat.mul_assoc (I.u : Rat), rat_div_mul_eq (by decide) (by
          change ((2 : Nat) : Rat) * ((126 : Nat) : Rat) = ((28 : Nat) : Rat) * ((9 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
        Rat.mul_comm (I.u : Rat) ((28 : Nat) : Rat)]
    have hnat : 9 * I.u ≤ 28 * I.u := by omega
    have hcast : ((9 * I.u : Nat) : Rat) ≤ ((28 * I.u : Nat) : Rat) := by exact_mod_cast hnat
    rwa [Rat.natCast_mul 9 I.u, Rat.natCast_mul 28 I.u] at hcast
  have hH_nn : (0 : Rat) ≤ (2 * ((I.H - (j.val + 1) : Nat) : Rat)) / 3 :=
    rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by decide)
  have hm_eq : (m : Rat) / 14 = ((j.val + 1 : Nat) : Rat) / 14 + (I.q : Rat) / 14 + (I.u : Rat) / 14 := by
    dsimp only [m]; rw [Rat.natCast_add (I.q + I.u), Rat.natCast_add, rat_add_div, rat_add_div]; ac_rfl
  have hsum_lt : (m : Rat) / 14 <
      ((j.val + 1 : Nat) : Rat) - ((2 * j.val + 1 : Nat) : Rat) * δ +
      (2 * ((I.H - (j.val + 1) : Nat) : Rat)) / 3 + I.beta * (I.q : Rat) + (I.u : Rat) * ((2 : Rat) / 9) := by
    have h1 := rat_add_lt_add_of_lt_of_le hj_gt hH_nn
    have h2 := rat_add_lt_add_of_lt_of_le h1 hq_le
    have h3 := rat_add_lt_add_of_lt_of_le h2 hu_le
    rw [Rat.add_zero] at h3
    rwa [hm_eq]
  have hlt' := rat_lt_of_le_of_lt haε_le hsum_lt
  have hsub := rat_sub_lt_sub_right hlt' (((I.a - j.val : Nat) : Rat) * ε)
  rwa [Rat.sub_self] at hsub

/-- Helper: active middle adjusted sum lower bound for `cross_outer_deadline`. -/
private theorem cross_mid_adj (I : MixedInput) (ha : I.a < 2 * I.t) (j : Fin I.H)
    {I_ded : Nat} {ded δ ε : Rat}
    (h159_ge : (1 : Rat) + δ - ε + (2 : Rat) / 9 ≤ (1 : Rat) + (5 : Rat) / 9)
    (hbj_cost : (1 : Rat) + δ - ε ≤ (2 * (I.D : Rat)) / ((2 * I.D - I.bCross ha j : Nat) : Rat))
    (hded_ge : ∀ k : Fin (I.r + I.n), I.dOff ≤ k.val → k.val < I.dOff + I_ded →
      (1 : Rat) + (5 : Rat) / 9 ≤ (2 * (I.D : Rat)) / (I.dVal k : Rat) - ded) :
    (I.a : Rat) + ((I.a - j.val : Nat) : Rat) * (δ - ε) + (I.u : Rat) * ((2 : Rat) / 9) +
      ((min I.a I_ded : Nat) : Rat) * ded ≤
      finSum (fun k : Fin (I.r - I.dOff) => (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat)) := by
  have hcnt := I.count_identities ha
  have hda := I.dOff_add_a
  have hDr := I.hDr
  have hH_pos : 0 < I.H := by have := j.isLt; omega
  have hu_le_aj : I.u ≤ I.a - j.val := by
    have hGH : I.G + I.H ≤ I.a := by
      have h1 : I.G + I.H = I.g := by dsimp only [G, w, H, g] at *; omega
      have h2 : I.C + I.g = I.a := by have := hcnt.2.2.2.1; dsimp only [H] at hH_pos; omega
      omega
    have := j.isLt; omega
  have hlen : I.r - I.dOff = I.a := by omega
  rw [finSum_congr_len hlen (f2 := fun k : Fin I.a => (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat))
    (fun _ => rfl)]
  have hded_m : ((min I.a I_ded : Nat) : Rat) * ded =
      finSum (fun k : Fin I.a => if k.val < I_ded then ded else 0) := by
    rw [finSum_split (Nat.min_le_left I.a I_ded)]
    have h1 : finSum (fun k : Fin (min I.a I_ded) => if k.val < I_ded then ded else 0) =
        ((min I.a I_ded : Nat) : Rat) * ded := by
      have : (fun k : Fin (min I.a I_ded) => if k.val < I_ded then ded else 0) = (fun _ => ded) := by
        funext k; have : k.val < I_ded := by have := k.isLt; omega
        simp only [this, ↓reduceIte]
      rw [this, finSum_const]
    have h2 : finSum (fun k : Fin (I.a - min I.a I_ded) => if min I.a I_ded + k.val < I_ded then ded else 0) = 0 := by
      have : (fun k : Fin (I.a - min I.a I_ded) => if min I.a I_ded + k.val < I_ded then ded else 0) = (fun _ => (0 : Rat)) := by
        funext k; have hne : ¬ (min I.a I_ded + k.val < I_ded) := by omega
        simp only [hne, ↓reduceIte]
      rw [this, finSum_const, Rat.mul_zero]
    rw [h1, h2, Rat.add_zero]
  have hpt_sum : (I.a : Rat) + ((I.a - j.val : Nat) : Rat) * (δ - ε) + (I.u : Rat) * ((2 : Rat) / 9) =
      finSum (fun k : Fin I.a => (1 : Rat) + (if k.val < I.a - j.val then δ - ε else 0) +
        (if k.val < I.u then (2 : Rat) / 9 else 0)) := by
    rw [finSum_add, finSum_add, finSum_const, Rat.mul_one]
    congr 1
    · congr 1
      rw [finSum_split (by omega : I.a - j.val ≤ I.a)]
      have h1 : finSum (fun k : Fin (I.a - j.val) => if k.val < I.a - j.val then δ - ε else 0) =
          ((I.a - j.val : Nat) : Rat) * (δ - ε) := by
        have : (fun k : Fin (I.a - j.val) => if k.val < I.a - j.val then δ - ε else 0) = (fun _ => δ - ε) := by
          funext k; simp only [k.isLt, ↓reduceIte]
        rw [this, finSum_const]
      have h2 : finSum (fun k : Fin (I.a - (I.a - j.val)) => if (I.a - j.val) + k.val < I.a - j.val then δ - ε else 0) = 0 := by
        have : (fun k : Fin (I.a - (I.a - j.val)) => if (I.a - j.val) + k.val < I.a - j.val then δ - ε else 0) = (fun _ => (0 : Rat)) := by
          funext k
          have hne : ¬ ((I.a - j.val) + k.val < I.a - j.val) := by omega
          simp only [hne, ↓reduceIte]
        rw [this, finSum_const, Rat.mul_zero]
      rw [h1, h2, Rat.add_zero]
    · rw [finSum_split (by omega : I.u ≤ I.a)]
      have h1 : finSum (fun k : Fin I.u => if k.val < I.u then (2 : Rat) / 9 else 0) = (I.u : Rat) * ((2 : Rat) / 9) := by
        have : (fun k : Fin I.u => if k.val < I.u then (2 : Rat) / 9 else 0) = (fun _ => (2 : Rat) / 9) := by
          funext k; simp only [k.isLt, ↓reduceIte]
        rw [this, finSum_const]
      have h2 : finSum (fun k : Fin (I.a - I.u) => if I.u + k.val < I.u then (2 : Rat) / 9 else 0) = 0 := by
        have : (fun k : Fin (I.a - I.u) => if I.u + k.val < I.u then (2 : Rat) / 9 else 0) = (fun _ => (0 : Rat)) := by
          funext k
          have hne : ¬ (I.u + k.val < I.u) := by omega
          simp only [hne, ↓reduceIte]
        rw [this, finSum_const, Rat.mul_zero]
      rw [h1, h2, Rat.add_zero]
  rw [hpt_sum, hded_m, ← finSum_add]
  apply finSum_le; intro k
  by_cases hkd : k.val < I_ded
  · simp only [hkd, ↓reduceIte]
    have h149 := hded_ge ⟨I.dOff + k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hadd := (Rat.add_le_add_right (c := ded)).mpr h149
    rw [Rat.sub_eq_add_neg, Rat.add_assoc ((2 * (I.D : Rat)) / _), Rat.neg_add_cancel, Rat.add_zero] at hadd
    have hle_149 : (1 : Rat) + (if k.val < I.a - j.val then δ - ε else 0) + (if k.val < I.u then (2 : Rat) / 9 else 0) ≤
        (1 : Rat) + (5 : Rat) / 9 := by
      have h29_nn : (0 : Rat) ≤ (2 : Rat) / 9 := rat_div_nonneg (by decide) (by decide)
      have h59_nn : (0 : Rat) ≤ (5 : Rat) / 9 := rat_div_nonneg (by decide) (by decide)
      by_cases h1 : k.val < I.a - j.val <;> by_cases h2 : k.val < I.u <;> simp only [h1, h2, ↓reduceIte]
      · have hre : (1 : Rat) + (δ - ε) + (2 : Rat) / 9 = (1 : Rat) + δ - ε + (2 : Rat) / 9 := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
        rw [hre]; exact h159_ge
      · rw [Rat.add_zero]
        have hre := (Rat.add_le_add_left (c := (1 : Rat) + δ - ε)).mpr h29_nn
        rw [Rat.add_zero] at hre
        have heq : (1 : Rat) + (δ - ε) = (1 : Rat) + δ - ε := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
        rw [heq]; exact Rat.le_trans hre h159_ge
      · omega
      · rw [Rat.add_zero, Rat.add_zero]
        have h := (Rat.add_le_add_left (c := (1 : Rat))).mpr h59_nn; rwa [Rat.add_zero] at h
    exact Rat.le_trans ((Rat.add_le_add_right (c := ded)).mpr hle_149) hadd
  · simp only [hkd, ↓reduceIte, Rat.add_zero]
    by_cases hku : k.val < I.u
    · have hkaj : k.val < I.a - j.val := by omega
      simp only [hku, hkaj, ↓reduceIte]
      have hSlt : I.s ⟨I.dOff + k.val, by omega⟩ < 2 * I.a :=
        (I.s_lt_two_a_iff ⟨k.val, by omega⟩).mpr hku
      have hd_le : I.dVal ⟨I.dOff + k.val, by omega⟩ ≤ I.D + 2 * I.a := by
        unfold s at hSlt; dsimp only at hSlt; have : 2 * I.a < I.D := by omega
        omega
      have h149 := I.adjusted_ge_14_9 (I_ded := 2 * I.a) (Nat.le_refl _) (I.hd_pos _) hd_le
      have hsub_nn : (0 : Rat) ≤ (2 * (I.dOff : Rat)) / ((I.D + 2 * I.a : Nat) : Rat) :=
        rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (rat_natCast_pos (by have := I.hD_pos; omega))
      have hge : (1 : Rat) + (5 : Rat) / 9 ≤ (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat) := by
        have h := rat_add_le_add h149 hsub_nn
        rw [Rat.sub_eq_add_neg, Rat.add_assoc ((2 * (I.D : Rat)) / _), Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero] at h
        exact h
      have hre : (1 : Rat) + (δ - ε) + (2 : Rat) / 9 = (1 : Rat) + δ - ε + (2 : Rat) / 9 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
      rw [hre]; exact Rat.le_trans h159_ge hge
    · simp only [hku, ↓reduceIte, Rat.add_zero]
      by_cases hkaj : k.val < I.a - j.val
      · simp only [hkaj, ↓reduceIte]
        have hd_le : I.dVal ⟨I.dOff + k.val, by omega⟩ ≤ 2 * I.D - I.bCross ha j := by
          have hle_s := I.s_sorted ⟨I.dOff + k.val, by omega⟩
            ⟨I.dOff + (I.a + I.C - 1 - j.val), by have := I.C_pos; have := I.C_le_t ha; omega⟩
            (by have := I.C_pos; dsimp only; omega)
          have hS_eq : I.s ⟨I.dOff + (I.a + I.C - 1 - j.val), by have := I.C_pos; have := I.C_le_t ha; omega⟩ =
              I.D - I.bCross ha j := by
            have hleD : I.S ⟨I.a + I.C - 1 - j.val, by omega⟩ ha ≤ I.D := Nat.min_le_left _ _
            unfold bCross S at *; dsimp only at *; omega
          have hlt2D : I.dVal ⟨I.dOff + k.val, by omega⟩ < 2 * I.D :=
            Nat.lt_of_le_of_lt (I.hd_sorted ⟨I.dOff + k.val, by omega⟩ ⟨I.r, by have := I.hn_pos; omega⟩ (by dsimp only; omega))
              I.hE0_lt_2D
          have hgtD := I.hd_gt_D ⟨I.dOff + k.val, by omega⟩
          unfold s at hle_s hS_eq; dsimp only at hle_s hS_eq; omega
        have h1 : (2 * (I.D : Rat)) / ((2 * I.D - I.bCross ha j : Nat) : Rat) ≤
            (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat) :=
          rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
            (rat_natCast_pos (I.hd_pos _)) (by exact_mod_cast hd_le)
        have hre : (1 : Rat) + (δ - ε) = (1 : Rat) + δ - ε := by rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
        rw [hre]; exact Rat.le_trans hbj_cost h1
      · simp only [hkaj, ↓reduceIte, Rat.add_zero]
        exact Rat.le_of_lt (I.mid_cost_gt_one ⟨I.dOff + k.val, by omega⟩)

/-- Helper: outer `J`-sum lower bound for `cross_outer_deadline`. -/
private theorem cross_outer_adj (I : MixedInput) (j : Fin I.H) {I_ded : Nat} {ded δ : Rat}
    (hIded_le_2a : I_ded ≤ 2 * I.a) (hδ_nn : 0 ≤ δ)
    (hδ_eq : δ = 1 - (2 * (I.D : Rat)) / (I.E ⟨I.a + j.val, by have := I.t_le_n; dsimp only [H] at *; omega⟩ : Rat))
    (hded_ge : ∀ k : Fin (I.r + I.n), I.dOff ≤ k.val → k.val < I.dOff + I_ded →
      (1 : Rat) + (5 : Rat) / 9 ≤ (2 * (I.D : Rat)) / (I.dVal k : Rat) - ded) :
    ((I.a + j.val + 1 : Nat) : Rat) * ((1 : Rat) - δ - (2 : Rat) / 3) +
      ((I_ded - I.a : Nat) : Rat) * ded ≤
      finSum (fun k : Fin I.t =>
        if decide (k.val < I.a + j.val + 1) then
          (2 * (I.D : Rat)) / (I.E ⟨k.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
        else 0) := by
  have ht_le_n := I.t_le_n
  have hda := I.dOff_add_a
  have haj1_le_t : I.a + j.val + 1 ≤ I.t := by have := j.isLt; dsimp only [H] at *; omega
  have hded_le_aj1 : I_ded - I.a ≤ I.a + j.val + 1 := by omega
  rw [finSum_split haj1_le_t]
  have htail0 : (0 : Rat) ≤ finSum (fun k : Fin (I.t - (I.a + j.val + 1)) =>
      if decide (I.a + j.val + 1 + k.val < I.a + j.val + 1) then
        (2 * (I.D : Rat)) / (I.E ⟨I.a + j.val + 1 + k.val, by omega⟩ : Rat) - (2 : Rat) / 3
      else 0) := by
    apply finSum_nonneg; intro k
    have hf : decide (I.a + j.val + 1 + k.val < I.a + j.val + 1) = false := decide_eq_false (by omega)
    simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
  have hded_o : ((I_ded - I.a : Nat) : Rat) * ded =
      finSum (fun k : Fin (I.a + j.val + 1) => if k.val < I_ded - I.a then ded else 0) := by
    rw [finSum_split hded_le_aj1]
    have h1 : finSum (fun k : Fin (I_ded - I.a) => if k.val < I_ded - I.a then ded else 0) =
        ((I_ded - I.a : Nat) : Rat) * ded := by
      have : (fun k : Fin (I_ded - I.a) => if k.val < I_ded - I.a then ded else 0) = (fun _ => ded) := by
        funext k; simp only [k.isLt, ↓reduceIte]
      rw [this, finSum_const]
    have h2 : finSum (fun k : Fin (I.a + j.val + 1 - (I_ded - I.a)) =>
        if (I_ded - I.a) + k.val < I_ded - I.a then ded else 0) = 0 := by
      have : (fun k : Fin (I.a + j.val + 1 - (I_ded - I.a)) =>
          if (I_ded - I.a) + k.val < I_ded - I.a then ded else 0) = (fun _ => (0 : Rat)) := by
        funext k
        have hne : ¬ ((I_ded - I.a) + k.val < I_ded - I.a) := by omega
        simp only [hne, ↓reduceIte]
      rw [this, finSum_const, Rat.mul_zero]
    rw [h1, h2, Rat.add_zero]
  have hpref : ((I.a + j.val + 1 : Nat) : Rat) * ((1 : Rat) - δ - (2 : Rat) / 3) +
      ((I_ded - I.a : Nat) : Rat) * ded ≤
      finSum (fun k : Fin (I.a + j.val + 1) =>
        if decide (k.val < I.a + j.val + 1) then
          (2 * (I.D : Rat)) / (I.E ⟨k.val, by omega⟩ : Rat) - (2 : Rat) / 3
        else 0) := by
    rw [← finSum_const, hded_o, ← finSum_add]
    apply finSum_le; intro k
    have ht : decide (k.val < I.a + j.val + 1) = true := decide_eq_true k.isLt
    simp only [ht, ↓reduceIte]
    by_cases hkd : k.val < I_ded - I.a
    · simp only [hkd, ↓reduceIte]
      have h149 := hded_ge ⟨I.r + k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      change (1 : Rat) + (5 : Rat) / 9 ≤ (2 * (I.D : Rat)) / (I.E ⟨k.val, by omega⟩ : Rat) - ded at h149
      have hadd := (Rat.add_le_add_right (c := ded)).mpr h149
      rw [Rat.sub_eq_add_neg, Rat.add_assoc ((2 * (I.D : Rat)) / _), Rat.neg_add_cancel, Rat.add_zero] at hadd
      have h1_le : (1 : Rat) - δ ≤ (1 : Rat) + (5 : Rat) / 9 := by
        have h1 : (1 : Rat) - δ ≤ 1 := by
          have := rat_sub_le_sub_left hδ_nn 1; rwa [Rat.sub_eq_add_neg 1 0, Rat.neg_zero, Rat.add_zero] at this
        have h2 : (1 : Rat) ≤ (1 : Rat) + (5 : Rat) / 9 := by
          have := (Rat.add_le_add_left (c := (1 : Rat))).mpr (rat_div_nonneg (by decide : (0 : Rat) ≤ 5) (by decide : (0 : Rat) < 9))
          rwa [Rat.add_zero] at this
        exact Rat.le_trans h1 h2
      have hsub := rat_sub_le_sub_right (Rat.le_trans ((Rat.add_le_add_right (c := ded)).mpr h1_le) hadd) ((2 : Rat) / 3)
      have hre : (1 : Rat) - δ + ded - (2 : Rat) / 3 = (1 : Rat) - δ - (2 : Rat) / 3 + ded := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
      rwa [hre] at hsub
    · simp only [hkd, ↓reduceIte, Rat.add_zero]
      have hEk : I.E ⟨k.val, by omega⟩ ≤ I.E ⟨I.a + j.val, by omega⟩ :=
        I.hE_sorted ⟨k.val, by omega⟩ ⟨I.a + j.val, by omega⟩ (by have := k.isLt; dsimp only; omega)
      have h1δ : (1 : Rat) - δ = (2 * (I.D : Rat)) / (I.E ⟨I.a + j.val, by omega⟩ : Rat) := by
        rw [hδ_eq, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
            ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [h1δ]
      exact rat_sub_le_sub_right (rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
        (rat_natCast_pos (I.hd_pos _)) (by exact_mod_cast hEk)) _
  have hadd := rat_add_le_add hpref htail0; rwa [Rat.add_zero] at hadd

/-- **Outer deadline at a crossing (`mixed_paths.md`, end of Section 4)**:
for every crossing index `j : Fin H`, `2 * D + crossX j ≤ E (a + j)`. -/
theorem cross_outer_deadline (I : MixedInput) (ha : I.a < 2 * I.t) (j : Fin I.H) :
    2 * I.D + I.crossX ha j ≤
      I.E ⟨I.a + j.val, by have := I.t_le_n; dsimp only [H] at *; omega⟩ := by
  have hH_pos : 0 < I.H := by have := j.isLt; omega
  have hcnt := I.count_identities ha
  have ht_le_n := I.t_le_n
  have hDpos := I.hD_pos
  have hda := I.dOff_add_a
  have ha_eq : I.C + I.g = I.a := by
    have h1 := hcnt.2.2.2.1; dsimp only [H] at hH_pos; omega
  have hfirst : 2 * I.D + (I.g + I.u + (j.val + 1)) ≤ I.E ⟨I.a + j.val, by dsimp only [H] at *; omega⟩ := by
    have h4 := I.eq4 ⟨I.a + j.val, by dsimp only [H] at *; omega⟩ (by dsimp only; omega)
    dsimp only at h4; omega
  have hsecond : 2 * I.D + (I.bCross ha j + I.q + I.u + (j.val + 1)) ≤
      I.E ⟨I.a + j.val, by dsimp only [H] at *; omega⟩ := by
    apply Classical.byContradiction
    intro hlt
    let E0 := I.E ⟨I.a + j.val, by dsimp only [H] at *; omega⟩
    let bj := I.bCross ha j
    have hE0_ge_2D : 2 * I.D ≤ E0 := by dsimp only [E0]; omega
    have hE0_lt_3D : E0 < 3 * I.D := by
      have hcb := (I.crossX_bounds ha j).2; unfold crossX at hcb; dsimp only [E0, bj]; omega
    have hE0_pos : (0 : Rat) < (E0 : Rat) := rat_natCast_pos (by omega)
    let δ : Rat := 1 - (2 * (I.D : Rat)) / (E0 : Rat)
    let m : Nat := I.q + I.u + (j.val + 1)
    let ε : Rat := (m : Rat) / (2 * (I.D : Rat))
    have hδ_nn : (0 : Rat) ≤ δ := by
      dsimp only [δ]
      have hle : (2 * (I.D : Rat)) / (E0 : Rat) ≤ 1 := by
        rw [rat_div_le_iff hE0_pos, Rat.one_mul]
        have hcast : ((2 * I.D : Nat) : Rat) ≤ (E0 : Rat) := by exact_mod_cast hE0_ge_2D
        rwa [Rat.natCast_mul 2 I.D] at hcast
      have := rat_sub_le_sub_left hle 1; rwa [Rat.sub_self] at this
    have hδ_lt_third : δ < (1 : Rat) / 3 := by
      dsimp only [δ]
      have h23_lt : (2 : Rat) / 3 < (2 * (I.D : Rat)) / (E0 : Rat) := by
        rw [rat_lt_div_iff hE0_pos]
        have hmul := Rat.mul_lt_mul_of_pos_right (show (E0 : Rat) < 3 * (I.D : Rat) by
          have hcast : (E0 : Rat) < ((3 * I.D : Nat) : Rat) := by exact_mod_cast hE0_lt_3D
          rwa [Rat.natCast_mul 3 I.D] at hcast) (by decide : (0 : Rat) < 2)
        have hlt3 : (2 : Rat) / 3 * (E0 : Rat) * 3 < 2 * (I.D : Rat) * 3 := by
          rw [rat_mul_right_comm ((2 : Rat) / 3), rat_div_mul_cancel (by decide),
              Rat.mul_comm (2 : Rat) (E0 : Rat), Rat.mul_comm (2 * (I.D : Rat)) 3,
              ← Rat.mul_assoc 3 2 (I.D : Rat), Rat.mul_comm 3 2, Rat.mul_assoc 2 3 (I.D : Rat),
              Rat.mul_comm 2 (3 * (I.D : Rat))]
          exact hmul
        have hinv := Rat.mul_lt_mul_of_pos_right hlt3 (Rat.inv_pos.mpr (by decide : (0 : Rat) < 3))
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (by decide), Rat.mul_one,
             Rat.mul_assoc, Rat.mul_inv_cancel _ (by decide), Rat.mul_one] at hinv
      have hsub := rat_sub_lt_sub_left h23_lt 1
      have h1_23 : (1 : Rat) - (2 : Rat) / 3 = (1 : Rat) / 3 := by
        have heq : ((1 : Rat) - (2 : Rat) / 3) * 3 = ((1 : Rat) / 3) * 3 := by
          rw [rat_sub_mul, Rat.one_mul, rat_div_mul_cancel (by decide), rat_div_mul_cancel (by decide)]
          have h3 : ((3 : Nat) : Rat) = ((1 : Nat) : Rat) + ((2 : Nat) : Rat) := by rw [← Rat.natCast_add]
          change ((3 : Nat) : Rat) - ((2 : Nat) : Rat) = ((1 : Nat) : Rat)
          rw [h3, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have hinv := congrArg (· * (3 : Rat)⁻¹) heq
        rw [Rat.mul_assoc ((1 : Rat) - _), Rat.mul_inv_cancel _ (by decide), Rat.mul_one,
            Rat.mul_assoc ((1 : Rat) / 3), Rat.mul_inv_cancel _ (by decide), Rat.mul_one] at hinv
        exact hinv
      rwa [h1_23] at hsub
    have hε_nn : (0 : Rat) ≤ ε := rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) (rat_natCast_pos hDpos))
    have h2D_bj_pos : 0 < 2 * I.D - bj := by have := (I.crossX_bounds ha j).2; dsimp only [bj]; omega
    have hbj_cost : (1 : Rat) + δ - ε ≤ (2 * (I.D : Rat)) / ((2 * I.D - bj : Nat) : Rat) := by
      have ham := am_hm_two I.D (2 * I.D - bj) E0 h2D_bj_pos (by omega)
      have hsum_le : (2 * I.D - bj) + E0 ≤ 4 * I.D + m := by
        have hbj_le_D : bj ≤ I.D := by dsimp only [bj, bCross]; omega
        dsimp only [E0, bj, m] at hlt ⊢; omega
      have hdiv_le : (8 * (I.D : Rat)) / ((4 * I.D + m : Nat) : Rat) ≤
          (8 * (I.D : Rat)) / (((2 * I.D - bj) + E0 : Nat) : Rat) :=
        rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
          (rat_natCast_pos (by omega)) (by exact_mod_cast hsum_le)
      have h2sub := Rat.le_trans (two_sub_eps_le I.D m hDpos) (Rat.le_trans hdiv_le ham)
      have hsub := rat_sub_le_sub_right h2sub ((2 * (I.D : Rat)) / (E0 : Rat))
      rw [Rat.sub_eq_add_neg (_ + _), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
      have hl : (2 : Rat) - ε - (2 * (I.D : Rat)) / (E0 : Rat) = (1 : Rat) + δ - ε := by
        dsimp only [δ]
        have h2 : (2 : Rat) = 1 + 1 := by
          change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
        rw [h2, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
      rwa [hl] at hsub
    rcases I.prefix_adjustment with ⟨I_ded, hIded_le_at, hIded_cases, hIded_bound⟩
    have hIded_le_2a : I_ded ≤ 2 * I.a := by
      rcases hIded_cases with rfl | ⟨_, _, hle_Di⟩
      · omega
      · exact I.prefix_ded_le_two_a hIded_le_at hle_Di
    let ded : Rat := if I_ded = 0 then 0 else (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat)
    have hded_ge : ∀ k : Fin (I.r + I.n), I.dOff ≤ k.val → k.val < I.dOff + I_ded →
        (1 : Rat) + (5 : Rat) / 9 ≤ (2 * (I.D : Rat)) / (I.dVal k : Rat) - ded := by
      intro k hk1 hk2
      rcases hIded_cases with rfl | ⟨_, hIded_pos, hle_Di⟩
      · omega
      · dsimp only [ded]
        have hne : I_ded ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        exact I.adjusted_ge_14_9 hIded_le_2a (I.hd_pos k) (hle_Di k hk2)
    have h159_ge : (1 : Rat) + δ - ε + (2 : Rat) / 9 ≤ (1 : Rat) + (5 : Rat) / 9 := by
      have h13_29 : (1 : Rat) / 3 + (2 : Rat) / 9 = (5 : Rat) / 9 := by
        have h13 : (1 : Rat) / 3 = (3 : Rat) / 9 := by
          apply rat_div_eq_of_eq_mul (by decide)
          rw [rat_div_mul_eq (by decide) (by
            change ((3 : Nat) : Rat) * ((3 : Nat) : Rat) = ((1 : Nat) : Rat) * ((9 : Nat) : Rat)
            rw [← Rat.natCast_mul, ← Rat.natCast_mul])]; rfl
        rw [h13, ← rat_add_div]; congr 1
        change ((3 : Nat) : Rat) + ((2 : Nat) : Rat) = ((5 : Nat) : Rat); rw [← Rat.natCast_add]
      have hδε : δ - ε ≤ (1 : Rat) / 3 := by
        have h1 : δ - ε ≤ δ := by
          have := rat_sub_le_sub_left hε_nn δ
          rwa [Rat.sub_eq_add_neg δ 0, Rat.neg_zero, Rat.add_zero] at this
        exact Rat.le_trans h1 (Rat.le_of_lt hδ_lt_third)
      have h2 := (Rat.add_le_add_right (c := (2 : Rat) / 9)).mpr ((Rat.add_le_add_left (c := (1 : Rat))).mpr hδε)
      rw [Rat.add_assoc (1 : Rat) ((1 : Rat) / 3), h13_29] at h2
      have hre : (1 : Rat) + (δ - ε) + (2 : Rat) / 9 = (1 : Rat) + δ - ε + (2 : Rat) / 9 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
      rwa [hre] at h2
    have hmid_adj := I.cross_mid_adj ha j h159_ge hbj_cost hded_ge
    have hJ_ge := I.cross_outer_adj j hIded_le_2a hδ_nn rfl hded_ge
    let J : Fin I.t → Bool := fun k => decide (k.val < I.a + j.val + 1)
    have hout := I.eq2 J
    have hbudget := I.hbudget
    rw [finSum_split (by omega : I.r ≤ I.r + I.n),
        finSum_split (by have := I.dOff_lt_r; omega : I.dOff ≤ I.r)] at hbudget
    have hout_eq : finSum (fun i : Fin (I.r + I.n - I.r) =>
        (2 * (I.D : Rat)) / (I.dVal ⟨I.r + i.val, by omega⟩ : Rat)) =
        finSum (fun k : Fin I.n => (2 * (I.D : Rat)) / (I.E k : Rat)) :=
      finSum_congr_len (by omega) (fun _ => rfl)
    rw [hout_eq] at hbudget
    have hpref_q : (2 * (I.dOff : Rat) - (I_ded : Rat) * ded) + I.beta * (I.q : Rat) ≤
        finSum (fun k : Fin I.dOff => (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; omega⟩ : Rat)) +
        (I.q : Rat) / 2 := by
      have hbq_eq : I.beta * (I.q : Rat) = (I.q : Rat) / 2 - (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat) := by
        unfold beta; rw [rat_sub_mul]; congr 1
        · rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        · rw [Rat.div_def, Rat.div_def, rat_mul_right_comm]
      by_cases hI0 : I_ded = 0
      · simp only [hI0, ↓reduceIte] at hIded_bound
        dsimp only [ded]; simp only [hI0, ↓reduceIte, Rat.mul_zero]
        rw [Rat.sub_eq_add_neg _ 0, Rat.neg_zero, Rat.add_zero, hbq_eq]
        have hre : 2 * (I.dOff : Rat) + ((I.q : Rat) / 2 - (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)) =
            (2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)) + (I.q : Rat) / 2 := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
        rw [hre]; exact (Rat.add_le_add_right (c := (I.q : Rat) / 2)).mpr hIded_bound
      · simp only [hI0, ↓reduceIte] at hIded_bound
        dsimp only [ded]; simp only [hI0, ↓reduceIte]
        have hmul_eq : (I_ded : Rat) * ((2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat)) =
            (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
          rw [rat_mul_div_assoc, Rat.mul_comm (I_ded : Rat)]
        rw [hmul_eq]
        have hbq_le : I.beta * (I.q : Rat) ≤ (I.q : Rat) / 2 := by
          rw [hbq_eq, Rat.sub_eq_add_neg]
          have hnn : (0 : Rat) ≤ (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat) :=
            rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)
              (rat_natCast_pos hDpos)
          have hneg : -((2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)) ≤ 0 := by
            have := (Rat.add_le_add_right (c := -((2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)))).mpr hnn
            rwa [Rat.zero_add, Rat.add_neg_cancel] at this
          have hle := (Rat.add_le_add_left (c := (I.q : Rat) / 2)).mpr hneg
          rwa [Rat.add_zero] at hle
        exact rat_add_le_add hIded_bound hbq_le
    have hded_cancel : ((min I.a I_ded : Nat) : Rat) * ded + ((I_ded - I.a : Nat) : Rat) * ded = (I_ded : Rat) * ded := by
      rw [← Rat.add_mul, ← Rat.natCast_add]; congr 1; exact congrArg Nat.cast (by omega)
    have htot := Rat.le_trans
      (rat_add_le_add (rat_add_le_add hpref_q hmid_adj)
        (rat_add_le_add (Rat.le_refl (a := (2 * (I.t : Rat)) / 3)) hJ_ge))
      (by
        have h1 := Rat.le_trans (rat_add_le_add (Rat.le_refl (a := finSum (fun k : Fin I.dOff =>
          (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; omega⟩ : Rat)) +
          finSum (fun k : Fin (I.r - I.dOff) => (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat)))) hout) hbudget
        have hre : (finSum (fun k : Fin I.dOff =>
            (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; omega⟩ : Rat)) + (I.q : Rat) / 2 +
            finSum (fun k : Fin (I.r - I.dOff) => (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat))) +
            ((2 * (I.t : Rat)) / 3 + finSum (fun k : Fin I.t =>
              if J k then (2 * (I.D : Rat)) / (I.E ⟨k.val, by omega⟩ : Rat) - (2 : Rat) / 3 else 0)) =
            (finSum (fun k : Fin I.dOff =>
              (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; omega⟩ : Rat)) +
            finSum (fun k : Fin (I.r - I.dOff) => (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat))) +
            ((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2 + finSum (fun k : Fin I.t =>
              if J k then (2 * (I.D : Rat)) / (I.E ⟨k.val, by omega⟩ : Rat) - (2 : Rat) / 3 else 0)) := by ac_rfl
        rw [hre]; exact h1)
    have h2r_eq : 2 * (I.r : Rat) = 2 * (I.dOff : Rat) + 2 * (I.a : Rat) := by
      have hda' : (I.r : Rat) = (I.dOff : Rat) + (I.a : Rat) := by rw [← Rat.natCast_add, hda]
      rw [hda', Rat.mul_add]
    have hlhs_eq :
        ((2 * (I.dOff : Rat) - (I_ded : Rat) * ded) + I.beta * (I.q : Rat) +
          ((I.a : Rat) + ((I.a - j.val : Nat) : Rat) * (δ - ε) + (I.u : Rat) * ((2 : Rat) / 9) +
            ((min I.a I_ded : Nat) : Rat) * ded)) +
        ((2 * (I.t : Rat)) / 3 +
          (((I.a + j.val + 1 : Nat) : Rat) * ((1 : Rat) - δ - (2 : Rat) / 3) +
            ((I_ded - I.a : Nat) : Rat) * ded)) =
        2 * (I.r : Rat) +
          (((j.val + 1 : Nat) : Rat) - ((2 * j.val + 1 : Nat) : Rat) * δ +
            (2 * ((I.H - (j.val + 1) : Nat) : Rat)) / 3 + I.beta * (I.q : Rat) +
            (I.u : Rat) * ((2 : Rat) / 9) - ((I.a - j.val : Nat) : Rat) * ε) := by
      rw [h2r_eq, rat_mul_sub ((I.a - j.val : Nat) : Rat), rat_mul_sub ((I.a + j.val + 1 : Nat) : Rat),
          rat_mul_sub ((I.a + j.val + 1 : Nat) : Rat), Rat.mul_one]
      have h_t_split : (2 * (I.t : Rat)) / 3 - ((I.a + j.val + 1 : Nat) : Rat) * ((2 : Rat) / 3) =
          (2 * ((I.H - (j.val + 1) : Nat) : Rat)) / 3 := by
        have ht_eq : I.t = (I.a + j.val + 1) + (I.H - (j.val + 1)) := by
          have := j.isLt; dsimp only [H] at *; omega
        rw [ht_eq, Rat.natCast_add, Rat.mul_add, rat_add_div,
            rat_mul_div_assoc ((I.a + j.val + 1 : Nat) : Rat) 2 3, Rat.mul_comm ((I.a + j.val + 1 : Nat) : Rat) 2,
            Rat.sub_eq_add_neg, Rat.add_comm ((2 * ((I.a + j.val + 1 : Nat) : Rat)) / 3),
            Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      have h_δ_split : ((I.a - j.val : Nat) : Rat) * δ - ((I.a + j.val + 1 : Nat) : Rat) * δ =
          -(((2 * j.val + 1 : Nat) : Rat) * δ) := by
        have hnat : (I.a - j.val) + (2 * j.val + 1) = I.a + j.val + 1 := by have := j.isLt; omega
        rw [← hnat, Rat.natCast_add, Rat.add_mul, Rat.sub_eq_add_neg, Rat.neg_add,
            ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      have h_a_split : (I.a : Rat) + ((I.a + j.val + 1 : Nat) : Rat) = 2 * (I.a : Rat) + ((j.val + 1 : Nat) : Rat) := by
        rw [rat_two_mul (I.a : Rat), show I.a + j.val + 1 = I.a + (j.val + 1) by omega,
            Rat.natCast_add, Rat.add_assoc]
      have hded0 : -((I_ded : Rat) * ded) + (((min I.a I_ded : Nat) : Rat) * ded + ((I_ded - I.a : Nat) : Rat) * ded) = 0 := by
        rw [hded_cancel, Rat.neg_add_cancel]
      simp only [Rat.sub_eq_add_neg] at h_t_split h_δ_split ⊢
      calc (2 * (I.dOff : Rat) + -((I_ded : Rat) * ded) + I.beta * (I.q : Rat) +
            ((I.a : Rat) + (((I.a - j.val : Nat) : Rat) * δ + -(((I.a - j.val : Nat) : Rat) * ε)) +
              (I.u : Rat) * ((2 : Rat) / 9) + ((min I.a I_ded : Nat) : Rat) * ded)) +
            ((2 * (I.t : Rat)) / 3 +
              ((((I.a + j.val + 1 : Nat) : Rat) + -(((I.a + j.val + 1 : Nat) : Rat) * δ) +
                -(((I.a + j.val + 1 : Nat) : Rat) * ((2 : Rat) / 3))) + ((I_ded - I.a : Nat) : Rat) * ded))
          = 2 * (I.dOff : Rat) + ((I.a : Rat) + ((I.a + j.val + 1 : Nat) : Rat)) +
            (((I.a - j.val : Nat) : Rat) * δ + -(((I.a + j.val + 1 : Nat) : Rat) * δ)) +
            ((2 * (I.t : Rat)) / 3 + -(((I.a + j.val + 1 : Nat) : Rat) * ((2 : Rat) / 3))) +
            I.beta * (I.q : Rat) + (I.u : Rat) * ((2 : Rat) / 9) + -(((I.a - j.val : Nat) : Rat) * ε) +
            (-((I_ded : Rat) * ded) + (((min I.a I_ded : Nat) : Rat) * ded + ((I_ded - I.a : Nat) : Rat) * ded)) := by ac_rfl
        _ = 2 * (I.dOff : Rat) + 2 * (I.a : Rat) +
            (((j.val + 1 : Nat) : Rat) + -(((2 * j.val + 1 : Nat) : Rat) * δ) +
              (2 * ((I.H - (j.val + 1) : Nat) : Rat)) / 3 + I.beta * (I.q : Rat) +
              (I.u : Rat) * ((2 : Rat) / 9) + -(((I.a - j.val : Nat) : Rat) * ε)) := by
            rw [h_a_split, h_δ_split, h_t_split, hded0, Rat.add_zero]; ac_rfl
    rw [hlhs_eq] at htot
    have hcomb_le := (Rat.add_le_add_left (c := 2 * (I.r : Rat))).mp
      (Rat.le_trans htot (by rw [Rat.add_zero]; exact Rat.le_refl))
    exact (Rat.not_le.mpr (I.cross_pos_contradiction j hδ_lt_third hε_nn rfl)) hcomb_le
  unfold crossX; omega

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
