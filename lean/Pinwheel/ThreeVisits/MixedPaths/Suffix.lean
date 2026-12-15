import Pinwheel.ThreeVisits.MixedPaths.Prefix

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Active suffix and prefix adjustment (`mixed_paths.md`, Section 2)

Defines the capped slacks `s`, inactive prefix length `dOff`, active middle count `a = r - dOff`,
and `beta = 1/2 - 2 * dOff / D`. Proves `dOff < r`, Eq. (3) (`2t ≤ 3a`, `β ≥ 3/14 + 2a/(7r) ≥ a/(2r)`),
and packages the Section 2 prefix adjustment (`prefix_adjustment`).
-/

namespace MixedInput

/-- Capped slack `s_i = min(D, d_i - D)` for `0 ≤ i < r + t`. -/
def s (I : MixedInput) (i : Fin (I.r + I.t)) : Nat :=
  min I.D (I.dVal ⟨i.val, by have := I.t_le_n; omega⟩ - I.D)

theorem s_pos (I : MixedInput) (i : Fin (I.r + I.t)) : 1 ≤ I.s i := by
  unfold s
  have hD := I.hD_pos
  have hgt := I.hd_gt_D ⟨i.val, by have := I.t_le_n; omega⟩
  omega

theorem s_sorted (I : MixedInput) (i j : Fin (I.r + I.t)) (hij : i.val ≤ j.val) :
    I.s i ≤ I.s j := by
  unfold s
  have h := I.hd_sorted ⟨i.val, by have := I.t_le_n; omega⟩ ⟨j.val, by have := I.t_le_n; omega⟩ (by dsimp only; omega)
  omega

/-- Suffix condition at offset `d`: `s_{d + i} ≥ max(i + 1, q)` for all `d + i < r + t`. -/
def suffixOk (I : MixedInput) (d : Nat) : Bool :=
  (List.finRange (I.r + I.t - d)).all (fun i =>
    decide (max (i.val + 1) I.q ≤ I.s ⟨d + i.val, by omega⟩))

theorem suffixOk_iff (I : MixedInput) (d : Nat) :
    I.suffixOk d = true ↔
      ∀ i : Nat, (h : d + i < I.r + I.t) → max (i + 1) I.q ≤ I.s ⟨d + i, h⟩ := by
  unfold suffixOk
  rw [List.all_eq_true]
  constructor
  · intro hall i hi
    have hmem : (⟨i, by omega⟩ : Fin (I.r + I.t - d)) ∈ List.finRange (I.r + I.t - d) :=
      List.mem_finRange _
    exact of_decide_eq_true (hall _ hmem)
  · intro h i _
    exact decide_eq_true (h i.val (by omega))

theorem suffixOk_top (I : MixedInput) : I.suffixOk (I.r + I.t) = true := by
  rw [suffixOk_iff]; intro i hi; omega

private def findFirstTrue (p : Nat → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc => if p acc then acc else findFirstTrue p fuel (acc + 1)

private theorem findFirstTrue_spec (p : Nat → Bool) :
    ∀ fuel acc, (∃ k, acc ≤ k ∧ k ≤ acc + fuel ∧ p k = true) →
      let res := findFirstTrue p fuel acc
      acc ≤ res ∧ res ≤ acc + fuel ∧ p res = true ∧ ∀ j, acc ≤ j → j < res → p j = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc ⟨k, hk1, hk2, hpk⟩
    have : k = acc := by omega
    subst this
    unfold findFirstTrue
    refine ⟨Nat.le_refl _, by omega, hpk, fun j hj1 hj2 => by omega⟩
  | succ f ih =>
    intro acc ⟨k, hk1, hk2, hpk⟩
    unfold findFirstTrue
    cases hp : p acc with
    | true =>
      simp only [↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, hp, fun j hj1 hj2 => by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : k ≠ acc := by intro heq; subst heq; rw [hp] at hpk; cases hpk
      have hrec := ih (acc + 1) ⟨k, by omega, by omega, hpk⟩
      refine ⟨by omega, by omega, hrec.2.2.1, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = acc
      · subst hj; exact hp
      · exact hrec.2.2.2 j (by omega) hj2

/-- Number `d` of inactive middle tasks removed to form the longest valid active suffix. -/
def dOff (I : MixedInput) : Nat :=
  findFirstTrue I.suffixOk (I.r + I.t) 0

theorem dOff_le (I : MixedInput) : I.dOff ≤ I.r + I.t := by
  have h := (findFirstTrue_spec I.suffixOk (I.r + I.t) 0 ⟨I.r + I.t, by omega, by omega, I.suffixOk_top⟩).2.1
  unfold dOff; omega

theorem dOff_suffixOk (I : MixedInput) :
    ∀ i : Nat, (h : I.dOff + i < I.r + I.t) → max (i + 1) I.q ≤ I.s ⟨I.dOff + i, h⟩ :=
  (I.suffixOk_iff I.dOff).mp
    (findFirstTrue_spec I.suffixOk (I.r + I.t) 0 ⟨I.r + I.t, by omega, by omega, I.suffixOk_top⟩).2.2.1

/-- Failure witness when `dOff > 0`: some `0 ≤ iw ≤ r + t - dOff` with `s_{dOff - 1 + iw} ≤ max iw (q - 1)`. -/
theorem dOff_witness (I : MixedInput) (hd : 0 < I.dOff) :
    ∃ iw : Nat, ∃ h : I.dOff - 1 + iw < I.r + I.t, I.s ⟨I.dOff - 1 + iw, h⟩ ≤ max iw (I.q - 1) := by
  have hfail : I.suffixOk (I.dOff - 1) = false :=
    (findFirstTrue_spec I.suffixOk (I.r + I.t) 0 ⟨I.r + I.t, by omega, by omega, I.suffixOk_top⟩).2.2.2
      (I.dOff - 1) (Nat.zero_le _) (by unfold dOff at hd ⊢; omega)
  have hnot : ¬ (∀ i : Nat, (h : I.dOff - 1 + i < I.r + I.t) →
      max (i + 1) I.q ≤ I.s ⟨I.dOff - 1 + i, h⟩) := by
    intro hall; have := (I.suffixOk_iff (I.dOff - 1)).mpr hall; rw [this] at hfail; cases hfail
  apply Classical.byContradiction
  intro hno
  apply hnot
  intro i hi
  by_cases hlt : I.s ⟨I.dOff - 1 + i, hi⟩ < max (i + 1) I.q
  · exfalso; apply hno; exact ⟨i, hi, by omega⟩
  · omega

/-- `β = 1/2 - 2 * dOff / D`. -/
def beta (I : MixedInput) : Rat :=
  (1 : Rat) / 2 - (2 * (I.dOff : Rat)) / (I.D : Rat)

/-- Algebraic helper: `2 - 2q/D ≤ 2D/(D + q)` for `0 < D`. -/
private theorem two_sub_two_q_div_le (D q : Nat) (hD : 0 < D) :
    (2 : Rat) - (2 * (q : Rat)) / (D : Rat) ≤ (2 * (D : Rat)) / ((D + q : Nat) : Rat) := by
  have hDpos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
  have hDq_pos : (0 : Rat) < ((D + q : Nat) : Rat) := rat_natCast_pos (by omega)
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos hDpos hDq_pos)
  rw [rat_sub_mul, ← Rat.mul_assoc ((2 * (q : Rat)) / (D : Rat)),
      rat_div_mul_cancel (rat_ne_zero_of_pos hDpos),
      rat_div_mul_eq (rat_ne_zero_of_pos hDq_pos) (show (2 * (D : Rat)) * ((D : Rat) * ((D + q : Nat) : Rat)) =
        (2 * (D : Rat) * (D : Rat)) * ((D + q : Nat) : Rat) by rw [← Rat.mul_assoc])]
  rw [Rat.natCast_add]
  have hexp : 2 * ((D : Rat) * ((D : Rat) + (q : Rat))) -
      2 * (q : Rat) * ((D : Rat) + (q : Rat)) =
      2 * (D : Rat) * (D : Rat) - 2 * (q : Rat) * (q : Rat) := by
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, ← Rat.mul_assoc 2 (D : Rat),
        ← Rat.mul_assoc 2 (D : Rat), rat_mul_right_comm 2 (q : Rat) (D : Rat),
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.add_assoc (2 * (D : Rat) * (D : Rat)),
        ← Rat.add_assoc (2 * (D : Rat) * (q : Rat)),
        Rat.add_neg_cancel, Rat.zero_add]
  rw [hexp, Rat.sub_eq_add_neg]
  have hq2 : (0 : Rat) ≤ 2 * (q : Rat) * (q : Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg
  have hneg : -(2 * (q : Rat) * (q : Rat)) ≤ 0 := by
    have := (Rat.add_le_add_right (c := -(2 * (q : Rat) * (q : Rat)))).mpr hq2
    rwa [Rat.zero_add, Rat.add_neg_cancel] at this
  have hle := (Rat.add_le_add_left (c := 2 * (D : Rat) * (D : Rat))).mpr hneg
  rwa [Rat.add_zero] at hle

/-- Algebraic helper: `2 * m - 2 * m * w / (D + w) = m * (2D / (D + w))`. -/
private theorem two_mul_sub_ded_eq (D m w : Nat) (hD : 0 < D) :
    2 * (m : Rat) - (2 * (m : Rat) * (w : Rat)) / ((D + w : Nat) : Rat) =
      (m : Rat) * ((2 * (D : Rat)) / ((D + w : Nat) : Rat)) := by
  have hDw_pos : (0 : Rat) < ((D + w : Nat) : Rat) := rat_natCast_pos (by omega)
  have hne : ((D + w : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hDw_pos
  have heq : (2 * (m : Rat) - (2 * (m : Rat) * (w : Rat)) / ((D + w : Nat) : Rat)) * ((D + w : Nat) : Rat) =
      ((m : Rat) * ((2 * (D : Rat)) / ((D + w : Nat) : Rat))) * ((D + w : Nat) : Rat) := by
    rw [rat_sub_mul, rat_div_mul_cancel hne, Rat.mul_assoc (m : Rat), rat_div_mul_cancel hne,
        Rat.natCast_add, Rat.mul_add, Rat.sub_eq_add_neg, Rat.add_assoc,
        Rat.add_neg_cancel, Rat.add_zero, Rat.mul_comm (m : Rat) (2 * (D : Rat)),
        rat_mul_right_comm 2 (D : Rat) (m : Rat)]
  have hinv := congrArg (fun x => x * ((D + w : Nat) : Rat)⁻¹) heq
  rw [Rat.mul_assoc (2 * (m : Rat) - _), Rat.mul_inv_cancel _ hne, Rat.mul_one,
      Rat.mul_assoc ((m : Rat) * _), Rat.mul_inv_cancel _ hne, Rat.mul_one] at hinv
  exact hinv

/-- Section 2 deduction witness: either no deduction (`I_ded = 0`, `β q` covers `dOff` loss)
or `q ≤ I_ded` with `0 < I_ded ≤ r + t - dOff`, all first `dOff + I_ded` deadlines `≤ D + I_ded`,
and subtracting `2 * dOff / (D + I_ded)` from each of the first `I_ded` active tasks covers the loss. -/
theorem prefix_adjustment (I : MixedInput) :
    ∃ I_ded : Nat,
      I_ded ≤ I.r + I.t - I.dOff ∧
      (I_ded = 0 ∨ (I.q ≤ I_ded ∧ 0 < I_ded ∧
        ∀ k : Fin (I.r + I.n), k.val < I.dOff + I_ded → I.dVal k ≤ I.D + I_ded)) ∧
      (2 * (I.dOff : Rat) -
        (if I_ded = 0 then (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)
         else (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat)) ≤
        finSum (fun k : Fin I.dOff => (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; have := I.t_le_n; omega⟩ : Rat))) := by
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have h2Dnn : (0 : Rat) ≤ 2 * (I.D : Rat) := Rat.mul_nonneg (by decide) (Rat.le_of_lt hDpos)
  by_cases hd0 : I.dOff = 0
  · refine ⟨0, by omega, Or.inl rfl, ?_⟩
    simp only [↓reduceIte, hd0]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0, Rat.mul_zero, Rat.zero_mul, Rat.div_def, Rat.zero_mul, Rat.sub_self]
    exact finSum_nonneg (fun k => rat_div_nonneg h2Dnn (rat_natCast_pos (I.hd_pos _)))
  · rcases I.dOff_witness (by omega) with ⟨iw, hiw_lt, hiw_s⟩
    by_cases hiw_q : iw < I.q
    · refine ⟨0, by omega, Or.inl rfl, ?_⟩
      simp only [↓reduceIte]
      have hq_lt_D : I.q < I.D := by have := I.t_add_q_lt_two_r; have := I.hDr; omega
      have hconst : 2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat) =
          finSum (fun _ : Fin I.dOff => (2 : Rat) - (2 * (I.q : Rat)) / (I.D : Rat)) := by
        rw [finSum_const, rat_mul_sub, Rat.mul_comm (I.dOff : Rat) 2, rat_mul_div_assoc,
            Rat.mul_comm (I.dOff : Rat), Rat.mul_assoc 2 (I.q : Rat), Rat.mul_comm (I.q : Rat),
            ← Rat.mul_assoc 2 (I.dOff : Rat)]
      rw [hconst]
      apply finSum_le
      intro k
      have hkd : I.dVal ⟨k.val, by have := I.dOff_le; have := I.t_le_n; omega⟩ ≤ I.D + I.q := by
        have h1 := I.hd_sorted ⟨k.val, by have := I.dOff_le; have := I.t_le_n; omega⟩
          ⟨I.dOff - 1 + iw, by have := I.t_le_n; omega⟩ (by dsimp only; omega)
        unfold s at hiw_s; dsimp only at hiw_s; omega
      exact Rat.le_trans (two_sub_two_q_div_le I.D I.q I.hD_pos)
        (rat_div_le_div_of_le_right h2Dnn (rat_natCast_pos (I.hd_pos _)) (by exact_mod_cast hkd))
    · have hiw_pos : 0 < iw := by have := I.s_pos ⟨I.dOff - 1 + iw, hiw_lt⟩; omega
      have hiw_lt_D : iw < I.D := by have := I.two_t_lt_three_r; have := I.hDr; omega
      have hd_le_Diw : ∀ k : Fin (I.r + I.n), k.val < I.dOff + iw → I.dVal k ≤ I.D + iw := by
        intro k hk
        have h1 := I.hd_sorted k ⟨I.dOff - 1 + iw, by have := I.t_le_n; omega⟩ (by dsimp only; omega)
        unfold s at hiw_s; dsimp only at hiw_s; omega
      refine ⟨iw, by omega, Or.inr ⟨by omega, hiw_pos, hd_le_Diw⟩, ?_⟩
      have hne0 : iw ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      rw [two_mul_sub_ded_eq I.D I.dOff iw I.hD_pos, ← finSum_const]
      apply finSum_le
      intro k
      have hkd := hd_le_Diw ⟨k.val, by have := I.dOff_le; have := I.t_le_n; omega⟩ (by dsimp only; omega)
      exact rat_div_le_div_of_le_right h2Dnn (rat_natCast_pos (I.hd_pos _)) (by exact_mod_cast hkd)

/-- Helper for `dOff_lt_r`: if `r ≤ dOff`, `0 < iw`, `dOff + iw ≤ r + t`, and all `k < dOff + iw`
satisfy `dVal k ≤ D + iw`, then total cost exceeds `2r`. -/
private theorem dOff_lt_r_of_ge_q (I : MixedInput) (hr_le_d : I.r ≤ I.dOff) {iw : Nat}
    (hiw_pos : 0 < iw) (hsplit : I.dOff + iw ≤ I.r + I.n)
    (hle : ∀ k : Fin (I.r + I.n), k.val < I.dOff + iw → I.dVal k ≤ I.D + iw) : False := by
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have h2Dnn : (0 : Rat) ≤ 2 * (I.D : Rat) := Rat.mul_nonneg (by decide) (Rat.le_of_lt hDpos)
  have hbudget := I.hbudget
  rw [finSum_split hsplit] at hbudget
  have htail_nn : 0 ≤ finSum (fun k : Fin (I.r + I.n - (I.dOff + iw)) =>
      (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + iw + k.val, by omega⟩ : Rat)) :=
    finSum_nonneg (fun k => rat_div_nonneg h2Dnn (rat_natCast_pos (I.hd_pos _)))
  have hsum_ge : ((I.dOff + iw : Nat) : Rat) * ((2 * (I.D : Rat)) / ((I.D + iw : Nat) : Rat)) ≤
      finSum (fun k : Fin (I.dOff + iw) => (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by omega⟩ : Rat)) := by
    rw [← finSum_const]
    apply finSum_le
    intro k
    exact rat_div_le_div_of_le_right h2Dnn (rat_natCast_pos (I.hd_pos _))
      (by exact_mod_cast hle ⟨k.val, by omega⟩ k.isLt)
  have hgt : 2 * (I.r : Rat) < ((I.dOff + iw : Nat) : Rat) * ((2 * (I.D : Rat)) / ((I.D + iw : Nat) : Rat)) := by
    have hDi_pos : (0 : Rat) < ((I.D + iw : Nat) : Rat) := rat_natCast_pos (by have := I.hD_pos; omega)
    rw [rat_mul_div_assoc, rat_lt_div_iff hDi_pos]
    have hnat : 2 * I.r * (I.D + iw) < (I.dOff + iw) * (2 * I.D) := by
      have h1 : I.r * iw < I.D * iw := Nat.mul_lt_mul_of_pos_right (by have := I.hDr; have := I.hr; omega) hiw_pos
      have h2 : I.r * I.D ≤ I.dOff * I.D := Nat.mul_le_mul_right I.D hr_le_d
      rw [Nat.mul_add, Nat.add_mul]
      have : 2 * I.r * I.D = 2 * (I.r * I.D) := Nat.mul_assoc 2 I.r I.D
      have : 2 * I.r * iw = 2 * (I.r * iw) := Nat.mul_assoc 2 I.r iw
      have : I.dOff * (2 * I.D) = 2 * (I.dOff * I.D) := by rw [Nat.mul_comm I.dOff (2 * I.D), Nat.mul_assoc, Nat.mul_comm I.D I.dOff]
      have : iw * (2 * I.D) = 2 * (I.D * iw) := by rw [Nat.mul_comm iw (2 * I.D), Nat.mul_assoc]
      omega
    have hcast : ((2 * I.r * (I.D + iw) : Nat) : Rat) < (((I.dOff + iw) * (2 * I.D) : Nat) : Rat) := by
      exact_mod_cast hnat
    rwa [Rat.natCast_mul (2 * I.r), Rat.natCast_mul 2 I.r,
         Rat.natCast_mul (I.dOff + iw), Rat.natCast_mul 2 I.D] at hcast
  have h1 : finSum (fun k : Fin (I.dOff + iw) => (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by omega⟩ : Rat)) ≤
      2 * (I.r : Rat) := by
    have hadd := (Rat.add_le_add_left (c := finSum (fun k : Fin (I.dOff + iw) =>
      (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by omega⟩ : Rat)))).mpr htail_nn
    rw [Rat.add_zero] at hadd
    exact Rat.le_trans hadd hbudget
  exact (Rat.not_le.mpr (rat_lt_of_lt_of_le hgt hsum_ge)) h1

/-- `dOff < r` (so the number of active middle tasks `a = r - dOff` is strictly positive). -/
theorem dOff_lt_r (I : MixedInput) : I.dOff < I.r := by
  apply Classical.byContradiction
  intro hge
  have hr_le_d : I.r ≤ I.dOff := by omega
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have h2Dnn : (0 : Rat) ≤ 2 * (I.D : Rat) := Rat.mul_nonneg (by decide) (Rat.le_of_lt hDpos)
  have hd_pos : 0 < I.dOff := by have := I.hr; omega
  rcases I.dOff_witness hd_pos with ⟨iw, hiw_lt, hiw_s⟩
  by_cases hiw_q : iw < I.q
  · have hq_lt_D : I.q < I.D := by have := I.t_add_q_lt_two_r; have := I.hDr; omega
    have hmid : 2 * (I.r : Rat) - (2 * (I.r : Rat) * (I.q : Rat)) / (I.D : Rat) ≤
        finSum (fun k : Fin I.r => (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by omega⟩ : Rat)) := by
      have hconst : 2 * (I.r : Rat) - (2 * (I.r : Rat) * (I.q : Rat)) / (I.D : Rat) =
          finSum (fun _ : Fin I.r => (2 : Rat) - (2 * (I.q : Rat)) / (I.D : Rat)) := by
        rw [finSum_const, rat_mul_sub, Rat.mul_comm (I.r : Rat) 2, rat_mul_div_assoc,
            Rat.mul_comm (I.r : Rat), Rat.mul_assoc 2 (I.q : Rat), Rat.mul_comm (I.q : Rat),
            ← Rat.mul_assoc 2 (I.r : Rat)]
      rw [hconst]
      apply finSum_le
      intro k
      have hkd : I.dVal ⟨k.val, by omega⟩ ≤ I.D + I.q := by
        have h1 := I.hd_sorted ⟨k.val, by omega⟩ ⟨I.dOff - 1 + iw, by have := I.t_le_n; omega⟩ (by dsimp only; omega)
        unfold s at hiw_s; dsimp only at hiw_s; omega
      exact Rat.le_trans (two_sub_two_q_div_le I.D I.q I.hD_pos)
        (rat_div_le_div_of_le_right h2Dnn (rat_natCast_pos (I.hd_pos _)) (by exact_mod_cast hkd))
    have hbudget := I.hbudget
    rw [finSum_split (by omega : I.r ≤ I.r + I.n)] at hbudget
    have hout_eq : finSum (fun i : Fin (I.r + I.n - I.r) =>
        (2 * (I.D : Rat)) / (I.dVal ⟨I.r + i.val, by omega⟩ : Rat)) =
        finSum (fun j : Fin I.n => (2 * (I.D : Rat)) / (I.E j : Rat)) :=
      finSum_congr_len (by omega) (fun _ => rfl)
    rw [hout_eq] at hbudget
    have hcomb := Rat.le_trans (rat_add_le_add hmid I.eq2_empty) hbudget
    have h2rq_le : (2 * (I.r : Rat) * (I.q : Rat)) / (I.D : Rat) ≤ (I.q : Rat) / 2 := by
      rw [rat_div_le_iff hDpos]
      apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 2)
      rw [Rat.mul_assoc ((I.q : Rat) / 2), Rat.mul_comm (I.D : Rat) 2, ← Rat.mul_assoc,
          rat_div_mul_cancel (by decide)]
      have hnat : 4 * I.r * I.q ≤ I.q * I.D := by
        rw [Nat.mul_comm I.q I.D]; exact Nat.mul_le_mul_right I.q (by have := I.hDr; omega)
      have hcast : ((4 * I.r * I.q : Nat) : Rat) ≤ ((I.q * I.D : Nat) : Rat) := by exact_mod_cast hnat
      rw [Rat.natCast_mul (4 * I.r), Rat.natCast_mul 4 I.r, Rat.natCast_mul] at hcast
      have h4eq : 2 * (I.r : Rat) * (I.q : Rat) * 2 = ((4 : Nat) : Rat) * (I.r : Rat) * (I.q : Rat) := by
        rw [rat_mul_right_comm, Rat.mul_comm (2 * (I.r : Rat)) 2, ← Rat.mul_assoc]
        have h4 : (2 : Rat) * 2 = ((4 : Nat) : Rat) := by
          change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
        rw [h4]
      rwa [h4eq]
    have h2t_pos : (0 : Rat) < (2 * (I.t : Rat)) / 3 := by
      rw [Rat.div_def]
      exact Rat.mul_pos (Rat.mul_pos (by decide) (rat_natCast_pos I.t_pos)) (Rat.inv_pos.mpr (by decide))
    have hdiff_nn : (0 : Rat) ≤ (I.q : Rat) / 2 - (2 * (I.r : Rat) * (I.q : Rat)) / (I.D : Rat) := by
      have := rat_sub_le_sub_right h2rq_le ((2 * (I.r : Rat) * (I.q : Rat)) / (I.D : Rat))
      rwa [Rat.sub_self] at this
    have hlt := (Rat.add_lt_add_left (c := 2 * (I.r : Rat))).mpr (rat_add_pos_of_pos_of_nonneg h2t_pos hdiff_nn)
    rw [Rat.add_zero] at hlt
    have heq : 2 * (I.r : Rat) + ((2 * (I.t : Rat)) / 3 +
        ((I.q : Rat) / 2 - (2 * (I.r : Rat) * (I.q : Rat)) / (I.D : Rat))) =
        (2 * (I.r : Rat) - (2 * (I.r : Rat) * (I.q : Rat)) / (I.D : Rat)) +
        ((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
    rw [heq] at hlt
    exact (Rat.not_le.mpr hlt) hcomb
  · have hiw_pos : 0 < iw := by have := I.s_pos ⟨I.dOff - 1 + iw, hiw_lt⟩; omega
    have hiw_lt_D : iw < I.D := by have := I.two_t_lt_three_r; have := I.hDr; omega
    exact I.dOff_lt_r_of_ge_q hr_le_d hiw_pos (by have := I.t_le_n; omega) (fun k hk => by
      have h1 := I.hd_sorted k ⟨I.dOff - 1 + iw, by have := I.t_le_n; omega⟩ (by dsimp only; omega)
      unfold s at hiw_s; dsimp only at hiw_s; omega)

/-- Number of active middle tasks `a = r - dOff > 0`. -/
def a (I : MixedInput) : Nat := I.r - I.dOff

theorem a_pos (I : MixedInput) : 0 < I.a := by
  unfold a; have := I.dOff_lt_r; omega

theorem dOff_add_a (I : MixedInput) : I.dOff + I.a = I.r := by
  unfold a; have := I.dOff_lt_r; omega

/-- Eq. (3), part 2: `3/14 + 2a/(7r) ≤ β` and `a/(2r) ≤ β`. -/
theorem beta_bounds (I : MixedInput) :
    (3 : Rat) / 14 + (2 * (I.a : Rat)) / (7 * (I.r : Rat)) ≤ I.beta ∧
    (I.a : Rat) / (2 * (I.r : Rat)) ≤ I.beta := by
  have hrpos : (0 : Rat) < (I.r : Rat) := rat_natCast_pos I.hr
  have h7rpos : (0 : Rat) < 7 * (I.r : Rat) := Rat.mul_pos (by decide) hrpos
  have h14r_pos : (0 : Rat) < 14 * (I.r : Rat) := Rat.mul_pos (by decide) hrpos
  have h14r_ne : (14 : Rat) * (I.r : Rat) ≠ 0 := rat_ne_zero_of_pos h14r_pos
  have h7r_ne : 7 * (I.r : Rat) ≠ 0 := rat_ne_zero_of_pos h7rpos
  have h2r_ne : 2 * (I.r : Rat) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos (by decide) hrpos)
  have h7r_le_D : 7 * (I.r : Rat) ≤ (I.D : Rat) := by
    have hcast : ((7 * I.r : Nat) : Rat) ≤ (I.D : Rat) := by exact_mod_cast I.hDr
    rwa [Rat.natCast_mul] at hcast
  have hdiv_le : (2 * (I.dOff : Rat)) / (I.D : Rat) ≤ (2 * (I.dOff : Rat)) / (7 * (I.r : Rat)) :=
    rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) h7rpos h7r_le_D
  have h2x14 : ∀ x : Rat, (2 * x) / (7 * (I.r : Rat)) * (14 * (I.r : Rat)) = 4 * x := fun x =>
    rat_div_mul_eq h7r_ne (by
      rw [← Rat.mul_assoc (2 * x), ← Rat.mul_assoc (4 * x),
          rat_mul_right_comm 2 x 14, rat_mul_right_comm 4 x 7]
      congr 1; apply congrArg (· * x)
      change ((2 : Nat) : Rat) * ((14 : Nat) : Rat) = ((4 : Nat) : Rat) * ((7 : Nat) : Rat)
      rw [← Rat.natCast_mul, ← Rat.natCast_mul])
  have h1 : (3 : Rat) / 14 + (2 * (I.a : Rat)) / (7 * (I.r : Rat)) ≤ I.beta := by
    unfold beta
    have heq : (3 : Rat) / 14 + (2 * (I.a : Rat)) / (7 * (I.r : Rat)) =
        (1 : Rat) / 2 - (2 * (I.dOff : Rat)) / (7 * (I.r : Rat)) := by
      have hl : ((3 : Rat) / 14 + (2 * (I.a : Rat)) / (7 * (I.r : Rat))) * (14 * (I.r : Rat)) =
          3 * (I.r : Rat) + 4 * (I.a : Rat) := by
        rw [Rat.add_mul, ← Rat.mul_assoc, rat_div_mul_cancel (by decide), h2x14]
      have hr : ((1 : Rat) / 2 - (2 * (I.dOff : Rat)) / (7 * (I.r : Rat))) * (14 * (I.r : Rat)) =
          7 * (I.r : Rat) - 4 * (I.dOff : Rat) := by
        rw [rat_sub_mul, ← Rat.mul_assoc,
            rat_div_mul_eq (by decide) (by
              change ((1 : Nat) : Rat) * ((14 : Nat) : Rat) = ((7 : Nat) : Rat) * ((2 : Nat) : Rat)
              rw [← Rat.natCast_mul, ← Rat.natCast_mul]), h2x14]
        rfl
      have hda : (I.dOff : Rat) + (I.a : Rat) = (I.r : Rat) := by rw [← Rat.natCast_add, I.dOff_add_a]
      have hmul_eq : ((3 : Rat) / 14 + (2 * (I.a : Rat)) / (7 * (I.r : Rat))) * (14 * (I.r : Rat)) =
          ((1 : Rat) / 2 - (2 * (I.dOff : Rat)) / (7 * (I.r : Rat))) * (14 * (I.r : Rat)) := by
        rw [hl, hr]
        have h7 : (7 : Rat) * (I.r : Rat) = 3 * (I.r : Rat) + 4 * (I.r : Rat) := by
          rw [← Rat.add_mul]
          apply congrArg (· * (I.r : Rat))
          change ((7 : Nat) : Rat) = ((3 : Nat) : Rat) + ((4 : Nat) : Rat)
          rw [← Rat.natCast_add]
        rw [h7, Rat.sub_eq_add_neg, Rat.add_assoc (3 * (I.r : Rat))]
        congr 1
        rw [← hda, Rat.mul_add 4, Rat.add_comm (4 * (I.dOff : Rat)), Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero]
      have hinv := congrArg (fun x => x * (14 * (I.r : Rat))⁻¹) hmul_eq
      rw [Rat.mul_assoc ((3 : Rat) / 14 + _), Rat.mul_inv_cancel _ h14r_ne, Rat.mul_one,
          Rat.mul_assoc ((1 : Rat) / 2 - _), Rat.mul_inv_cancel _ h14r_ne, Rat.mul_one] at hinv
      exact hinv
    rw [heq]
    exact rat_sub_le_sub_left hdiv_le ((1 : Rat) / 2)
  have h2 : (I.a : Rat) / (2 * (I.r : Rat)) ≤ (3 : Rat) / 14 + (2 * (I.a : Rat)) / (7 * (I.r : Rat)) := by
    apply rat_le_of_mul_le_mul_right h14r_pos
    rw [rat_div_mul_eq h2r_ne (by
          rw [Rat.mul_comm (I.a : Rat), Rat.mul_assoc 7 (I.a : Rat), Rat.mul_comm (I.a : Rat) (2 * (I.r : Rat)),
              ← Rat.mul_assoc, ← Rat.mul_assoc]
          congr 1; apply congrArg (· * (I.r : Rat))
          change ((14 : Nat) : Rat) = ((7 : Nat) : Rat) * ((2 : Nat) : Rat)
          rw [← Rat.natCast_mul]),
        Rat.add_mul, ← Rat.mul_assoc, rat_div_mul_cancel (by decide), h2x14]
    have ha_le_r : I.a ≤ I.r := by unfold a; omega
    have hnat : 7 * I.a ≤ 3 * I.r + 4 * I.a := by omega
    have hcast : ((7 * I.a : Nat) : Rat) ≤ ((3 * I.r + 4 * I.a : Nat) : Rat) := by exact_mod_cast hnat
    rwa [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul] at hcast
  exact ⟨h1, Rat.le_trans h2 h1⟩

/-- Helper for `two_t_le_three_a`: deduction branch `I_ded > 0`. -/
private theorem two_t_le_three_a_ded (I : MixedInput) {I_ded : Nat}
    (hIded_le : I_ded ≤ I.r + I.t - I.dOff)
    (hle_Di : ∀ k : Fin (I.r + I.n), k.val < I.dOff + I_ded → I.dVal k ≤ I.D + I_ded)
    (hIded_bound : 2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat) ≤
      finSum (fun k : Fin I.dOff => (2 * (I.D : Rat)) / (I.dVal ⟨k.val, by have := I.dOff_le; have := I.t_le_n; omega⟩ : Rat))) :
    2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 ≤ 2 * (I.r : Rat) := by
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have h2Dnn : (0 : Rat) ≤ 2 * (I.D : Rat) := Rat.mul_nonneg (by decide) (Rat.le_of_lt hDpos)
  have hDi_pos : (0 : Rat) < ((I.D + I_ded : Nat) : Rat) := rat_natCast_pos (by have := I.hD_pos; omega)
  let ded : Rat := (2 * (I.dOff : Rat)) / ((I.D + I_ded : Nat) : Rat)
  let J : Fin I.t → Bool := fun j => decide (j.val < I_ded - I.a)
  have hded_step : ∀ k : Fin (I.r + I.n), k.val < I.dOff + I_ded →
      (1 : Rat) + ded ≤ (2 * (I.D : Rat)) / (I.dVal k : Rat) := by
    intro k hk
    have h1 : (2 * (I.D : Rat)) / ((I.D + I_ded : Nat) : Rat) ≤ (2 * (I.D : Rat)) / (I.dVal k : Rat) :=
      rat_div_le_div_of_le_right h2Dnn (rat_natCast_pos (I.hd_pos k)) (by exact_mod_cast hle_Di k hk)
    have h2 : (1 : Rat) + ded ≤ (2 * (I.D : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
      apply rat_le_of_mul_le_mul_right hDi_pos
      dsimp only [ded]
      rw [Rat.add_mul, Rat.one_mul, rat_div_mul_cancel (rat_ne_zero_of_pos hDi_pos),
          rat_div_mul_cancel (rat_ne_zero_of_pos hDi_pos)]
      have hnat : I.D + I_ded + 2 * I.dOff ≤ 2 * I.D := by
        have := I.two_t_lt_three_r; have := I.hDr; have := I.dOff_lt_r; omega
      have hcast : ((I.D + I_ded + 2 * I.dOff : Nat) : Rat) ≤ ((2 * I.D : Nat) : Rat) := by exact_mod_cast hnat
      rwa [Rat.natCast_add (I.D + I_ded), Rat.natCast_mul 2 I.dOff, Rat.natCast_mul 2 I.D] at hcast
    exact Rat.le_trans h2 h1
  -- Active middle sum ≥ `a + min(a, I_ded) * ded`
  have hmid_bound : (I.a : Rat) + ((min I.a I_ded : Nat) : Rat) * ded ≤
      finSum (fun k : Fin (I.r - I.dOff) => (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat)) := by
    rw [finSum_split (by unfold a; omega : min I.a I_ded ≤ I.r - I.dOff)]
    have hpart1 : ((min I.a I_ded : Nat) : Rat) * ((1 : Rat) + ded) ≤
        finSum (fun k : Fin (min I.a I_ded) => (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by have := I.dOff_add_a; omega⟩ : Rat)) := by
      rw [← finSum_const]; apply finSum_le
      intro k; exact hded_step ⟨I.dOff + k.val, by have := I.dOff_add_a; omega⟩ (by dsimp only; omega)
    have hpart2 : (((I.r - I.dOff) - min I.a I_ded : Nat) : Rat) ≤
        finSum (fun k : Fin ((I.r - I.dOff) - min I.a I_ded) =>
          (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + (min I.a I_ded + k.val), by omega⟩ : Rat)) := by
      rw [show (((I.r - I.dOff) - min I.a I_ded : Nat) : Rat) = finSum (fun _ : Fin ((I.r - I.dOff) - min I.a I_ded) => (1 : Rat)) by
        rw [finSum_const, Rat.mul_one]]
      apply finSum_le; intro k; exact Rat.le_of_lt (I.mid_cost_gt_one ⟨I.dOff + (min I.a I_ded + k.val), by omega⟩)
    have hadd := rat_add_le_add hpart1 hpart2
    have hsum_eq : ((min I.a I_ded : Nat) : Rat) * ((1 : Rat) + ded) + (((I.r - I.dOff) - min I.a I_ded : Nat) : Rat) =
        (I.a : Rat) + ((min I.a I_ded : Nat) : Rat) * ded := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_assoc, Rat.add_comm (((min I.a I_ded : Nat) : Rat) * ded),
          ← Rat.add_assoc, ← Rat.natCast_add]
      congr 1; exact congrArg Nat.cast (by unfold a; omega)
    rwa [hsum_eq] at hadd
  -- Outer `J`-sum ≥ `(I_ded - a) * ded`
  have hle_t : I_ded - I.a ≤ I.t := by have := I.dOff_add_a; omega
  have hJ_bound : ((I_ded - I.a : Nat) : Rat) * ded ≤
      finSum (fun j : Fin I.t =>
        if J j then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
        else 0) := by
    rw [finSum_split hle_t]
    have hJ1 : ((I_ded - I.a : Nat) : Rat) * ded ≤
        finSum (fun j : Fin (I_ded - I.a) =>
          if J ⟨j.val, by omega⟩ then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
          else 0) := by
      rw [← finSum_const]; apply finSum_le
      intro j
      have hJt : J ⟨j.val, by omega⟩ = true := decide_eq_true j.isLt
      simp only [hJt, ↓reduceIte]
      have hstep := hded_step ⟨I.r + j.val, by have := I.t_le_n; omega⟩ (by have := I.dOff_add_a; dsimp only; omega)
      change (1 : Rat) + ded ≤ (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) at hstep
      have hsub := rat_sub_le_sub_right hstep ((2 : Rat) / 3)
      have h13 : ded ≤ (1 : Rat) + ded - (2 : Rat) / 3 := by
        have h23_le_1 : (2 : Rat) / 3 ≤ 1 := by
          rw [rat_div_le_iff (by decide : (0 : Rat) < 3), Rat.one_mul]; decide
        have hthird : (0 : Rat) ≤ (1 : Rat) - (2 : Rat) / 3 := by
          have := rat_sub_le_sub_right h23_le_1 ((2 : Rat) / 3)
          rwa [Rat.sub_self] at this
        have h := (Rat.add_le_add_right (c := ded)).mpr hthird
        rw [Rat.zero_add] at h
        have heq : (1 : Rat) - (2 : Rat) / 3 + ded = (1 : Rat) + ded - (2 : Rat) / 3 := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
        rwa [heq] at h
      exact Rat.le_trans h13 hsub
    have hJ2 : (0 : Rat) ≤ finSum (fun j : Fin (I.t - (I_ded - I.a)) =>
        if J ⟨I_ded - I.a + j.val, by omega⟩ then
          (2 * (I.D : Rat)) / (I.E ⟨I_ded - I.a + j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
        else 0) := by
      apply finSum_nonneg; intro j
      have hJf : J ⟨I_ded - I.a + j.val, by omega⟩ = false := decide_eq_false (by dsimp only; omega)
      simp only [hJf, Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
    have hadd := rat_add_le_add hJ1 hJ2
    rwa [Rat.add_zero] at hadd
  -- Combine with budget!
  have hbudget := I.hbudget
  rw [finSum_split (by omega : I.r ≤ I.r + I.n),
      finSum_split (by have := I.dOff_lt_r; omega : I.dOff ≤ I.r)] at hbudget
  have hout_eq : finSum (fun i : Fin (I.r + I.n - I.r) =>
      (2 * (I.D : Rat)) / (I.dVal ⟨I.r + i.val, by omega⟩ : Rat)) =
      finSum (fun j : Fin I.n => (2 * (I.D : Rat)) / (I.E j : Rat)) :=
    finSum_congr_len (by omega) (fun _ => rfl)
  rw [hout_eq] at hbudget
  have hcomb := Rat.le_trans (rat_add_le_add (rat_add_le_add hIded_bound hmid_bound) (I.eq2 J)) hbudget
  have htot_ded : ((min I.a I_ded : Nat) : Rat) * ded + ((I_ded - I.a : Nat) : Rat) * ded =
      (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat) := by
    rw [← Rat.add_mul, ← Rat.natCast_add, show min I.a I_ded + (I_ded - I.a) = I_ded by omega]
    dsimp only [ded]; rw [rat_mul_div_assoc, Rat.mul_comm (I_ded : Rat)]
  have hq2_nn : (0 : Rat) ≤ (I.q : Rat) / 2 := rat_div_nonneg Rat.natCast_nonneg (by decide)
  have hstep1 := (Rat.add_le_add_left (c := (2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat)) +
    ((I.a : Rat) + ((min I.a I_ded : Nat) : Rat) * ded) + ((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2))).mpr hJ_bound
  have hstep1' : (2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat)) +
      ((I.a : Rat) + ((min I.a I_ded : Nat) : Rat) * ded) + ((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2) +
      ((I_ded - I.a : Nat) : Rat) * ded ≤
      (2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat)) +
      ((I.a : Rat) + ((min I.a I_ded : Nat) : Rat) * ded) +
      ((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2 +
        finSum (fun j : Fin I.t =>
          if J j then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
          else 0)) :=
    Rat.le_trans hstep1 (by rw [Rat.add_assoc]; exact Rat.le_refl)
  have hrearr : (2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat)) +
      ((I.a : Rat) + ((min I.a I_ded : Nat) : Rat) * ded) + ((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2) +
      ((I_ded - I.a : Nat) : Rat) * ded =
      (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3) + (I.q : Rat) / 2 := by
    rw [Rat.sub_eq_add_neg]
    have hcan : -((2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat)) +
        (((min I.a I_ded : Nat) : Rat) * ded + ((I_ded - I.a : Nat) : Rat) * ded) = 0 := by
      rw [htot_ded, Rat.neg_add_cancel]
    calc (2 * (I.dOff : Rat) + -((2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat))) +
          ((I.a : Rat) + ((min I.a I_ded : Nat) : Rat) * ded) + ((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2) +
          ((I_ded - I.a : Nat) : Rat) * ded
        = (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3) + (I.q : Rat) / 2 +
          (-((2 * (I.dOff : Rat) * (I_ded : Rat)) / ((I.D + I_ded : Nat) : Rat)) +
            (((min I.a I_ded : Nat) : Rat) * ded + ((I_ded - I.a : Nat) : Rat) * ded)) := by ac_rfl
      _ = (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3) + (I.q : Rat) / 2 := by rw [hcan, Rat.add_zero]
  have hstep0 := (Rat.add_le_add_left (c := 2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3)).mpr hq2_nn
  rw [Rat.add_zero, ← hrearr] at hstep0
  exact Rat.le_trans hstep0 (Rat.le_trans hstep1' hcomb)

/-- Eq. (3), part 1: `2 * t ≤ 3 * a`. -/
theorem two_t_le_three_a (I : MixedInput) : 2 * I.t ≤ 3 * I.a := by
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  rcases I.prefix_adjustment with ⟨I_ded, hIded_le, hIded_cases, hIded_bound⟩
  have hmain : 2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3 ≤ 2 * (I.r : Rat) := by
    rcases hIded_cases with rfl | ⟨_, hIded_pos, hle_Di⟩
    · simp only [↓reduceIte] at hIded_bound
      have hbudget := I.hbudget
      rw [finSum_split (by omega : I.r ≤ I.r + I.n),
          finSum_split (by have := I.dOff_lt_r; omega : I.dOff ≤ I.r)] at hbudget
      have hout_eq : finSum (fun i : Fin (I.r + I.n - I.r) =>
          (2 * (I.D : Rat)) / (I.dVal ⟨I.r + i.val, by omega⟩ : Rat)) =
          finSum (fun j : Fin I.n => (2 * (I.D : Rat)) / (I.E j : Rat)) :=
        finSum_congr_len (by omega) (fun _ => rfl)
      rw [hout_eq] at hbudget
      have hmid_a : (I.a : Rat) ≤
          finSum (fun k : Fin (I.r - I.dOff) => (2 * (I.D : Rat)) / (I.dVal ⟨I.dOff + k.val, by omega⟩ : Rat)) := by
        rw [show (I.a : Rat) = finSum (fun _ : Fin (I.r - I.dOff) => (1 : Rat)) by rw [finSum_const, Rat.mul_one]; rfl]
        apply finSum_le; intro k; exact Rat.le_of_lt (I.mid_cost_gt_one ⟨I.dOff + k.val, by omega⟩)
      have hcomb := Rat.le_trans (rat_add_le_add (rat_add_le_add hIded_bound hmid_a) I.eq2_empty) hbudget
      have hbeta_nn : (0 : Rat) ≤ I.beta :=
        Rat.le_trans (rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) (rat_natCast_pos I.hr)))
          I.beta_bounds.2
      have hbq_nn : (0 : Rat) ≤ I.beta * (I.q : Rat) := Rat.mul_nonneg hbeta_nn Rat.natCast_nonneg
      have hbq_eq : (I.q : Rat) / 2 - (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat) = I.beta * (I.q : Rat) := by
        unfold beta
        rw [rat_sub_mul]
        congr 1
        · rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        · rw [Rat.div_def, Rat.div_def, rat_mul_right_comm]
      have hrearr : (2 * (I.dOff : Rat) - (2 * (I.dOff : Rat) * (I.q : Rat)) / (I.D : Rat)) + (I.a : Rat) +
          ((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2) =
          (2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3) + I.beta * (I.q : Rat) := by
        rw [← hbq_eq, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
      rw [hrearr] at hcomb
      have hle0 := (Rat.add_le_add_left (c := 2 * (I.dOff : Rat) + (I.a : Rat) + (2 * (I.t : Rat)) / 3)).mpr hbq_nn
      rw [Rat.add_zero] at hle0
      exact Rat.le_trans hle0 hcomb
    · have hne0 : I_ded ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hIded_bound
      exact I.two_t_le_three_a_ded hIded_le hle_Di hIded_bound
  have h2r : 2 * (I.r : Rat) = 2 * (I.dOff : Rat) + (I.a : Rat) + (I.a : Rat) := by
    have hda : (I.r : Rat) = (I.dOff : Rat) + (I.a : Rat) := by rw [← Rat.natCast_add, I.dOff_add_a]
    rw [hda, Rat.mul_add, rat_two_mul (I.a : Rat), Rat.add_assoc]
  rw [h2r] at hmain
  have h2t3 : (2 * (I.t : Rat)) / 3 ≤ (I.a : Rat) :=
    (Rat.add_le_add_left (c := 2 * (I.dOff : Rat) + (I.a : Rat))).mp hmain
  rw [rat_div_le_iff (by decide : (0 : Rat) < 3)] at h2t3
  have hcast : ((2 * I.t : Nat) : Rat) ≤ ((3 * I.a : Nat) : Rat) := by
    rw [Rat.natCast_mul 2 I.t, Rat.natCast_mul 3 I.a, Rat.mul_comm ((3 : Nat) : Rat)]
    exact h2t3
  exact_mod_cast hcast

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
