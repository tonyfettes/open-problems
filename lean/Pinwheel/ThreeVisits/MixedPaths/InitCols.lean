import Pinwheel.ThreeVisits.MixedPaths.CrossDeadline

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Initial columns, positive pairs, and Eq. (9) (`mixed_paths.md`, Section 5, Part 1)

Defines `skipCross`, initial column assignments `outerInitOff` and `guardInitOff`,
positive pair count `Ppos`, and proves Eq. (9) (`8 * (R + q + H) ≤ 3 * D` when `M < P`).
-/

namespace MixedInput

/-- Helper for `skipCross`: shifts `x` past `crossX 0, ..., crossX (j - 1)`. -/
def skipCrossAux (I : MixedInput) (ha : I.a < 2 * I.t) : Nat → Nat → Nat
  | 0, x => x
  | j + 1, x =>
      if hj : j < I.H then
        if I.crossX ha ⟨j, hj⟩ ≤ I.skipCrossAux ha j x then
          I.skipCrossAux ha j x + 1
        else
          I.skipCrossAux ha j x
      else
        I.skipCrossAux ha j x

/-- The `k`-th (0-indexed) 1-indexed offset not in `{crossX j | j : Fin H}`. -/
def skipCross (I : MixedInput) (ha : I.a < 2 * I.t) (k : Nat) : Nat :=
  I.skipCrossAux ha I.H (k + 1)

theorem skipCrossAux_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (j x : Nat) :
    x ≤ I.skipCrossAux ha j x ∧ I.skipCrossAux ha j x ≤ x + j := by
  induction j with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ j ih =>
    unfold skipCrossAux
    split
    · split <;> omega
    · omega

theorem skipCross_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (k : Nat) :
    k + 1 ≤ I.skipCross ha k ∧ I.skipCross ha k ≤ k + 1 + I.H :=
  I.skipCrossAux_bounds ha I.H (k + 1)

theorem skipCrossAux_strict (I : MixedInput) (ha : I.a < 2 * I.t) (j : Nat) :
    ∀ x y : Nat, x < y → I.skipCrossAux ha j x < I.skipCrossAux ha j y := by
  induction j with
  | zero => intro x y h; exact h
  | succ j ih =>
    intro x y hxy
    have hlt := ih x y hxy
    unfold skipCrossAux
    split
    · split <;> split <;> omega
    · exact hlt

theorem skipCross_strict (I : MixedInput) (ha : I.a < 2 * I.t) {k1 k2 : Nat} (h : k1 < k2) :
    I.skipCross ha k1 < I.skipCross ha k2 :=
  I.skipCrossAux_strict ha I.H (k1 + 1) (k2 + 1) (by omega)

theorem skipCross_injective (I : MixedInput) (ha : I.a < 2 * I.t) {k1 k2 : Nat}
    (h : I.skipCross ha k1 = I.skipCross ha k2) : k1 = k2 := by
  by_cases hlt : k1 < k2
  · have := I.skipCross_strict ha hlt; omega
  · by_cases hgt : k2 < k1
    · have := I.skipCross_strict ha hgt; omega
    · omega

theorem skipCrossAux_ne_crossX (I : MixedInput) (ha : I.a < 2 * I.t) (j x : Nat) :
    ∀ (i : Fin I.H), i.val < j → I.skipCrossAux ha j x ≠ I.crossX ha i := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi
    unfold skipCrossAux
    by_cases hj : j < I.H
    · simp only [hj, ↓reduceDIte]
      by_cases hle : I.crossX ha ⟨j, hj⟩ ≤ I.skipCrossAux ha j x
      · simp only [hle, ↓reduceIte]
        by_cases hij : i.val = j
        · have : i = ⟨j, hj⟩ := Fin.ext hij
          rw [this]; omega
        · have hcr := I.crossX_strict ha i ⟨j, hj⟩ (by dsimp only; omega)
          omega
      · simp only [hle, ↓reduceIte]
        by_cases hij : i.val = j
        · have : i = ⟨j, hj⟩ := Fin.ext hij
          rw [this]; omega
        · exact ih i (by omega)
    · simp only [hj, ↓reduceDIte]
      exact ih i (by omega)

theorem skipCross_ne_crossX (I : MixedInput) (ha : I.a < 2 * I.t) (k : Nat) (i : Fin I.H) :
    I.skipCross ha k ≠ I.crossX ha i :=
  I.skipCrossAux_ne_crossX ha I.H (k + 1) i i.isLt

theorem U_lt_crossX (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.H) :
    I.U < I.crossX ha i := by
  have hz := I.z_le_g
  unfold U crossX; omega

theorem skipCrossAux_eq_of_lt (I : MixedInput) (ha : I.a < 2 * I.t) (j x : Nat)
    (hlt : ∀ i : Fin I.H, i.val < j → x < I.crossX ha i) :
    I.skipCrossAux ha j x = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev : I.skipCrossAux ha j x = x := ih (fun i hi => hlt i (by omega))
    unfold skipCrossAux
    rw [hprev]
    split
    · rename_i hj
      have hx : x < I.crossX ha ⟨j, hj⟩ := hlt ⟨j, hj⟩ (by dsimp only; omega)
      simp only [Nat.not_le.mpr hx, ↓reduceIte]
    · rfl

theorem skipCross_eq_succ_of_lt_U (I : MixedInput) (ha : I.a < 2 * I.t) {k : Nat} (hk : k < I.U) :
    I.skipCross ha k = k + 1 :=
  I.skipCrossAux_eq_of_lt ha I.H (k + 1) (fun i _ => Nat.lt_of_le_of_lt (by omega) (I.U_lt_crossX ha i))

/-- Initial `skipCross` rank (`0 .. G + g - 1`) of outer task `i : Fin g` (ranks `C + 1 .. C + g`). -/
def outerInitRank (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.g) : Nat :=
  if i.val < I.z then I.u + i.val
  else I.u + min I.P (I.M ha) + i.val

/-- Initial `skipCross` rank (`0 .. G + g - 1`) of guard `k : Fin G`. -/
def guardInitRank (I : MixedInput) (ha : I.a < 2 * I.t) (k : Fin I.G) : Nat :=
  if k.val < I.u then k.val
  else if I.G - I.M ha ≤ k.val ∧ k.val < I.G - I.M ha + min I.P (I.M ha) then
    I.U + (k.val - (I.G - I.M ha))
  else if k.val < I.G - I.M ha then
    I.u + min I.P (I.M ha) + I.g + (k.val - I.u)
  else
    I.u + min I.P (I.M ha) + I.g + (I.G - I.M ha - I.u) + (k.val - (I.G - I.M ha + min I.P (I.M ha)))

def outerInitOff (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.g) : Nat :=
  I.skipCross ha (I.outerInitRank ha i)

def guardInitOff (I : MixedInput) (ha : I.a < 2 * I.t) (k : Fin I.G) : Nat :=
  I.skipCross ha (I.guardInitRank ha k)

theorem outerInitRank_lt (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.g) :
    I.outerInitRank ha i < I.G + I.g := by
  have huM := I.u_le_G_sub_M ha
  have hM := I.M_le_G ha
  have hi := i.isLt
  unfold outerInitRank; split <;> omega

theorem guardInitRank_lt (I : MixedInput) (ha : I.a < 2 * I.t) (k : Fin I.G) :
    I.guardInitRank ha k < I.G + I.g := by
  have huM := I.u_le_G_sub_M ha
  have hM := I.M_le_G ha
  have hz := I.z_le_g
  have hk := k.isLt
  unfold guardInitRank U
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem outerInitOff_eq_of_lt_z (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.g) (hi : i.val < I.z) :
    I.outerInitOff ha i = I.u + i.val + 1 := by
  unfold outerInitOff outerInitRank
  simp only [hi, ↓reduceIte]
  exact I.skipCross_eq_succ_of_lt_U ha (by unfold U; omega)

theorem outerInitOff_le (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.g) :
    I.outerInitOff ha i ≤ I.G + I.H + (i.val + 1) := by
  have huM := I.u_le_G_sub_M ha
  have hM := I.M_le_G ha
  have hbd := (I.skipCross_bounds ha (I.outerInitRank ha i)).2
  have hr : I.outerInitRank ha i ≤ I.G + i.val := by
    unfold outerInitRank; split <;> omega
  unfold outerInitOff; omega

theorem guardInitOff_eq_of_lt_u (I : MixedInput) (ha : I.a < 2 * I.t) (k : Fin I.G) (hk : k.val < I.u) :
    I.guardInitOff ha k = k.val + 1 := by
  unfold guardInitOff guardInitRank
  simp only [hk, ↓reduceIte]
  exact I.skipCross_eq_succ_of_lt_U ha (by unfold U; omega)

theorem G_add_g_add_H_le_two_a (I : MixedInput) (ha : I.a < 2 * I.t) :
    I.G + I.g + I.H ≤ 2 * I.a := by
  have hcnt := I.count_identities ha
  have h1 := hcnt.2.2.2.2.1
  have h2 := hcnt.2.2.2.1
  omega

theorem guardInitOff_le_two_a (I : MixedInput) (ha : I.a < 2 * I.t) (k : Fin I.G) :
    I.guardInitOff ha k ≤ I.G + I.g + I.H ∧ I.guardInitOff ha k ≤ 2 * I.a := by
  have hlt := I.guardInitRank_lt ha k
  have hbd := (I.skipCross_bounds ha (I.guardInitRank ha k)).2
  have h2a := I.G_add_g_add_H_le_two_a ha
  unfold guardInitOff; omega

theorem promotedGuard_initOff_bounds (I : MixedInput) (ha : I.a < 2 * I.t)
    (j : Fin (min I.P (I.M ha))) :
    let k : Fin I.G := ⟨I.G - I.M ha + j.val, by have := I.M_le_G ha; have := j.isLt; omega⟩
    I.U + (j.val + 1) ≤ I.guardInitOff ha k ∧ I.guardInitOff ha k ≤ I.U + I.H + (j.val + 1) := by
  intro k
  have huM := I.u_le_G_sub_M ha
  have hj := j.isLt
  have hrank : I.guardInitRank ha k = I.U + j.val := by
    unfold guardInitRank
    have h1 : ¬ k.val < I.u := by dsimp only [k]; omega
    have h2 : I.G - I.M ha ≤ k.val ∧ k.val < I.G - I.M ha + min I.P (I.M ha) := by
      dsimp only [k]; omega
    simp only [h1, h2, and_self, ↓reduceIte]
    dsimp only [k]; omega
  unfold guardInitOff
  rw [hrank]
  have hbd := I.skipCross_bounds ha (I.U + j.val)
  omega

theorem initRanks_disjoint (I : MixedInput) (ha : I.a < 2 * I.t) :
    (∀ i1 i2 : Fin I.g, I.outerInitRank ha i1 = I.outerInitRank ha i2 → i1 = i2) ∧
    (∀ k1 k2 : Fin I.G, I.guardInitRank ha k1 = I.guardInitRank ha k2 → k1 = k2) ∧
    (∀ (i : Fin I.g) (k : Fin I.G), I.outerInitRank ha i ≠ I.guardInitRank ha k) := by
  have huM := I.u_le_G_sub_M ha
  have hM := I.M_le_G ha
  have hz := I.z_le_g
  refine ⟨?_, ?_, ?_⟩
  · intro i1 i2 heq
    unfold outerInitRank at heq
    split at heq <;> split at heq <;> exact Fin.ext (by omega)
  · intro k1 k2 heq
    unfold guardInitRank U at heq
    split at heq
    · split at heq
      · exact Fin.ext (by omega)
      · split at heq
        · omega
        · split at heq <;> omega
    · split at heq
      · split at heq
        · omega
        · split at heq
          · exact Fin.ext (by omega)
          · split at heq <;> omega
      · split at heq
        · split at heq
          · omega
          · split at heq
            · omega
            · split at heq
              · exact Fin.ext (by omega)
              · omega
        · split at heq
          · omega
          · split at heq
            · omega
            · split at heq
              · omega
              · exact Fin.ext (by omega)
  · intro i k heq
    unfold outerInitRank guardInitRank U at heq
    have hi := i.isLt
    split at heq
    · split at heq
      · omega
      · split at heq
        · omega
        · split at heq <;> omega
    · split at heq
      · omega
      · split at heq
        · omega
        · split at heq <;> omega

/-! ### Positive pairs (`Ppos`) and Eq. (9) -/

/-- Number of pairs `i : Fin P` with `0 < A_i`. -/
def Ppos (I : MixedInput) (ha : I.a < 2 * I.t) : Nat :=
  ((List.finRange I.P).filter (fun i => decide (0 < I.A ha i))).length

theorem Ppos_le_P (I : MixedInput) (ha : I.a < 2 * I.t) : I.Ppos ha ≤ I.P := by
  unfold Ppos
  have h := List.length_filter_le (p := fun i => decide (0 < I.A ha i)) (List.finRange I.P)
  simp only [List.length_finRange] at h; exact h

theorem A_nonincreasing (I : MixedInput) (ha : I.a < 2 * I.t) (i j : Fin I.P) (hij : i.val ≤ j.val) :
    I.A ha j ≤ I.A ha i := by
  unfold A
  have hs := I.s_sorted
    ⟨I.dOff + (I.G + 2 * i.val), by have := (I.count_identities ha).2.2.2.2.1; have := I.dOff_add_a; have := I.C_le_t ha; omega⟩
    ⟨I.dOff + (I.G + 2 * j.val), by have := (I.count_identities ha).2.2.2.2.1; have := I.dOff_add_a; have := I.C_le_t ha; omega⟩
    (by dsimp only; omega)
  unfold S; dsimp only; omega

theorem A_pos_iff (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.P) :
    0 < I.A ha i ↔ i.val < I.Ppos ha := by
  let p : Fin I.P → Bool := fun k => decide (0 < I.A ha k)
  have hmono : ∀ j k : Fin I.P, j.val ≤ k.val → p k = true → p j = true := by
    intro j k hjk hpk
    dsimp only [p] at hpk ⊢
    rw [decide_eq_true_iff] at hpk ⊢
    have := I.A_nonincreasing ha j k hjk; omega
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
          have hy := ih (q ∘ Fin.succ)
            (fun j k hjk hk => hq j.succ k.succ (by simp [Fin.val_succ]; omega) hk) y
          simp only [Function.comp_apply, Fin.val_succ] at hy ⊢
          rw [hy]; omega
      | false =>
        have hall : ∀ y : Fin m, q y.succ = false := by
          intro y
          cases hy : q y.succ with
          | false => rfl
          | true => have := hq 0 y.succ (Nat.zero_le _) hy; rw [hq0] at this; cases this
        have hnil : ((List.finRange m).map Fin.succ).filter q = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz; rcases List.mem_map.mp hz with ⟨y, _, rfl⟩; rw [hall y]; decide
        simp only [Bool.false_eq_true, ↓reduceIte, hnil, List.length_nil]
        cases x using Fin.cases with
        | zero => simp [hq0]
        | succ y => simp [hall y]
  have h := hlen I.P p hmono i
  dsimp only [p] at h
  rw [decide_eq_true_iff] at h
  exact h

theorem A_B_zero_of_ge_Ppos (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.P)
    (hi : I.Ppos ha ≤ i.val) : I.A ha i = 0 ∧ I.B ha i = 0 := by
  have hA0 : I.A ha i = 0 := by
    by_cases hpos : 0 < I.A ha i
    · have := (I.A_pos_iff ha i).mp hpos; omega
    · omega
  have hB := I.B_le_A ha i
  omega

/-- Eq. (9): whenever `M < P`, `8 * (R + q + H) ≤ 3 * D`. -/
theorem eq9 (I : MixedInput) (ha : I.a < 2 * I.t) (hMP : I.M ha < I.P) :
    8 * (I.R + I.q + I.H) ≤ 3 * I.D := by
  have hcnt := I.count_identities ha
  have hPH : 0 < I.P + I.H := by omega
  have hMge := I.M_ge_bound ha hPH
  have hMltP : (I.M ha : Rat) ≤ (I.P : Rat) := by exact_mod_cast (by omega : I.M ha ≤ I.P)
  have h3bqH : 3 * I.beta * (I.q : Rat) + (I.H : Rat) ≤ (I.P : Rat) := Rat.le_trans hMge hMltP
  have hR_le : I.R + I.P ≤ 2 * I.a := by
    have h1 := hcnt.2.2.2.2.1
    have h2 := hcnt.2.2.2.1
    unfold R; omega
  have hP_le_a : I.P ≤ I.a := by
    have h1 := hcnt.2.2.2.2.1
    have h2 := hcnt.2.2.2.1
    omega
  have hrpos : (0 : Rat) < (I.r : Rat) := rat_natCast_pos I.hr
  have ha_le_r : I.a ≤ I.r := by have := I.dOff_add_a; omega
  have hDr := I.hDr
  by_cases hbeta : (1 : Rat) / 3 ≤ I.beta
  · have h1 : (I.q : Rat) + (I.H : Rat) ≤ 3 * I.beta * (I.q : Rat) + (I.H : Rat) := by
      apply (Rat.add_le_add_right (c := (I.H : Rat))).mpr
      have h3b : (1 : Rat) ≤ 3 * I.beta := by
        have := Rat.mul_le_mul_of_nonneg_left hbeta (by decide : (0 : Rat) ≤ 3)
        rwa [rat_mul_div_cancel (by decide)] at this
      have := Rat.mul_le_mul_of_nonneg_right h3b (Rat.natCast_nonneg (a := I.q))
      rwa [Rat.one_mul] at this
    have hqH_le_P : I.q + I.H ≤ I.P := by
      have hcast : ((I.q + I.H : Nat) : Rat) ≤ (I.P : Rat) := by
        rw [Rat.natCast_add]; exact Rat.le_trans h1 h3bqH
      exact_mod_cast hcast
    omega
  · have hbeta_lt : I.beta ≤ (1 : Rat) / 3 := Rat.le_of_lt (Rat.not_le.mp hbeta)
    have hb := I.beta_bounds
    have h12a : 12 * I.a ≤ 5 * I.r := by
      have hle : (3 : Rat) / 14 + 2 * (I.a : Rat) / (7 * (I.r : Rat)) ≤ (1 : Rat) / 3 :=
        Rat.le_trans hb.1 hbeta_lt
      have hmul := Rat.mul_le_mul_of_nonneg_right hle (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 42) (Rat.natCast_nonneg (a := I.r)))
      rw [Rat.add_mul] at hmul
      have ht1 : (3 : Rat) / 14 * (42 * (I.r : Rat)) = ((9 * I.r : Nat) : Rat) := by
        rw [← Rat.mul_assoc, rat_div_mul_eq (by decide) (by
          change ((3 : Nat) : Rat) * ((42 : Nat) : Rat) = ((9 : Nat) : Rat) * ((14 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]), Rat.natCast_mul 9 I.r]
      have ht2 : 2 * (I.a : Rat) / (7 * (I.r : Rat)) * (42 * (I.r : Rat)) = ((12 * I.a : Nat) : Rat) := by
        have h7r : (7 * (I.r : Rat)) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos (by decide) hrpos)
        have h42 : (42 : Rat) * (I.r : Rat) = (7 * (I.r : Rat)) * 6 := by
          rw [Rat.mul_comm (7 * (I.r : Rat)) 6, ← Rat.mul_assoc]
          apply congrArg (· * (I.r : Rat))
          change ((42 : Nat) : Rat) = ((6 : Nat) : Rat) * ((7 : Nat) : Rat); rw [← Rat.natCast_mul]
        rw [h42, ← Rat.mul_assoc, rat_div_mul_cancel h7r, Rat.mul_comm (2 * (I.a : Rat)) 6,
            ← Rat.mul_assoc, Rat.natCast_mul 12 I.a]
        apply congrArg (· * (I.a : Rat))
        change ((6 : Nat) : Rat) * ((2 : Nat) : Rat) = ((12 : Nat) : Rat); rw [← Rat.natCast_mul]
      have ht3 : (1 : Rat) / 3 * (42 * (I.r : Rat)) = ((14 * I.r : Nat) : Rat) := by
        rw [← Rat.mul_assoc, rat_div_mul_eq (by decide) (by
          change ((1 : Nat) : Rat) * ((42 : Nat) : Rat) = ((14 : Nat) : Rat) * ((3 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]), Rat.natCast_mul 14 I.r]
      rw [ht1, ht2, ht3, ← Rat.natCast_add] at hmul
      have hnat : 9 * I.r + 12 * I.a ≤ 14 * I.r := by exact_mod_cast hmul
      omega
    have h9qH : 9 * (I.q + I.H) ≤ 14 * I.P := by
      have h314 : (3 : Rat) / 14 ≤ I.beta := by
        have hnn := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := I.a)))
          (Rat.mul_pos (by decide : (0 : Rat) < 7) hrpos)
        have h := (Rat.add_le_add_left (c := (3 : Rat) / 14)).mpr hnn
        rw [Rat.add_zero] at h; exact Rat.le_trans h hb.1
      have h914 : (9 : Rat) / 14 * (I.q : Rat) + (I.H : Rat) ≤ (I.P : Rat) := by
        have h1 : (9 : Rat) / 14 ≤ 3 * I.beta := by
          have := Rat.mul_le_mul_of_nonneg_left h314 (by decide : (0 : Rat) ≤ 3)
          have heq : (3 : Rat) * ((3 : Rat) / 14) = (9 : Rat) / 14 := by
            rw [rat_mul_div_assoc]; apply congrArg (· / (14 : Rat))
            change ((3 : Nat) : Rat) * ((3 : Nat) : Rat) = ((9 : Nat) : Rat); rw [← Rat.natCast_mul]
          rwa [heq] at this
        exact Rat.le_trans ((Rat.add_le_add_right (c := (I.H : Rat))).mpr
          (Rat.mul_le_mul_of_nonneg_right h1 Rat.natCast_nonneg)) h3bqH
      have hmul := Rat.mul_le_mul_of_nonneg_right h914 (by decide : (0 : Rat) ≤ 14)
      rw [Rat.add_mul, Rat.mul_comm ((9 : Rat) / 14), Rat.mul_assoc (I.q : Rat),
          rat_div_mul_cancel (by decide)] at hmul
      have hcast : ((9 * I.q + 14 * I.H : Nat) : Rat) ≤ ((14 * I.P : Nat) : Rat) := by
        rw [Rat.natCast_add, Rat.natCast_mul 9 I.q, Rat.natCast_mul 14 I.H, Rat.natCast_mul 14 I.P,
            Rat.mul_comm ((9 : Nat) : Rat), Rat.mul_comm ((14 : Nat) : Rat) (I.H : Rat),
            Rat.mul_comm ((14 : Nat) : Rat) (I.P : Rat)]
        exact hmul
      have hnat : 9 * I.q + 14 * I.H ≤ 14 * I.P := by exact_mod_cast hcast
      omega
    omega

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
