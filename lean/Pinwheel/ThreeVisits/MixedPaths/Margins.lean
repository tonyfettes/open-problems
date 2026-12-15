import Pinwheel.ThreeVisits.MixedPaths.CostsMain

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Column margins and crossings (`mixed_paths.md`, Section 4)

Defines available guards `M`, pair deficits `A, B`, crossing deficits `bCross`, and crossing
offsets `crossX`. Proves `q + H ≤ r`, `M ≥ 3βq + H`, `S_k ≥ D/2` after guards, Eq. (7)
(`margin_bound`), and the outer-deadline inequality at crossings (`cross_outer_deadline`).
-/

namespace MixedInput

/-- Whether guard `i < G` is available (`S_i ≥ D / 2`, i.e., `D ≤ 2 * S_i`). -/
def availGuard (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.G) : Bool :=
  decide (I.D ≤ 2 * I.S ⟨i.val, by have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha)

/-- Number `M` of available guards. -/
def M (I : MixedInput) (ha : I.a < 2 * I.t) : Nat :=
  ((List.finRange I.G).filter (I.availGuard ha)).length

theorem M_le_G (I : MixedInput) (ha : I.a < 2 * I.t) : I.M ha ≤ I.G := by
  unfold M
  have h := List.length_filter_le (p := I.availGuard ha) (List.finRange I.G)
  simp only [List.length_finRange] at h; exact h

/-- Since `S` is sorted, unavailable guards form the prefix `0 .. G - M - 1`
and available guards form the suffix `G - M .. G - 1`. -/
theorem availGuard_iff (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.G) :
    I.availGuard ha i = true ↔ I.G - I.M ha ≤ i.val := by
  -- Apply the downward-closed prefix lemma to `¬ availGuard`!
  let negP : Fin I.G → Bool := fun k => !(I.availGuard ha k)
  have hmono : ∀ j k : Fin I.G, j.val ≤ k.val → negP k = true → negP j = true := by
    intro j k hjk hpk
    dsimp only [negP, availGuard] at hpk ⊢
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at hpk ⊢
    have hs : I.S ⟨j.val, by have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha ≤
        I.S ⟨k.val, by have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha :=
      I.s_sorted _ _ (by dsimp only; omega)
    omega
  have hlen : ∀ (m : Nat) (p : Fin m → Bool),
      (∀ j k : Fin m, j.val ≤ k.val → p k = true → p j = true) →
      ∀ x : Fin m, p x = true ↔ x.val < ((List.finRange m).filter p).length := by
    intro m
    induction m with
    | zero => intro _ _ x; exact Fin.elim0 x
    | succ m ih =>
      intro p hp x
      rw [List.finRange_succ, List.filter_cons]
      cases hp0 : p 0 with
      | true =>
        simp only [↓reduceIte, List.length_cons, List.filter_map, List.length_map]
        cases x using Fin.cases with
        | zero => simp [hp0]
        | succ y =>
          have hy := ih (p ∘ Fin.succ)
            (fun j k hjk hk => hp j.succ k.succ (by simp [Fin.val_succ]; omega) hk) y
          simp only [Function.comp_apply, Fin.val_succ] at hy ⊢
          rw [hy]; omega
      | false =>
        have hall : ∀ y : Fin m, p y.succ = false := by
          intro y
          cases hy : p y.succ with
          | false => rfl
          | true => have := hp 0 y.succ (Nat.zero_le _) hy; rw [hp0] at this; cases this
        have hnil : ((List.finRange m).map Fin.succ).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz; rcases List.mem_map.mp hz with ⟨y, _, rfl⟩; rw [hall y]; decide
        simp only [Bool.false_eq_true, ↓reduceIte, hnil, List.length_nil]
        cases x using Fin.cases with
        | zero => simp [hp0]
        | succ y => simp [hall y]
  have hpart : ((List.finRange I.G).filter negP).length + I.M ha = I.G := by
    unfold M
    have hgen : ∀ (l : List (Fin I.G)) (f : Fin I.G → Bool),
        (l.filter (fun x => !f x)).length + (l.filter f).length = l.length := by
      intro l f
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons]
        cases f a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have h := hgen (List.finRange I.G) (I.availGuard ha)
    simp only [List.length_finRange] at h; exact h
  have hneg := hlen I.G negP hmono i
  dsimp only [negP] at hneg hpart
  cases hav : I.availGuard ha i with
  | true =>
    rw [hav] at hneg
    simp only [Bool.not_true, Bool.false_eq_true, false_iff, Nat.not_lt] at hneg
    simp only [true_iff]; omega
  | false =>
    rw [hav] at hneg
    simp only [Bool.not_false, true_iff] at hneg
    simp only [Bool.false_eq_true, false_iff, Nat.not_le]; omega

theorem u_le_G_sub_M (I : MixedInput) (ha : I.a < 2 * I.t) : I.u ≤ I.G - I.M ha := by
  by_cases hu : I.u = 0
  · omega
  · have huG := (I.count_identities ha).1
    have hlt : I.S ⟨I.u - 1, by have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha < 2 * I.a :=
      (I.s_lt_two_a_iff ⟨I.u - 1, by have := I.u_le_a_add_t; omega⟩).mpr (by dsimp only; omega)
    have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
    have hnot : I.availGuard ha ⟨I.u - 1, by omega⟩ = false := by
      unfold availGuard; dsimp only; exact decide_eq_false (by omega)
    have hiff := I.availGuard_iff ha ⟨I.u - 1, by omega⟩
    rw [hnot] at hiff
    simp only [Bool.false_eq_true, false_iff, Nat.not_le] at hiff
    omega

/-- Pair deficits `A_i = D - S_{G + 2i}` and `B_i = D - S_{G + 2i + 1}` (`i : Fin P`). -/
def A (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.P) : Nat :=
  I.D - I.S ⟨I.G + 2 * i.val, by have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha

def B (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.P) : Nat :=
  I.D - I.S ⟨I.G + 2 * i.val + 1, by have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha

/-- Crossing deficits `b_j = D - S_{a + C - 1 - j}` (`j : Fin H`), nondecreasing in `j`. -/
def bCross (I : MixedInput) (ha : I.a < 2 * I.t) (j : Fin I.H) : Nat :=
  I.D - I.S ⟨I.a + I.C - 1 - j.val, by have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha

theorem B_le_A (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.P) : I.B ha i ≤ I.A ha i := by
  unfold A B
  have h := I.s_sorted ⟨I.dOff + (I.G + 2 * i.val), by have := I.dOff_add_a; have := (I.count_identities ha).2.2.2.2.1; have := I.C_le_t ha; omega⟩
    ⟨I.dOff + (I.G + 2 * i.val + 1), by have := I.dOff_add_a; have := (I.count_identities ha).2.2.2.2.1; have := I.C_le_t ha; omega⟩
    (by dsimp only; omega)
  unfold S; dsimp only; omega

theorem A_succ_le_B (I : MixedInput) (ha : I.a < 2 * I.t) (i j : Fin I.P) (hij : i.val < j.val) :
    I.A ha j ≤ I.B ha i := by
  unfold A B
  have h := I.s_sorted ⟨I.dOff + (I.G + 2 * i.val + 1), by have := I.dOff_add_a; have := (I.count_identities ha).2.2.2.2.1; have := I.C_le_t ha; omega⟩
    ⟨I.dOff + (I.G + 2 * j.val), by have := I.dOff_add_a; have := (I.count_identities ha).2.2.2.2.1; have := I.C_le_t ha; omega⟩
    (by dsimp only; omega)
  unfold S; dsimp only; omega

theorem bCross_sorted (I : MixedInput) (ha : I.a < 2 * I.t) (i j : Fin I.H) (hij : i.val ≤ j.val) :
    I.bCross ha i ≤ I.bCross ha j := by
  unfold bCross
  have hcnt := I.count_identities ha
  have h := I.s_sorted ⟨I.dOff + (I.a + I.C - 1 - j.val), by have := I.dOff_add_a; have := I.C_le_t ha; omega⟩
    ⟨I.dOff + (I.a + I.C - 1 - i.val), by have := I.dOff_add_a; have := I.C_le_t ha; omega⟩
    (by dsimp only; omega)
  unfold S; dsimp only; omega

/-- If `P + H > 0`, then `C = C0` (so Eq. (5) applies). -/
theorem C_eq_C0_of_P_add_H_pos (I : MixedInput) (hPH : 0 < I.P + I.H) : I.C = I.C0 := by
  dsimp only [C, P, H, w] at *
  omega

/-- Helper: each term of the Eq. (5) sum is nonnegative. -/
private theorem eq5_term_nonneg (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin (I.a + I.C)) :
    (0 : Rat) ≤ min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3) := by
  change (0 : Rat) ≤ if (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ≤ (1 : Rat) / 3
    then _ else _
  by_cases h : (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ≤ (1 : Rat) / 3
  · simp only [h, ↓reduceIte]
    exact rat_div_nonneg Rat.natCast_nonneg (rat_natCast_pos (by have := I.hD_pos; omega))
  · simp only [h, ↓reduceIte]; exact rat_div_nonneg (by decide) (by decide)

/-- Helper: `finSum` of `min((D - S)/(D + S), 1/3)` is nonnegative. -/
private theorem eq5_sum_nonneg (I : MixedInput) (ha : I.a < 2 * I.t) :
    (0 : Rat) ≤ finSum (fun i : Fin (I.a + I.C) =>
      min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) :=
  finSum_nonneg (I.eq5_term_nonneg ha)

/-- Section 4 bounds when `0 < P + H`: `q + H ≤ r`, and if `H > 0`, `q + H ≤ 2 * a`. -/
theorem q_add_H_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (hPH : 0 < I.P + I.H) :
    I.q + I.H ≤ I.r ∧ (0 < I.H → I.q + I.H ≤ 2 * I.a) := by
  have h5 := I.eq5 ha (I.C_eq_C0_of_P_add_H_pos hPH)
  have hsum_nn := I.eq5_sum_nonneg ha
  have hU_nn : (0 : Rat) ≤ (I.U : Rat) / 9 := rat_div_nonneg Rat.natCast_nonneg (by decide)
  have hbqH : I.beta * (I.q : Rat) + (I.H : Rat) / 3 ≤ (I.G : Rat) / 3 := by
    have hnn : (0 : Rat) ≤ finSum (fun i : Fin (I.a + I.C) =>
        min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) + (I.U : Rat) / 9 := by
      have := rat_add_le_add hsum_nn hU_nn; rwa [Rat.add_zero] at this
    have h1 := (Rat.add_le_add_right (c := I.beta * (I.q : Rat) + (I.H : Rat) / 3)).mpr hnn
    rw [Rat.zero_add, ← Rat.add_assoc] at h1
    exact Rat.le_trans h1 h5
  have hcnt := I.count_identities ha
  have hb := I.beta_bounds
  have hrpos : (0 : Rat) < (I.r : Rat) := rat_natCast_pos I.hr
  have h1 : I.q + I.H ≤ I.r := by
    have hstep := Rat.le_trans
      (rat_add_le_add (Rat.mul_le_mul_of_nonneg_right hb.2 Rat.natCast_nonneg) Rat.le_refl) hbqH
    have hmul := Rat.mul_le_mul_of_nonneg_right hstep (Rat.le_of_lt (Rat.mul_pos (by decide : (0 : Rat) < 6) hrpos))
    have h2r_ne : 2 * (I.r : Rat) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos (by decide) hrpos)
    have hl : ((I.a : Rat) / (2 * (I.r : Rat)) * (I.q : Rat) + (I.H : Rat) / 3) * (6 * (I.r : Rat)) =
        ((3 * I.a * I.q + 2 * I.H * I.r : Nat) : Rat) := by
      rw [Rat.add_mul, rat_mul_right_comm ((I.a : Rat) / _) (I.q : Rat) (6 * (I.r : Rat)),
          rat_div_mul_eq h2r_ne (by
            have h6 : (6 : Rat) = 3 * 2 := by
              change ((6 : Nat) : Rat) = ((3 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul]
            rw [h6, Rat.mul_assoc 3 2 (I.r : Rat), Rat.mul_comm (I.a : Rat) (3 * _),
                Rat.mul_assoc 3 (2 * (I.r : Rat)) (I.a : Rat),
                Rat.mul_comm (2 * (I.r : Rat)) (I.a : Rat), ← Rat.mul_assoc 3 (I.a : Rat)]),
          ← Rat.mul_assoc ((I.H : Rat) / 3),
          rat_div_mul_eq (by decide) (by
            rw [Rat.mul_comm (I.H : Rat) 6, rat_mul_right_comm 2 (I.H : Rat) 3]
            apply congrArg (· * (I.H : Rat))
            change ((6 : Nat) : Rat) = ((2 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul]),
          Rat.natCast_add, Rat.natCast_mul (3 * I.a), Rat.natCast_mul 3 I.a,
          Rat.natCast_mul (2 * I.H), Rat.natCast_mul 2 I.H]
      rfl
    have hr : (I.G : Rat) / 3 * (6 * (I.r : Rat)) = ((2 * I.G * I.r : Nat) : Rat) := by
      rw [← Rat.mul_assoc, rat_div_mul_eq (by decide) (by
            rw [Rat.mul_comm (I.G : Rat) 6, rat_mul_right_comm 2 (I.G : Rat) 3]
            apply congrArg (· * (I.G : Rat))
            change ((6 : Nat) : Rat) = ((2 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul]),
          Rat.natCast_mul (2 * I.G), Rat.natCast_mul 2 I.G]
      rfl
    rw [hl, hr] at hmul
    have hnat : 3 * I.a * I.q + 2 * I.H * I.r ≤ 2 * I.G * I.r := by exact_mod_cast hmul
    by_cases hH0 : I.H = 0
    · -- `3 * a * q ≤ 2 * G * r ≤ 3 * a * r`
      have h2Gr : 2 * I.G * I.r ≤ 3 * I.a * I.r := Nat.mul_le_mul_right I.r hcnt.2.2.2.2.2.2.2.2.2.1
      have : I.q ≤ I.r := by
        have h3aq : 3 * I.a * I.q ≤ 3 * I.a * I.r := by omega
        exact Nat.le_of_mul_le_mul_left h3aq (by have := I.a_pos; omega)
      omega
    · -- `H > 0`: `G + H ≤ a` (since `w = 0`, `G + H = g = a - C ≤ a`)
      have hGH : I.G + I.H ≤ I.a := by dsimp only [w, H, g, G] at *; omega
      have h1' : 3 * I.a * I.q + 4 * I.H * I.r ≤ 2 * I.a * I.r := by
        have hGr : 2 * I.G * I.r + 2 * I.H * I.r ≤ 2 * I.a * I.r := by
          rw [← Nat.add_mul, ← Nat.mul_add]; exact Nat.mul_le_mul_right I.r (by omega)
        have h4 : 4 * I.H * I.r = 2 * I.H * I.r + 2 * I.H * I.r := by rw [← Nat.add_mul, ← Nat.add_mul]
        omega
      have h3aH : 3 * I.a * I.H ≤ 4 * I.H * I.r := by
        have ha_le_r : I.a ≤ I.r := by have := I.dOff_add_a; omega
        have h3 : 3 * I.a * I.H ≤ 3 * I.r * I.H := Nat.mul_le_mul_right I.H (by omega)
        have h4 : 3 * I.r * I.H ≤ 4 * I.r * I.H := Nat.mul_le_mul_right I.H (by omega)
        have hcomm : 4 * I.r * I.H = 4 * I.H * I.r := by rw [Nat.mul_assoc, Nat.mul_comm I.r I.H, ← Nat.mul_assoc]
        omega
      have h3 : 3 * I.a * (I.q + I.H) ≤ 3 * I.a * I.r := by
        have h2a : 2 * I.a * I.r ≤ 3 * I.a * I.r := Nat.mul_le_mul_right I.r (by omega)
        rw [Nat.mul_add]; omega
      exact Nat.le_of_mul_le_mul_left h3 (by have := I.a_pos; omega)
  have h2 : 0 < I.H → I.q + I.H ≤ 2 * I.a := by
    intro hHpos
    have hGH : I.G + I.H ≤ I.a := by dsimp only [w, H, g, G] at *; omega
    have h314 : (3 : Rat) / 14 ≤ I.beta := by
      have hnn := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := I.a)))
        (Rat.mul_pos (by decide : (0 : Rat) < 7) hrpos)
      have h := (Rat.add_le_add_left (c := (3 : Rat) / 14)).mpr hnn
      rw [Rat.add_zero] at h
      exact Rat.le_trans h hb.1
    have hstep := Rat.le_trans
      (rat_add_le_add (Rat.mul_le_mul_of_nonneg_right h314 Rat.natCast_nonneg) Rat.le_refl) hbqH
    have hmul := Rat.mul_le_mul_of_nonneg_right hstep (by decide : (0 : Rat) ≤ 42)
    rw [Rat.add_mul, Rat.mul_comm ((3 : Rat) / 14), Rat.mul_assoc (I.q : Rat),
        rat_div_mul_eq (by decide) (by
          change ((3 : Nat) : Rat) * ((42 : Nat) : Rat) = ((9 : Nat) : Rat) * ((14 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]),
        rat_div_mul_eq (by decide) (by
          rw [Rat.mul_comm (I.H : Rat) 42, rat_mul_right_comm 14 (I.H : Rat) 3]
          apply congrArg (· * (I.H : Rat))
          change ((42 : Nat) : Rat) = ((14 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul]),
        rat_div_mul_eq (by decide) (by
          rw [Rat.mul_comm (I.G : Rat) 42, rat_mul_right_comm 14 (I.G : Rat) 3]
          apply congrArg (· * (I.G : Rat))
          change ((42 : Nat) : Rat) = ((14 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul])] at hmul
    have hnat : 9 * I.q + 14 * I.H ≤ 14 * I.G := by
      have hcast : ((9 * I.q + 14 * I.H : Nat) : Rat) ≤ ((14 * I.G : Nat) : Rat) := by
        rw [Rat.natCast_add, Rat.natCast_mul 9 I.q, Rat.natCast_mul 14 I.H, Rat.natCast_mul 14 I.G,
            Rat.mul_comm ((9 : Nat) : Rat)]
        exact hmul
      exact_mod_cast hcast
    omega
  exact ⟨h1, h2⟩

/-- Helper: if `2 * S_k < D`, then `min((D - S_k)/(D + S_k), 1/3) = 1/3`. -/
private theorem min_eq_third_of_lt_half_D (D Sval : Nat) (_hD : 0 < D) (hlt : 2 * Sval < D) :
    min (((D - Sval : Nat) : Rat) / ((D + Sval : Nat) : Rat)) ((1 : Rat) / 3) = (1 : Rat) / 3 := by
  have h13_le : (1 : Rat) / 3 ≤ ((D - Sval : Nat) : Rat) / ((D + Sval : Nat) : Rat) := by
    have hDS_pos : (0 : Rat) < ((D + Sval : Nat) : Rat) := rat_natCast_pos (by omega)
    apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 3) hDS_pos)
    rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide), Rat.one_mul,
        Rat.mul_comm (3 : Rat), ← Rat.mul_assoc _ ((D + Sval : Nat) : Rat),
        rat_div_mul_cancel (rat_ne_zero_of_pos hDS_pos)]
    have hnat : D + Sval ≤ (D - Sval) * 3 := by omega
    have hcast : ((D + Sval : Nat) : Rat) ≤ (((D - Sval) * 3 : Nat) : Rat) := by exact_mod_cast hnat
    rwa [Rat.natCast_mul (D - Sval)] at hcast
  change (if (((D - Sval : Nat) : Rat) / ((D + Sval : Nat) : Rat)) ≤ (1 : Rat) / 3 then _ else _) = (1 : Rat) / 3
  by_cases h : (((D - Sval : Nat) : Rat) / ((D + Sval : Nat) : Rat)) ≤ (1 : Rat) / 3
  · simp only [h, ↓reduceIte]; exact Rat.le_antisymm h h13_le
  · simp only [h, ↓reduceIte]

/-- Available guard count bound: when `0 < P + H`, `3 * β * q + H ≤ M`. -/
theorem M_ge_bound (I : MixedInput) (ha : I.a < 2 * I.t) (hPH : 0 < I.P + I.H) :
    3 * I.beta * (I.q : Rat) + (I.H : Rat) ≤ (I.M ha : Rat) := by
  have h5 := I.eq5 ha (I.C_eq_C0_of_P_add_H_pos hPH)
  have hcnt := I.count_identities ha
  have hMle := I.M_le_G ha
  -- The first `G - M` terms of `∑ min(..., 1/3)` each equal `1/3`!
  have hsum_ge : ((I.G - I.M ha : Nat) : Rat) / 3 ≤ finSum (fun i : Fin (I.a + I.C) =>
      min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) := by
    rw [finSum_split (by omega : I.G - I.M ha ≤ I.a + I.C)]
    have h1 : ((I.G - I.M ha : Nat) : Rat) / 3 ≤ finSum (fun i : Fin (I.G - I.M ha) =>
        min (((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)) ((1 : Rat) / 3)) := by
      rw [show ((I.G - I.M ha : Nat) : Rat) / 3 = finSum (fun _ : Fin (I.G - I.M ha) => (1 : Rat) / 3) by
        rw [finSum_const, rat_mul_div_assoc, Rat.mul_one]]
      apply finSum_le; intro i
      have hnot : I.availGuard ha ⟨i.val, by omega⟩ = false := by
        cases h : I.availGuard ha ⟨i.val, by omega⟩ with
        | false => rfl
        | true => have := (I.availGuard_iff ha ⟨i.val, by omega⟩).mp h; dsimp only at this; omega
      have hlt : 2 * I.S ⟨i.val, by omega⟩ ha < I.D := by
        unfold availGuard at hnot; dsimp only at hnot; rw [decide_eq_false_iff_not] at hnot; omega
      rw [min_eq_third_of_lt_half_D I.D _ I.hD_pos hlt]; exact Rat.le_refl
    have h2 : (0 : Rat) ≤ finSum (fun i : Fin (I.a + I.C - (I.G - I.M ha)) =>
        min (((I.D - I.S ⟨I.G - I.M ha + i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.G - I.M ha + i.val, by omega⟩ ha : Nat) : Rat)) ((1 : Rat) / 3)) :=
      finSum_nonneg (fun i => I.eq5_term_nonneg ha ⟨I.G - I.M ha + i.val, by omega⟩)
    have hadd := rat_add_le_add h1 h2; rwa [Rat.add_zero] at hadd
  have hU_nn : (0 : Rat) ≤ (I.U : Rat) / 9 := rat_div_nonneg Rat.natCast_nonneg (by decide)
  have hstep : ((I.G - I.M ha : Nat) : Rat) / 3 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 ≤ (I.G : Rat) / 3 := by
    have h1 := rat_add_le_add (rat_add_le_add (rat_add_le_add hsum_ge hU_nn) (Rat.le_refl (a := I.beta * (I.q : Rat))))
      (Rat.le_refl (a := (I.H : Rat) / 3))
    have h2 := Rat.le_trans h1 h5
    have hre : ((I.G - I.M ha : Nat) : Rat) / 3 + 0 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 =
        ((I.G - I.M ha : Nat) : Rat) / 3 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 := by rw [Rat.add_zero]
    rwa [hre] at h2
  have hmul3 := Rat.mul_le_mul_of_nonneg_right hstep (by decide : (0 : Rat) ≤ 3)
  rw [Rat.add_mul, Rat.add_mul, rat_div_mul_cancel (by decide), rat_div_mul_cancel (by decide),
      rat_div_mul_cancel (by decide)] at hmul3
  have hG_eq : (I.G : Rat) = ((I.G - I.M ha : Nat) : Rat) + (I.M ha : Rat) := by
    rw [← Rat.natCast_add, Nat.sub_add_cancel hMle]
  rw [hG_eq, Rat.add_assoc] at hmul3
  have hcancel := (Rat.add_le_add_left (c := ((I.G - I.M ha : Nat) : Rat))).mp hmul3
  have h3b : I.beta * (I.q : Rat) * 3 = 3 * I.beta * (I.q : Rat) := by
    rw [Rat.mul_comm (I.beta * (I.q : Rat)) 3, Rat.mul_assoc]
  rwa [h3b] at hcancel

/-- Every task after the `G` guards has slack `≥ D / 2` (when `0 < P + H`). -/
theorem after_guards_ge_half_D (I : MixedInput) (ha : I.a < 2 * I.t) (hPH : 0 < I.P + I.H)
    (k : Fin (I.a + I.C)) (hk : I.G ≤ k.val) : I.D ≤ 2 * I.S k ha := by
  apply Classical.byContradiction
  intro hlt
  have h5 := I.eq5 ha (I.C_eq_C0_of_P_add_H_pos hPH)
  have hcnt := I.count_identities ha
  have hsum_ge : ((I.G + 1 : Nat) : Rat) / 3 ≤ finSum (fun i : Fin (I.a + I.C) =>
      min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) := by
    rw [finSum_split (by omega : I.G + 1 ≤ I.a + I.C)]
    have h1 : ((I.G + 1 : Nat) : Rat) / 3 ≤ finSum (fun i : Fin (I.G + 1) =>
        min (((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)) ((1 : Rat) / 3)) := by
      rw [show ((I.G + 1 : Nat) : Rat) / 3 = finSum (fun _ : Fin (I.G + 1) => (1 : Rat) / 3) by
        rw [finSum_const, rat_mul_div_assoc, Rat.mul_one]]
      apply finSum_le; intro i
      have hs_le : I.S ⟨i.val, by omega⟩ ha ≤ I.S k ha :=
        I.s_sorted ⟨I.dOff + i.val, by have := I.dOff_add_a; have := I.C_le_t ha; omega⟩
          ⟨I.dOff + k.val, by have := I.dOff_add_a; have := I.C_le_t ha; omega⟩ (by dsimp only; omega)
      rw [min_eq_third_of_lt_half_D I.D _ I.hD_pos (by omega)]; exact Rat.le_refl
    have h2 : (0 : Rat) ≤ finSum (fun i : Fin (I.a + I.C - (I.G + 1)) =>
        min (((I.D - I.S ⟨I.G + 1 + i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨I.G + 1 + i.val, by omega⟩ ha : Nat) : Rat)) ((1 : Rat) / 3)) :=
      finSum_nonneg (fun i => I.eq5_term_nonneg ha ⟨I.G + 1 + i.val, by omega⟩)
    have hadd := rat_add_le_add h1 h2; rwa [Rat.add_zero] at hadd
  have hbeta_nn : (0 : Rat) ≤ I.beta :=
    Rat.le_trans (rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) (rat_natCast_pos I.hr))) I.beta_bounds.2
  have hrest_nn : (0 : Rat) ≤ (I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 := by
    have h1 := rat_add_le_add (rat_div_nonneg (Rat.natCast_nonneg (a := I.U)) (by decide : (0 : Rat) < 9))
      (Rat.mul_nonneg hbeta_nn (Rat.natCast_nonneg (a := I.q)))
    have h2 := rat_add_le_add h1 (rat_div_nonneg (Rat.natCast_nonneg (a := I.H)) (by decide : (0 : Rat) < 3))
    rwa [Rat.add_zero, Rat.add_zero] at h2
  have hle : ((I.G + 1 : Nat) : Rat) / 3 ≤ (I.G : Rat) / 3 := by
    have h1 := rat_add_le_add hsum_ge hrest_nn
    rw [Rat.add_zero] at h1
    have hre : (finSum (fun i : Fin (I.a + I.C) =>
          min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
        ((I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3)) =
        finSum (fun i : Fin (I.a + I.C) =>
          min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) +
        (I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 := by ac_rfl
    rw [hre] at h1
    exact Rat.le_trans h1 h5
  have hmul := Rat.mul_le_mul_of_nonneg_right hle (by decide : (0 : Rat) ≤ 3)
  rw [rat_div_mul_cancel (by decide), rat_div_mul_cancel (by decide)] at hmul
  have hnat : I.G + 1 ≤ I.G := by exact_mod_cast hmul
  omega

/-- Helper 1 for Eq. (7): `N * (X / (2D - X)) ≤ B`. -/
private theorem margin_NX_le_B (I : MixedInput) (ha : I.a < 2 * I.t) (hPH : 0 < I.P + I.H)
    {m : Nat} (hm_pos : 1 ≤ m) (hk_lt : I.G + 2 * (m - 1) < I.a + I.C) :
    let X := I.D - I.S ⟨I.G + 2 * (m - 1), hk_lt⟩ ha
    let N := I.G + 2 * m - 1
    let B : Rat := (I.G : Rat) / 3 - (I.U : Rat) / 9 - I.beta * (I.q : Rat) - (I.H : Rat) / 3
    (N : Rat) * ((X : Rat) / ((2 * I.D - X : Nat) : Rat)) ≤ B := by
  intro X N B
  have h5 := I.eq5 ha (I.C_eq_C0_of_P_add_H_pos hPH)
  have hhalf := I.after_guards_ge_half_D ha hPH ⟨I.G + 2 * (m - 1), hk_lt⟩ (by dsimp only; omega)
  have hX_le : 2 * X ≤ I.D := by dsimp only [X]; omega
  have hDpos := I.hD_pos
  have h2DX_pos : (0 : Rat) < ((2 * I.D - X : Nat) : Rat) := rat_natCast_pos (by omega)
  have hN_le : N ≤ I.a + I.C := by dsimp only [N]; omega
  have hsum_ge : (N : Rat) * ((X : Rat) / ((2 * I.D - X : Nat) : Rat)) ≤
      finSum (fun i : Fin (I.a + I.C) =>
        min (((I.D - I.S i ha : Nat) : Rat) / ((I.D + I.S i ha : Nat) : Rat)) ((1 : Rat) / 3)) := by
    rw [finSum_split hN_le]
    have h1 : (N : Rat) * ((X : Rat) / ((2 * I.D - X : Nat) : Rat)) ≤
        finSum (fun i : Fin N =>
          min (((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)) ((1 : Rat) / 3)) := by
      rw [← finSum_const]; apply finSum_le; intro i
      have hs_le : I.S ⟨i.val, by omega⟩ ha ≤ I.S ⟨I.G + 2 * (m - 1), hk_lt⟩ ha :=
        I.s_sorted ⟨I.dOff + i.val, by have := I.dOff_add_a; have := I.C_le_t ha; omega⟩
          ⟨I.dOff + (I.G + 2 * (m - 1)), by have := I.dOff_add_a; have := I.C_le_t ha; omega⟩
          (by have := i.isLt; dsimp only [N] at this; dsimp only; omega)
      have hS_le_D : I.S ⟨I.G + 2 * (m - 1), hk_lt⟩ ha ≤ I.D := Nat.min_le_left _ _
      have hS_eq : I.D + I.S ⟨I.G + 2 * (m - 1), hk_lt⟩ ha = 2 * I.D - X := by dsimp only [X]; omega
      have hmono : (X : Rat) / ((2 * I.D - X : Nat) : Rat) ≤
          ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) := by
        have hDS_pos : (0 : Rat) < ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) := rat_natCast_pos (by omega)
        have ha1 : (X : Rat) / ((2 * I.D - X : Nat) : Rat) ≤ (X : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) :=
          rat_div_le_div_of_le_right Rat.natCast_nonneg hDS_pos (by exact_mod_cast (by omega : I.D + I.S ⟨i.val, by omega⟩ ha ≤ 2 * I.D - X))
        have ha2 : (X : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) ≤
            ((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) :=
          rat_div_le_div_of_le_left hDS_pos (by exact_mod_cast (by dsimp only [X]; omega : X ≤ I.D - I.S ⟨i.val, by omega⟩ ha))
        exact Rat.le_trans ha1 ha2
      have hle_third : (X : Rat) / ((2 * I.D - X : Nat) : Rat) ≤ (1 : Rat) / 3 := by
        apply rat_le_of_mul_le_mul_right (Rat.mul_pos (by decide : (0 : Rat) < 3) h2DX_pos)
        have hl : (X : Rat) / ((2 * I.D - X : Nat) : Rat) * (3 * ((2 * I.D - X : Nat) : Rat)) = (X : Rat) * 3 := by
          rw [Rat.mul_comm (3 : Rat), ← Rat.mul_assoc, rat_div_mul_cancel (rat_ne_zero_of_pos h2DX_pos)]
        have hr : (1 : Rat) / 3 * (3 * ((2 * I.D - X : Nat) : Rat)) = ((2 * I.D - X : Nat) : Rat) := by
          rw [← Rat.mul_assoc, rat_div_mul_cancel (by decide), Rat.one_mul]
        rw [hl, hr]
        have hnat : X * 3 ≤ 2 * I.D - X := by omega
        have hcast : ((X * 3 : Nat) : Rat) ≤ ((2 * I.D - X : Nat) : Rat) := by exact_mod_cast hnat
        rwa [Rat.natCast_mul X 3] at hcast
      change (X : Rat) / ((2 * I.D - X : Nat) : Rat) ≤ if _ ≤ (1 : Rat) / 3 then _ else _
      by_cases hc : (((I.D - I.S ⟨i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨i.val, by omega⟩ ha : Nat) : Rat)) ≤ (1 : Rat) / 3
      · simp only [hc, ↓reduceIte]; exact hmono
      · simp only [hc, ↓reduceIte]; exact hle_third
    have h2 : (0 : Rat) ≤ finSum (fun i : Fin (I.a + I.C - N) =>
        min (((I.D - I.S ⟨N + i.val, by omega⟩ ha : Nat) : Rat) / ((I.D + I.S ⟨N + i.val, by omega⟩ ha : Nat) : Rat)) ((1 : Rat) / 3)) :=
      finSum_nonneg (fun i => I.eq5_term_nonneg ha ⟨N + i.val, by omega⟩)
    have hadd := rat_add_le_add h1 h2; rwa [Rat.add_zero] at hadd
  have hsub := rat_sub_le_sub_right (Rat.le_trans
    (rat_add_le_add (rat_add_le_add (rat_add_le_add hsum_ge Rat.le_refl) Rat.le_refl) Rat.le_refl) h5)
    ((I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3)
  have hl : (N : Rat) * ((X : Rat) / ((2 * I.D - X : Nat) : Rat)) +
      (I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 -
      ((I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3) =
      (N : Rat) * ((X : Rat) / ((2 * I.D - X : Nat) : Rat)) := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc ((N : Rat) * _), Rat.add_assoc ((N : Rat) * _),
        Rat.add_assoc ((N : Rat) * _), Rat.add_neg_cancel, Rat.add_zero]
  have hr : (I.G : Rat) / 3 - ((I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3) = B := by
    dsimp only [B]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
  rwa [hl, hr] at hsub

/-- Helper 2 for Eq. (7): from `N * (X / (2D - X)) ≤ B` and `2X ≤ D`, deduce `D * (N - 3B) ≤ (N + B) * (D - 2X)`. -/
private theorem margin_step1 (D N X : Nat) (B : Rat) (hD : 0 < D) (h2X : 2 * X ≤ D)
    (hNX : (N : Rat) * ((X : Rat) / ((2 * D - X : Nat) : Rat)) ≤ B) :
    (D : Rat) * ((N : Rat) - 3 * B) ≤ ((N : Rat) + B) * ((D - 2 * X : Nat) : Rat) := by
  have h2DX_pos : (0 : Rat) < ((2 * D - X : Nat) : Rat) := rat_natCast_pos (by omega)
  have hmul := Rat.mul_le_mul_of_nonneg_right hNX (Rat.le_of_lt h2DX_pos)
  rw [Rat.mul_assoc (N : Rat), rat_div_mul_cancel (rat_ne_zero_of_pos h2DX_pos)] at hmul
  have h2DX_eq : ((2 * D - X : Nat) : Rat) = 2 * (D : Rat) - (X : Rat) := by
    have h : ((2 * D - X : Nat) : Rat) + (X : Rat) = 2 * (D : Rat) := by
      rw [← Rat.natCast_add, show 2 * D - X + X = 2 * D by omega, Rat.natCast_mul]; rfl
    rw [← h, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rw [h2DX_eq, rat_mul_sub] at hmul
  have haddX := (Rat.add_le_add_right (c := B * (X : Rat))).mpr hmul
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, ← Rat.add_mul] at haddX
  have h2mul := Rat.mul_le_mul_of_nonneg_left haddX (by decide : (0 : Rat) ≤ 2)
  have hD2X_eq : ((D - 2 * X : Nat) : Rat) = (D : Rat) - 2 * (X : Rat) := by
    have h : ((D - 2 * X : Nat) : Rat) + 2 * (X : Rat) = (D : Rat) := by
      have h2 : (2 : Rat) * (X : Rat) = ((2 * X : Nat) : Rat) := by rw [Rat.natCast_mul]; rfl
      rw [h2, ← Rat.natCast_add, show D - 2 * X + 2 * X = D by omega]
    rw [← h, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rw [hD2X_eq, rat_mul_sub, rat_mul_sub]
  have hsub := rat_sub_le_sub_left h2mul (((N : Rat) + B) * (D : Rat))
  have hl : ((N : Rat) + B) * (D : Rat) - 2 * (B * (2 * (D : Rat))) =
      (D : Rat) * (N : Rat) - (D : Rat) * (3 * B) := by
    rw [Rat.add_mul]
    have h4 : 2 * (B * (2 * (D : Rat))) = 4 * (B * (D : Rat)) := by
      rw [Rat.mul_comm (2 : Rat) (D : Rat), ← Rat.mul_assoc B, Rat.mul_comm (B * (D : Rat)) 2,
          ← Rat.mul_assoc 2 2]; congr 1
      change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
    have h4' : 4 * (B * (D : Rat)) = B * (D : Rat) + 3 * (B * (D : Rat)) := by
      have h4eq : (4 : Rat) = 1 + 3 := by
        change ((4 : Nat) : Rat) = ((1 : Nat) : Rat) + ((3 : Nat) : Rat); rw [← Rat.natCast_add]
      rw [h4eq, Rat.add_mul, Rat.one_mul]
    rw [h4, h4', Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg]
    have hcan : B * (D : Rat) + -(B * (D : Rat)) = 0 := Rat.add_neg_cancel _
    calc (N : Rat) * (D : Rat) + B * (D : Rat) + (-(B * (D : Rat)) + -(3 * (B * (D : Rat))))
        = (N : Rat) * (D : Rat) + (B * (D : Rat) + -(B * (D : Rat))) + -(3 * (B * (D : Rat))) := by ac_rfl
      _ = (N : Rat) * (D : Rat) + -(3 * (B * (D : Rat))) := by rw [hcan, Rat.add_zero]
      _ = (D : Rat) * (N : Rat) + -((D : Rat) * (3 * B)) := by
          rw [Rat.mul_comm (N : Rat) (D : Rat), Rat.mul_comm (D : Rat) (3 * B), Rat.mul_assoc]
  have hr : ((N : Rat) + B) * (D : Rat) - 2 * (((N : Rat) + B) * (X : Rat)) =
      ((N : Rat) + B) * (D : Rat) - ((N : Rat) + B) * (2 * (X : Rat)) := by
    congr 1; rw [← Rat.mul_assoc 2, Rat.mul_comm 2 ((N : Rat) + B), Rat.mul_assoc]
  rwa [hl, hr] at hsub

/-- Helper 3 for Eq. (7): `2a * (2m + U + 2q + 2H) ≤ D * (2m - 1 + U/3 + 3βq + H)`. -/
private theorem margin_2a_le_DN3B (I : MixedInput) {m : Nat} (hm_pos : 1 ≤ m) :
    2 * (I.a : Rat) * ((2 * m + I.U + 2 * I.q + 2 * I.H : Nat) : Rat) ≤
      (I.D : Rat) * (((2 * m - 1 : Nat) : Rat) + (I.U : Rat) / 3 + 3 * I.beta * (I.q : Rat) + (I.H : Rat)) := by
  have h7a_le_D : 7 * I.a ≤ I.D := by have := I.dOff_add_a; have := I.hDr; omega
  have hm1 : 2 * (I.a : Rat) * ((2 * m : Nat) : Rat) ≤ (I.D : Rat) * ((2 * m - 1 : Nat) : Rat) := by
    have hnat : 2 * I.a * (2 * m) ≤ I.D * (2 * m - 1) := by
      have h1 : 2 * I.a * (2 * m) ≤ 7 * I.a * (2 * m - 1) := by
        have : 4 * m ≤ 7 * (2 * m - 1) := by omega
        have := Nat.mul_le_mul_left I.a this
        rw [Nat.mul_comm I.a (4 * m), Nat.mul_comm I.a (7 * (2 * m - 1))] at this
        have h1a : 2 * I.a * (2 * m) = 4 * m * I.a := by
          rw [Nat.mul_assoc, Nat.mul_comm I.a (2 * m), ← Nat.mul_assoc, Nat.mul_assoc 2 2 m]
        have h1b : 7 * I.a * (2 * m - 1) = 7 * (2 * m - 1) * I.a := by
          rw [Nat.mul_assoc, Nat.mul_comm I.a (2 * m - 1), ← Nat.mul_assoc]
        omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_right (2 * m - 1) h7a_le_D)
    have hcast : ((2 * I.a * (2 * m) : Nat) : Rat) ≤ ((I.D * (2 * m - 1) : Nat) : Rat) := by exact_mod_cast hnat
    rwa [Rat.natCast_mul (2 * I.a), Rat.natCast_mul 2 I.a, Rat.natCast_mul I.D] at hcast
  have hm2 : 2 * (I.a : Rat) * (I.U : Rat) ≤ (I.D : Rat) * ((I.U : Rat) / 3) := by
    apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 3)
    rw [Rat.mul_assoc (I.D : Rat), rat_div_mul_cancel (by decide)]
    have hnat : 2 * I.a * I.U * 3 ≤ I.D * I.U := by
      have : 6 * I.a ≤ I.D := by omega
      have := Nat.mul_le_mul_right I.U this
      have : 2 * I.a * I.U * 3 = 6 * I.a * I.U := by
        rw [Nat.mul_assoc (2 * I.a), Nat.mul_comm I.U 3, ← Nat.mul_assoc (2 * I.a),
            Nat.mul_comm (2 * I.a) 3, ← Nat.mul_assoc 3 2 I.a]
      omega
    have hcast : ((2 * I.a * I.U * 3 : Nat) : Rat) ≤ ((I.D * I.U : Nat) : Rat) := by exact_mod_cast hnat
    rwa [Rat.natCast_mul (2 * I.a * I.U), Rat.natCast_mul (2 * I.a), Rat.natCast_mul 2 I.a,
         Rat.natCast_mul I.D] at hcast
  have hm3 : 2 * (I.a : Rat) * ((2 * I.q : Nat) : Rat) ≤ (I.D : Rat) * (3 * I.beta * (I.q : Rat)) := by
    have hstep : (I.D : Rat) * (3 * ((I.a : Rat) / (2 * (I.r : Rat))) * (I.q : Rat)) ≤
        (I.D : Rat) * (3 * I.beta * (I.q : Rat)) :=
      Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left I.beta_bounds.2 (by decide)) Rat.natCast_nonneg)
        Rat.natCast_nonneg
    apply Rat.le_trans _ hstep
    have h2r_pos : (0 : Rat) < 2 * (I.r : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos I.hr)
    apply rat_le_of_mul_le_mul_right h2r_pos
    have hr : (I.D : Rat) * (3 * ((I.a : Rat) / (2 * (I.r : Rat))) * (I.q : Rat)) * (2 * (I.r : Rat)) =
        ((3 * I.D * I.a * I.q : Nat) : Rat) := by
      have hdiv : ((I.a : Rat) / (2 * (I.r : Rat))) * (I.q : Rat) * (2 * (I.r : Rat)) = (I.a : Rat) * (I.q : Rat) := by
        rw [rat_mul_right_comm, rat_div_mul_cancel (rat_ne_zero_of_pos h2r_pos)]
      calc (I.D : Rat) * (3 * ((I.a : Rat) / (2 * (I.r : Rat))) * (I.q : Rat)) * (2 * (I.r : Rat))
          = (I.D : Rat) * 3 * (((I.a : Rat) / (2 * (I.r : Rat))) * (I.q : Rat) * (2 * (I.r : Rat))) := by
            rw [Rat.mul_assoc (I.D : Rat), Rat.mul_assoc 3, Rat.mul_assoc 3, ← Rat.mul_assoc (I.D : Rat) 3]
        _ = (I.D : Rat) * 3 * ((I.a : Rat) * (I.q : Rat)) := by rw [hdiv]
        _ = ((3 * I.D * I.a * I.q : Nat) : Rat) := by
            rw [Rat.mul_comm (I.D : Rat) 3, ← Rat.mul_assoc (3 * (I.D : Rat)),
                Rat.natCast_mul (3 * I.D * I.a), Rat.natCast_mul (3 * I.D), Rat.natCast_mul 3 I.D]
            rfl
    have hl : 2 * (I.a : Rat) * ((2 * I.q : Nat) : Rat) * (2 * (I.r : Rat)) =
        ((8 * I.r * I.a * I.q : Nat) : Rat) := by
      have hnat : 2 * I.a * (2 * I.q) * (2 * I.r) = 8 * I.r * I.a * I.q := by
        have h8 : 8 = 2 * 2 * 2 := rfl
        rw [h8]; ac_rfl
      have hcast : ((2 * I.a * (2 * I.q) * (2 * I.r) : Nat) : Rat) = ((8 * I.r * I.a * I.q : Nat) : Rat) := by
        exact_mod_cast hnat
      rw [Rat.natCast_mul (2 * I.a * (2 * I.q)), Rat.natCast_mul (2 * I.a) (2 * I.q),
          Rat.natCast_mul 2 I.a, Rat.natCast_mul 2 I.r] at hcast
      exact hcast
    rw [hl, hr]
    have hnat : 8 * I.r * I.a * I.q ≤ 3 * I.D * I.a * I.q := by
      have h8 : 8 * I.r ≤ 3 * I.D := by have := I.hDr; omega
      exact Nat.mul_le_mul_right I.q (Nat.mul_le_mul_right I.a h8)
    exact_mod_cast hnat
  have hm4 : 2 * (I.a : Rat) * ((2 * I.H : Nat) : Rat) ≤ (I.D : Rat) * (I.H : Rat) := by
    have hnat : 2 * I.a * (2 * I.H) ≤ I.D * I.H := by
      have : 4 * I.a ≤ I.D := by omega
      have := Nat.mul_le_mul_right I.H this
      have : 2 * I.a * (2 * I.H) = 4 * I.a * I.H := by
        rw [← Nat.mul_assoc (2 * I.a) 2 I.H, Nat.mul_comm (2 * I.a) 2, ← Nat.mul_assoc 2 2 I.a]
      omega
    have hcast : ((2 * I.a * (2 * I.H) : Nat) : Rat) ≤ ((I.D * I.H : Nat) : Rat) := by exact_mod_cast hnat
    rwa [Rat.natCast_mul (2 * I.a), Rat.natCast_mul 2 I.a, Rat.natCast_mul I.D] at hcast
  have hsum := rat_add_le_add (rat_add_le_add (rat_add_le_add hm1 hm2) hm3) hm4
  rw [← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add] at hsum
  have hcast_sum : ((2 * m + I.U + 2 * I.q + 2 * I.H : Nat) : Rat) =
      ((2 * m : Nat) : Rat) + (I.U : Rat) + ((2 * I.q : Nat) : Rat) + ((2 * I.H : Nat) : Rat) := by
    rw [Rat.natCast_add (2 * m + I.U + 2 * I.q), Rat.natCast_add (2 * m + I.U), Rat.natCast_add]
  rwa [← hcast_sum] at hsum

/-- **Eq. (7)** (`margin_bound`): for any `m ≥ 1` with `k = G + 2 * (m - 1) < a + C` and
`4 * G + 6 * m ≤ 6 * a + 3` (which holds for every pair `1 ≤ m ≤ P`, and for `m = P + 1` when `H > 0`),
putting `X = D - S_k`, we have `2 * X + 2 * m + U + 2 * q + 2 * H ≤ D`. -/
theorem margin_bound (I : MixedInput) (ha : I.a < 2 * I.t) (hPH : 0 < I.P + I.H)
    {m : Nat} (hm_pos : 1 ≤ m) (hk_lt : I.G + 2 * (m - 1) < I.a + I.C)
    (h4G6m : 4 * I.G + 6 * m ≤ 6 * I.a + 3) :
    let X := I.D - I.S ⟨I.G + 2 * (m - 1), hk_lt⟩ ha
    2 * X + 2 * m + I.U + 2 * I.q + 2 * I.H ≤ I.D := by
  intro X
  have hhalf := I.after_guards_ge_half_D ha hPH ⟨I.G + 2 * (m - 1), hk_lt⟩ (by dsimp only; omega)
  have hX_le : 2 * X ≤ I.D := by dsimp only [X]; omega
  let N : Nat := I.G + 2 * m - 1
  let B : Rat := (I.G : Rat) / 3 - (I.U : Rat) / 9 - I.beta * (I.q : Rat) - (I.H : Rat) / 3
  have hNX_le_B : (N : Rat) * ((X : Rat) / ((2 * I.D - X : Nat) : Rat)) ≤ B :=
    I.margin_NX_le_B ha hPH hm_pos hk_lt
  have hstep1 := margin_step1 I.D N X B I.hD_pos hX_le hNX_le_B
  have hNB_le_2a : (N : Rat) + B ≤ 2 * (I.a : Rat) := by
    have hB_le : B ≤ (I.G : Rat) / 3 := by
      dsimp only [B]
      have hbeta_nn : (0 : Rat) ≤ I.beta :=
        Rat.le_trans (rat_div_nonneg Rat.natCast_nonneg (Rat.mul_pos (by decide) (rat_natCast_pos I.hr))) I.beta_bounds.2
      have hrest_nn : (0 : Rat) ≤ (I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3 := by
        have h1 := rat_add_le_add (rat_div_nonneg (Rat.natCast_nonneg (a := I.U)) (by decide : (0 : Rat) < 9))
          (Rat.mul_nonneg hbeta_nn (Rat.natCast_nonneg (a := I.q)))
        have h2 := rat_add_le_add h1 (rat_div_nonneg (Rat.natCast_nonneg (a := I.H)) (by decide : (0 : Rat) < 3))
        rwa [Rat.add_zero, Rat.add_zero] at h2
      have hsub := rat_sub_le_sub_left hrest_nn ((I.G : Rat) / 3)
      rw [Rat.sub_eq_add_neg ((I.G : Rat) / 3) 0, Rat.neg_zero, Rat.add_zero] at hsub
      have heq : (I.G : Rat) / 3 - ((I.U : Rat) / 9 + I.beta * (I.q : Rat) + (I.H : Rat) / 3) =
          (I.G : Rat) / 3 - (I.U : Rat) / 9 - I.beta * (I.q : Rat) - (I.H : Rat) / 3 := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
      rwa [heq] at hsub
    apply Rat.le_trans ((Rat.add_le_add_left (c := (N : Rat))).mpr hB_le)
    apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 3)
    rw [Rat.add_mul, rat_div_mul_cancel (by decide)]
    have hnat : N * 3 + I.G ≤ 2 * I.a * 3 := by dsimp only [N]; omega
    have hcast : ((N * 3 + I.G : Nat) : Rat) ≤ ((2 * I.a * 3 : Nat) : Rat) := by exact_mod_cast hnat
    rwa [Rat.natCast_add, Rat.natCast_mul N 3, Rat.natCast_mul (2 * I.a) 3, Rat.natCast_mul 2 I.a] at hcast
  have hN3B_eq : (N : Rat) - 3 * B =
      ((2 * m - 1 : Nat) : Rat) + (I.U : Rat) / 3 + 3 * I.beta * (I.q : Rat) + (I.H : Rat) := by
    have h3B : 3 * B = (I.G : Rat) - (I.U : Rat) / 3 - 3 * I.beta * (I.q : Rat) - (I.H : Rat) := by
      dsimp only [B]
      rw [rat_mul_sub, rat_mul_sub, rat_mul_sub,
          rat_mul_div_cancel (by decide), rat_mul_div_cancel (by decide),
          ← Rat.mul_assoc 3 I.beta (I.q : Rat)]
      congr 2; congr 1
      rw [rat_mul_div_assoc]
      apply rat_div_eq_of_eq_mul (by decide)
      rw [rat_div_mul_eq (by decide) (by
        rw [Rat.mul_comm (I.U : Rat) 9, rat_mul_right_comm 3 (I.U : Rat) 3]
        apply congrArg (· * (I.U : Rat))
        change ((9 : Nat) : Rat) = ((3 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul])]
    have hN_eq : (N : Rat) = (I.G : Rat) + ((2 * m - 1 : Nat) : Rat) := by
      rw [← Rat.natCast_add]; exact congrArg Nat.cast (by dsimp only [N]; omega)
    rw [h3B, hN_eq]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    calc (I.G : Rat) + ((2 * m - 1 : Nat) : Rat) +
          (-(I.G : Rat) + (I.U : Rat) / 3 + 3 * I.beta * (I.q : Rat) + (I.H : Rat))
        = ((I.G : Rat) + -(I.G : Rat)) +
          (((2 * m - 1 : Nat) : Rat) + (I.U : Rat) / 3 + 3 * I.beta * (I.q : Rat) + (I.H : Rat)) := by ac_rfl
      _ = ((2 * m - 1 : Nat) : Rat) + (I.U : Rat) / 3 + 3 * I.beta * (I.q : Rat) + (I.H : Rat) := by
          rw [Rat.add_neg_cancel, Rat.zero_add]
  have h2a_le := I.margin_2a_le_DN3B hm_pos
  rw [← hN3B_eq] at h2a_le
  have hcomb := Rat.le_trans h2a_le (Rat.le_trans hstep1
    (Rat.mul_le_mul_of_nonneg_right hNB_le_2a Rat.natCast_nonneg))
  have h2a_pos : (0 : Rat) < 2 * (I.a : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos I.a_pos)
  have hle : ((2 * m + I.U + 2 * I.q + 2 * I.H : Nat) : Rat) ≤ ((I.D - 2 * X : Nat) : Rat) := by
    apply rat_le_of_mul_le_mul_right h2a_pos
    rwa [Rat.mul_comm _ (2 * (I.a : Rat)), Rat.mul_comm _ (2 * (I.a : Rat))]
  have hnat : 2 * m + I.U + 2 * I.q + 2 * I.H ≤ I.D - 2 * X := by exact_mod_cast hle
  omega

/-- Eq. (7) specialized to pair `i : Fin P`. -/
theorem pair_margin (I : MixedInput) (ha : I.a < 2 * I.t) (i : Fin I.P) :
    2 * I.A ha i + 2 * (i.val + 1) + I.U + 2 * I.q + 2 * I.H ≤ I.D := by
  have hcnt := I.count_identities ha
  have hPH : 0 < I.P + I.H := by have := i.isLt; omega
  have h4G6m : 4 * I.G + 6 * (i.val + 1) ≤ 6 * I.a + 3 := by
    have hi := i.isLt
    have h4G6P : 4 * I.G + 6 * I.P ≤ 6 * I.a := by
      have h1 : I.G + I.P = 2 * I.a - I.t := hcnt.2.2.2.2.2.1
      have h2 : I.G + 2 * I.P + I.H = I.a + I.C := hcnt.2.2.2.2.1
      have h3 : I.C + I.g = min I.a I.t := hcnt.2.2.2.1
      have h4 : I.H ≤ I.g := hcnt.2.1
      have h5 : I.H = I.t - I.a := rfl
      omega
    omega
  have hm := I.margin_bound ha hPH (m := i.val + 1) (by omega) (by omega) h4G6m
  dsimp only at hm
  have hfin : (⟨I.G + 2 * (i.val + 1 - 1), by omega⟩ : Fin (I.a + I.C)) =
      ⟨I.G + 2 * i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
  dsimp only [A]; rwa [← hfin]

/-- Eq. (7) specialized to the largest crossing deficit `bCross ⟨H - 1, _⟩` when `H > 0`. -/
theorem crossing_margin (I : MixedInput) (ha : I.a < 2 * I.t) (hH : 0 < I.H) :
    2 * I.bCross ha ⟨I.H - 1, by omega⟩ + 2 * (I.P + 1) + I.U + 2 * I.q + 2 * I.H ≤ I.D := by
  have hcnt := I.count_identities ha
  have h4G6m : 4 * I.G + 6 * (I.P + 1) ≤ 6 * I.a + 3 := by
    have h1 : I.G + I.P = 2 * I.a - I.t := hcnt.2.2.2.2.2.1
    have h2 : I.G + 2 * I.P + I.H = I.a + I.C := hcnt.2.2.2.2.1
    have h3 : I.C + I.g = min I.a I.t := hcnt.2.2.2.1
    have h4 : I.H ≤ I.g := hcnt.2.1
    have h5 : I.H = I.t - I.a := rfl
    omega
  have hm := I.margin_bound ha (by omega) (m := I.P + 1) (by omega) (by omega) h4G6m
  have hfin : (⟨I.G + 2 * (I.P + 1 - 1), by omega⟩ : Fin (I.a + I.C)) =
      ⟨I.a + I.C - 1 - (I.H - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
  dsimp only [bCross]; rwa [← hfin]

/-- Crossing offset `x_j = max(g + u + (j + 1), b_j + q + u + (j + 1))` (`j : Fin H`). -/
def crossX (I : MixedInput) (ha : I.a < 2 * I.t) (j : Fin I.H) : Nat :=
  max (I.g + I.u + (j.val + 1)) (I.bCross ha j + I.q + I.u + (j.val + 1))

theorem crossX_strict (I : MixedInput) (ha : I.a < 2 * I.t) (i j : Fin I.H) (hij : i.val < j.val) :
    I.crossX ha i < I.crossX ha j := by
  unfold crossX
  have hb := I.bCross_sorted ha i j (by omega)
  omega

theorem crossX_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (j : Fin I.H) :
    I.crossX ha j ≤ (I.D + I.U) / 2 ∧ I.crossX ha j + I.bCross ha j ≤ I.D := by
  have hH : 0 < I.H := by have := j.isLt; omega
  have hcnt := I.count_identities ha
  have hcm := I.crossing_margin ha hH
  have hb_le : I.bCross ha j ≤ I.bCross ha ⟨I.H - 1, by omega⟩ :=
    I.bCross_sorted ha j ⟨I.H - 1, by omega⟩ (by have := j.isLt; dsimp only; omega)
  have h4a_lt_D : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
  have hu_le_U : I.u ≤ I.U := by unfold U; omega
  unfold crossX
  omega

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
