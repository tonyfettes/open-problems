import Pinwheel.ThreeVisits.MixedPaths.Defs

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Outer prefix bounds (`mixed_paths.md`, Section 1)

Defines `t`, `q`, proves Eq. (1), the outer-cost lower bound Eq. (2),
and the bounds `2 * t < 3 * r` and `t + q < 2 * r`.
-/

namespace MixedInput

/-- Maximum of a `Nat`-valued function on `Fin m` (`0` if `m = 0`). -/
def finMax {m : Nat} (f : Fin m → Nat) : Nat :=
  ((List.finRange m).map f).foldl max 0

private theorem le_foldl_max : ∀ (l : List Nat) (acc : Nat), acc ≤ l.foldl max acc := by
  intro l
  induction l with
  | nil => intro acc; exact Nat.le_refl _
  | cons a as ih =>
    intro acc
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left acc a) (ih (max acc a))

private theorem mem_le_foldl_max : ∀ (l : List Nat) (acc x : Nat), x ∈ l → x ≤ l.foldl max acc := by
  intro l
  induction l with
  | nil => intro acc x hx; cases hx
  | cons a as ih =>
    intro acc x hx
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right acc x) (le_foldl_max as (max acc x))
    · exact ih (max acc a) x hmem

private theorem foldl_max_le : ∀ (l : List Nat) (acc B : Nat),
    acc ≤ B → (∀ x ∈ l, x ≤ B) → l.foldl max acc ≤ B := by
  intro l
  induction l with
  | nil => intro acc B hacc _; exact hacc
  | cons a as ih =>
    intro acc B hacc hall
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hacc, hall a (by simp)⟩
    · intro x hx; exact hall x (by simp [hx])

private theorem foldl_max_eq_or_mem : ∀ (l : List Nat) (acc : Nat),
    l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
  intro l
  induction l with
  | nil => intro acc; exact Or.inl rfl
  | cons a as ih =>
    intro acc
    simp only [List.foldl_cons]
    rcases ih (max acc a) with h | h
    · rw [h]
      by_cases hle : acc ≤ a
      · right; rw [Nat.max_eq_right hle]; simp
      · left; rw [Nat.max_eq_left (by omega)]
    · right; simp [h]

theorem le_finMax {m : Nat} (f : Fin m → Nat) (i : Fin m) : f i ≤ finMax f :=
  mem_le_foldl_max _ 0 (f i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem finMax_le {m : Nat} (f : Fin m → Nat) (B : Nat) (h : ∀ i, f i ≤ B) : finMax f ≤ B := by
  apply foldl_max_le _ 0 B (Nat.zero_le B)
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact h i

theorem finMax_exists {m : Nat} (f : Fin m → Nat) (hpos : 0 < finMax f) :
    ∃ i : Fin m, f i = finMax f := by
  rcases foldl_max_eq_or_mem ((List.finRange m).map f) 0 with h0 | hmem
  · unfold finMax at hpos; omega
  · rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩

/-- `t = max_{0 ≤ j < n} ((j + 1) - (E_j - 3D)_+)`. -/
def t (I : MixedInput) : Nat :=
  finMax (fun j : Fin I.n => (j.val + 1) - (I.E j - 3 * I.D))

theorem t_pos (I : MixedInput) : 1 ≤ I.t := by
  have h0 := le_finMax (fun j : Fin I.n => (j.val + 1) - (I.E j - 3 * I.D)) ⟨0, I.hn_pos⟩
  have hE0 : I.E ⟨0, I.hn_pos⟩ < 2 * I.D := I.hE0_lt_2D
  change 1 - (I.E ⟨0, I.hn_pos⟩ - 3 * I.D) ≤ I.t at h0
  omega

theorem t_le_n (I : MixedInput) : I.t ≤ I.n := by
  apply finMax_le
  intro j; have := j.isLt; omega

/-- `q = max ({0} ∪ {j + 1 - t | E_j ≤ 3D + 3r + (j + 1 - t)})`. -/
def q (I : MixedInput) : Nat :=
  finMax (fun j : Fin I.n =>
    if _ : I.t ≤ j.val ∧ I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0)

theorem t_add_q_le_n (I : MixedInput) : I.t + I.q ≤ I.n := by
  have hq : I.q ≤ I.n - I.t := by
    apply finMax_le
    intro j
    by_cases h : I.t ≤ j.val ∧ I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t)
    · rw [dite_eq_left h]; have := j.isLt; omega
    · rw [dite_eq_right h]; omega
  have ht := I.t_le_n
  omega

/-- Eq. (1), first part: for `j ≥ t` (0-indexed), `E_j ≥ 3D + (j + 1 - t)`. -/
theorem eq1_first (I : MixedInput) (j : Fin I.n) (hj : I.t ≤ j.val) :
    3 * I.D + (j.val + 1 - I.t) ≤ I.E j := by
  have h := le_finMax (fun k : Fin I.n => (k.val + 1) - (I.E k - 3 * I.D)) j
  change (j.val + 1) - (I.E j - 3 * I.D) ≤ I.t at h
  omega

/-- Eq. (1), second part: for `j ≥ t + q` (0-indexed), `E_j > 3D + 3r + (j + 1 - t)`. -/
theorem eq1_second (I : MixedInput) (j : Fin I.n) (hj : I.t + I.q ≤ j.val) :
    3 * I.D + 3 * I.r + (j.val + 1 - I.t) < I.E j := by
  apply Classical.byContradiction
  intro hle
  have h1 : I.t ≤ j.val ∧ I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) := by omega
  have h2 := le_finMax (fun k : Fin I.n =>
    if _ : I.t ≤ k.val ∧ I.E k ≤ 3 * I.D + 3 * I.r + (k.val + 1 - I.t) then k.val + 1 - I.t else 0) j
  change (if _ : I.t ≤ j.val ∧ I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0) ≤ I.q at h2
  rw [dite_eq_left h1] at h2
  omega

/-- Maximizing index `t + v` for `t`: `v ≤ q`, `t + v ≤ n`, and `E_{t+v-1} ≤ 3D + v`. -/
theorem exists_v_witness (I : MixedInput) :
    ∃ v : Nat, v ≤ I.q ∧ I.t + v ≤ I.n ∧
      ∃ h : I.t + v - 1 < I.n, I.E ⟨I.t + v - 1, h⟩ ≤ 3 * I.D + v := by
  have htpos := I.t_pos
  rcases finMax_exists (fun j : Fin I.n => (j.val + 1) - (I.E j - 3 * I.D))
    (show 0 < I.t by omega) with ⟨j0, hj0⟩
  change (j0.val + 1) - (I.E j0 - 3 * I.D) = I.t at hj0
  have hj0_lt := j0.isLt
  let v := j0.val + 1 - I.t
  have htv_eq : I.t + v - 1 = j0.val := by dsimp only [v]; omega
  have hE_le : I.E j0 ≤ 3 * I.D + v := by dsimp only [v]; omega
  have hv_le_q : v ≤ I.q := by
    by_cases hv0 : v = 0
    · omega
    · have hcond : I.t ≤ j0.val ∧ I.E j0 ≤ 3 * I.D + 3 * I.r + (j0.val + 1 - I.t) := by dsimp only [v] at *; omega
      have hq := le_finMax (fun k : Fin I.n =>
        if _ : I.t ≤ k.val ∧ I.E k ≤ 3 * I.D + 3 * I.r + (k.val + 1 - I.t) then k.val + 1 - I.t else 0) j0
      change (if _ : _ then _ else _) ≤ I.q at hq
      rw [dite_eq_left hcond] at hq
      dsimp only [v]; omega
  refine ⟨v, hv_le_q, by dsimp only [v]; omega, by dsimp only [v]; omega, ?_⟩
  have hfin : (⟨I.t + v - 1, by dsimp only [v]; omega⟩ : Fin I.n) = j0 := Fin.ext htv_eq
  rw [hfin]; exact hE_le

/-- When `q > 0`, `E_{t+q-1} ≤ 3D + 3r + q`. -/
theorem E_q_le (I : MixedInput) (hq : 0 < I.q) :
    I.E ⟨I.t + I.q - 1, by have := I.t_pos; have := I.t_add_q_le_n; omega⟩ ≤
      3 * I.D + 3 * I.r + I.q := by
  rcases finMax_exists (fun j : Fin I.n =>
    if _ : I.t ≤ j.val ∧ I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0) hq with ⟨j0, hj0⟩
  change (if _ : I.t ≤ j0.val ∧ I.E j0 ≤ 3 * I.D + 3 * I.r + (j0.val + 1 - I.t) then j0.val + 1 - I.t else 0) = I.q at hj0
  by_cases hc : I.t ≤ j0.val ∧ I.E j0 ≤ 3 * I.D + 3 * I.r + (j0.val + 1 - I.t)
  · rw [dite_eq_left hc] at hj0
    have hfin : (⟨I.t + I.q - 1, by have := I.t_pos; have := I.t_add_q_le_n; omega⟩ : Fin I.n) = j0 :=
      Fin.ext (by dsimp only; omega)
    rw [hfin]; omega
  · rw [dite_eq_right hc] at hj0; omega

/-- Helper for Eq. (2): `(2t)/3 + v/2 ≤ (t + v) * (2D / (3D + v))` when `4t + 3v ≤ 3D`. -/
private theorem eq2_tv_core (D t v : Nat) (hD : 0 < D) (h4tv : 4 * t + 3 * v ≤ 3 * D) :
    (2 * (t : Rat)) / 3 + (v : Rat) / 2 ≤
      ((t + v : Nat) : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) := by
  have h3Dv_pos : (0 : Rat) < ((3 * D + v : Nat) : Rat) := rat_natCast_pos (by omega)
  have h6pos : (0 : Rat) < 6 * ((3 * D + v : Nat) : Rat) := Rat.mul_pos (by decide) h3Dv_pos
  apply rat_le_of_mul_le_mul_right h6pos
  have hlhs : ((2 * (t : Rat)) / 3 + (v : Rat) / 2) * (6 * ((3 * D + v : Nat) : Rat)) =
      (((4 * t + 3 * v) * (3 * D + v) : Nat) : Rat) := by
    have h2t6 : (2 * (t : Rat)) / 3 * 6 = 4 * (t : Rat) :=
      rat_div_mul_eq (by decide) (by
        rw [rat_mul_right_comm 2 (t : Rat) 6, rat_mul_right_comm 4 (t : Rat) 3]
        exact congrArg (· * (t : Rat)) (by
          change ((2 : Nat) : Rat) * ((6 : Nat) : Rat) = ((4 : Nat) : Rat) * ((3 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]))
    have hv6 : (v : Rat) / 2 * 6 = 3 * (v : Rat) :=
      rat_div_mul_eq (by decide) (by
        rw [Rat.mul_comm (v : Rat) 6, rat_mul_right_comm 3 (v : Rat) 2]
        exact congrArg (· * (v : Rat)) (by
          change ((6 : Nat) : Rat) = ((3 : Nat) : Rat) * ((2 : Nat) : Rat)
          rw [← Rat.natCast_mul]))
    rw [Rat.add_mul, ← Rat.mul_assoc, ← Rat.mul_assoc, h2t6, hv6,
        ← Rat.add_mul, Rat.natCast_mul (4 * t + 3 * v), Rat.natCast_add (4 * t),
        Rat.natCast_mul 4 t, Rat.natCast_mul 3 v]
    rfl
  have hrhs : (((t + v : Nat) : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat))) *
      (6 * ((3 * D + v : Nat) : Rat)) = ((12 * D * (t + v) : Nat) : Rat) := by
    have hne : ((3 * D + v : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos h3Dv_pos
    have h12 : (6 : Rat) * 2 = ((12 : Nat) : Rat) := by
      change ((6 : Nat) : Rat) * ((2 : Nat) : Rat) = ((12 : Nat) : Rat); rw [← Rat.natCast_mul]
    calc (((t + v : Nat) : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat))) *
          (6 * ((3 * D + v : Nat) : Rat))
        = ((t + v : Nat) : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat) *
          ((3 * D + v : Nat) : Rat) * 6) := by
          rw [Rat.mul_assoc ((t + v : Nat) : Rat), Rat.mul_comm (6 : Rat), ← Rat.mul_assoc _ ((3 * D + v : Nat) : Rat)]
      _ = ((t + v : Nat) : Rat) * ((2 * (D : Rat)) * 6) := by rw [rat_div_mul_cancel hne]
      _ = (6 * 2 * (D : Rat)) * ((t + v : Nat) : Rat) := by
          rw [Rat.mul_comm ((t + v : Nat) : Rat), Rat.mul_comm (2 * (D : Rat)) 6, ← Rat.mul_assoc]
      _ = ((12 * D * (t + v) : Nat) : Rat) := by
          rw [h12, Rat.natCast_mul (12 * D), Rat.natCast_mul 12 D]
  rw [hlhs, hrhs]
  have hnat : (4 * t + 3 * v) * (3 * D + v) ≤ 12 * D * (t + v) := by
    have hmul_v : (4 * t + 3 * v) * v ≤ 3 * D * v := Nat.mul_le_mul_right v h4tv
    have hexp1 : (4 * t + 3 * v) * (3 * D + v) = 12 * D * t + 9 * D * v + (4 * t + 3 * v) * v := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      have : 4 * t * (3 * D) = 12 * D * t := by
        rw [Nat.mul_assoc, Nat.mul_comm t (3 * D), ← Nat.mul_assoc, Nat.mul_assoc 4 3 D]
      have : 3 * v * (3 * D) = 9 * D * v := by
        rw [Nat.mul_assoc, Nat.mul_comm v (3 * D), ← Nat.mul_assoc, Nat.mul_assoc 3 3 D]
      omega
    have hexp2 : 12 * D * (t + v) = 12 * D * t + 9 * D * v + 3 * D * v := by
      rw [Nat.mul_add]
      have h12v : 12 * D * v = 9 * D * v + 3 * D * v := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    omega
  exact_mod_cast hnat

/-- Eq. (2): for any subset `J : Fin I.t → Bool`,
`∑_{j < n} 2D / E_j ≥ 2t/3 + q/2 + ∑_{j < t, J j} (2D / E_j - 2/3)`. -/
theorem eq2 (I : MixedInput) (J : Fin I.t → Bool) :
    (2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2 +
      finSum (fun j : Fin I.t =>
        if J j then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
        else 0) ≤
    finSum (fun j : Fin I.n => (2 * (I.D : Rat)) / (I.E j : Rat)) := by
  rcases I.exists_v_witness with ⟨v, hvq, htvn, htv_lt, hEv⟩
  have hDpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have h2Dnn : (0 : Rat) ≤ 2 * (I.D : Rat) := Rat.mul_nonneg (by decide) (Rat.le_of_lt hDpos)
  have htv_le_tq : I.t + v ≤ I.t + I.q := by omega
  have htq_le_n : I.t + I.q ≤ I.n := I.t_add_q_le_n
  rw [finSum_split htq_le_n, finSum_split htv_le_tq]
  have htail_nn : 0 ≤ finSum (fun i : Fin (I.n - (I.t + I.q)) =>
      (2 * (I.D : Rat)) / (I.E ⟨I.t + I.q + i.val, by omega⟩ : Rat)) :=
    finSum_nonneg (fun i => rat_div_nonneg h2Dnn (rat_natCast_pos (I.hd_pos _)))
  -- Bound the `q - v` block by `(q - v) / 2`.
  have hqv_bound : ((I.q - v : Nat) : Rat) / 2 ≤
      finSum (fun i : Fin (I.t + I.q - (I.t + v)) =>
        (2 * (I.D : Rat)) / (I.E ⟨I.t + v + i.val, by omega⟩ : Rat)) := by
    have hconst : ((I.q - v : Nat) : Rat) / 2 =
        finSum (fun _ : Fin (I.t + I.q - (I.t + v)) => (1 : Rat) / 2) := by
      rw [finSum_const, rat_mul_div_assoc, Rat.mul_one]
      congr 1; exact congrArg Nat.cast (by omega)
    rw [hconst]
    apply finSum_le
    intro i
    have hq_pos : 0 < I.q := by have := i.isLt; omega
    have hEj_le : I.E ⟨I.t + v + i.val, by omega⟩ ≤ 3 * I.D + 3 * I.r + I.q :=
      Nat.le_trans (I.hE_sorted _ ⟨I.t + I.q - 1, by have := I.t_pos; omega⟩ (by dsimp only; omega))
        (I.E_q_le hq_pos)
    have hEj_lt_4D : I.E ⟨I.t + v + i.val, by omega⟩ ≤ 4 * I.D := by
      have := I.hDr; have := I.hn_hi; have := I.t_add_q_le_n; omega
    have hdiv : (2 * (I.D : Rat)) / ((4 * I.D : Nat) : Rat) ≤
        (2 * (I.D : Rat)) / (I.E ⟨I.t + v + i.val, by omega⟩ : Rat) :=
      rat_div_le_div_of_le_right h2Dnn (rat_natCast_pos (I.hd_pos _)) (by exact_mod_cast hEj_lt_4D)
    have hhalf : (1 : Rat) / 2 = (2 * (I.D : Rat)) / ((4 * I.D : Nat) : Rat) := by
      rw [Rat.natCast_mul]
      symm; apply rat_div_eq_of_eq_mul (rat_ne_zero_of_pos (Rat.mul_pos (by decide) hDpos))
      rw [← Rat.mul_assoc]
      have h12 : (1 : Rat) / 2 * ((4 : Nat) : Rat) = 2 :=
        rat_div_mul_eq (by decide) (by
          change ((1 : Nat) : Rat) * ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
          rw [← Rat.natCast_mul, ← Rat.natCast_mul])
      rw [h12]
    rw [hhalf]; exact hdiv
  -- Bound the `t + v` block using `c = 2D / (3D + v) ≤ 2/3` and `eq2_tv_core`.
  let c : Rat := (2 * (I.D : Rat)) / ((3 * I.D + v : Nat) : Rat)
  have hc_le_two_thirds : c ≤ (2 : Rat) / 3 := by
    have h3D_le : ((3 * I.D : Nat) : Rat) ≤ ((3 * I.D + v : Nat) : Rat) := by
      exact_mod_cast (by omega : 3 * I.D ≤ 3 * I.D + v)
    have h1 : c ≤ (2 * (I.D : Rat)) / ((3 * I.D : Nat) : Rat) :=
      rat_div_le_div_of_le_right h2Dnn (rat_natCast_pos (by have := I.hD_pos; omega)) h3D_le
    have h2 : (2 * (I.D : Rat)) / ((3 * I.D : Nat) : Rat) = (2 : Rat) / 3 := by
      rw [Rat.natCast_mul]
      apply rat_div_eq_of_eq_mul (rat_ne_zero_of_pos (Rat.mul_pos (by decide) hDpos))
      rw [← Rat.mul_assoc]
      have h23 : (2 : Rat) / 3 * ((3 : Nat) : Rat) = 2 :=
        rat_div_mul_eq (by decide) (by
          change ((2 : Nat) : Rat) * ((3 : Nat) : Rat) = ((2 : Nat) : Rat) * ((3 : Nat) : Rat); rfl)
      rw [h23]
    rwa [h2] at h1
  have hpt : ((I.t + v : Nat) : Rat) * c +
      finSum (fun j : Fin I.t =>
        if J j then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
        else 0) ≤
      finSum (fun i : Fin (I.t + v) => (2 * (I.D : Rat)) / (I.E ⟨i.val, by omega⟩ : Rat)) := by
    rw [finSum_split (by omega : I.t ≤ I.t + v)]
    have h1 : ((I.t : Rat) * c +
        finSum (fun j : Fin I.t =>
          if J j then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
          else 0)) ≤
        finSum (fun j : Fin I.t => (2 * (I.D : Rat)) / (I.E ⟨j.val, by omega⟩ : Rat)) := by
      rw [← finSum_const I.t c, ← finSum_add]
      apply finSum_le
      intro j
      cases hJ : J j with
      | true =>
        simp only [↓reduceIte]
        have hsub : c + ((2 * (I.D : Rat)) / (I.E ⟨j.val, by omega⟩ : Rat) - (2 : Rat) / 3) ≤
            (2 : Rat) / 3 + ((2 * (I.D : Rat)) / (I.E ⟨j.val, by omega⟩ : Rat) - (2 : Rat) / 3) :=
          Rat.add_le_add_right.mpr hc_le_two_thirds
        have hsimp : (2 : Rat) / 3 + ((2 * (I.D : Rat)) / (I.E ⟨j.val, by omega⟩ : Rat) - (2 : Rat) / 3) =
            (2 * (I.D : Rat)) / (I.E ⟨j.val, by omega⟩ : Rat) := by
          rw [Rat.sub_eq_add_neg, Rat.add_comm ((2 * (I.D : Rat)) / _), ← Rat.add_assoc,
              Rat.add_neg_cancel, Rat.zero_add]
        rwa [hsimp] at hsub
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
        have hEj : I.E ⟨j.val, by omega⟩ ≤ 3 * I.D + v :=
          Nat.le_trans (I.hE_sorted _ ⟨I.t + v - 1, htv_lt⟩ (by dsimp only; omega)) hEv
        exact rat_div_le_div_of_le_right h2Dnn
          (rat_natCast_pos (I.hd_pos ⟨I.r + j.val, by omega⟩)) (by exact_mod_cast hEj)
    have h2 : (v : Rat) * c ≤
        finSum (fun i : Fin (I.t + v - I.t) => (2 * (I.D : Rat)) / (I.E ⟨I.t + i.val, by omega⟩ : Rat)) := by
      have hvc : (v : Rat) * c = finSum (fun _ : Fin (I.t + v - I.t) => c) := by
        rw [finSum_const]; congr 1; exact congrArg Nat.cast (by omega)
      rw [hvc]
      apply finSum_le
      intro i
      have hEj : I.E ⟨I.t + i.val, by omega⟩ ≤ 3 * I.D + v :=
        Nat.le_trans (I.hE_sorted _ ⟨I.t + v - 1, htv_lt⟩ (by dsimp only; omega)) hEv
      exact rat_div_le_div_of_le_right h2Dnn
        (rat_natCast_pos (I.hd_pos ⟨I.r + (I.t + i.val), by omega⟩)) (by exact_mod_cast hEj)
    have hsum_tv : ((I.t + v : Nat) : Rat) * c = (I.t : Rat) * c + (v : Rat) * c := by
      rw [Rat.natCast_add, Rat.add_mul]
    rw [hsum_tv, Rat.add_assoc, Rat.add_comm ((v : Rat) * c), ← Rat.add_assoc]
    exact rat_add_le_add h1 h2
  have htv_bound := Rat.le_trans
    (Rat.add_le_add_right.mpr (eq2_tv_core I.D I.t v I.hD_pos (by have := I.hDr; have := I.hn_hi; omega))) hpt
  have hq_split : (I.q : Rat) / 2 = (v : Rat) / 2 + ((I.q - v : Nat) : Rat) / 2 := by
    rw [← rat_add_div, ← Rat.natCast_add, Nat.add_sub_of_le hvq]
  have hcomb : (2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2 +
      finSum (fun j : Fin I.t =>
        if J j then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
        else 0) ≤
      finSum (fun i : Fin (I.t + v) => (2 * (I.D : Rat)) / (I.E ⟨i.val, by omega⟩ : Rat)) +
      finSum (fun i : Fin (I.t + I.q - (I.t + v)) => (2 * (I.D : Rat)) / (I.E ⟨I.t + v + i.val, by omega⟩ : Rat)) := by
    rw [hq_split]
    have hrearr : (2 * (I.t : Rat)) / 3 + ((v : Rat) / 2 + ((I.q - v : Nat) : Rat) / 2) +
        finSum (fun j : Fin I.t =>
          if J j then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
          else 0) =
        ((2 * (I.t : Rat)) / 3 + (v : Rat) / 2 +
          finSum (fun j : Fin I.t =>
            if J j then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
            else 0)) + ((I.q - v : Nat) : Rat) / 2 := by ac_rfl
    rw [hrearr]
    exact rat_add_le_add htv_bound hqv_bound
  have hadd0 := (Rat.add_le_add_left (c :=
      finSum (fun i : Fin (I.t + v) => (2 * (I.D : Rat)) / (I.E ⟨i.val, by omega⟩ : Rat)) +
      finSum (fun i : Fin (I.t + I.q - (I.t + v)) => (2 * (I.D : Rat)) / (I.E ⟨I.t + v + i.val, by omega⟩ : Rat)))).mpr htail_nn
  rw [Rat.add_zero] at hadd0
  exact Rat.le_trans hcomb hadd0

/-- Every middle task costs strictly more than `1` in `2D`-units. -/
theorem mid_cost_gt_one (I : MixedInput) (i : Fin I.r) :
    (1 : Rat) < (2 * (I.D : Rat)) / (I.dVal ⟨i.val, by omega⟩ : Rat) := by
  have hle : I.dVal ⟨i.val, by omega⟩ < 2 * I.D :=
    Nat.lt_of_le_of_lt (I.hd_sorted ⟨i.val, by omega⟩ ⟨I.r, by have := I.hn_pos; omega⟩ (by dsimp only; omega)) I.hE0_lt_2D
  have hpos : (0 : Rat) < (I.dVal ⟨i.val, by omega⟩ : Rat) := rat_natCast_pos (I.hd_pos _)
  rw [rat_lt_div_iff hpos, Rat.one_mul]
  have hcast : ((I.dVal ⟨i.val, by omega⟩ : Nat) : Rat) < ((2 * I.D : Nat) : Rat) := by exact_mod_cast hle
  rwa [Rat.natCast_mul] at hcast

/-- `eq2` specialized to `J = empty`: `2t/3 + q/2 ≤ ∑_{j < n} 2D / E_j`. -/
theorem eq2_empty (I : MixedInput) :
    (2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2 ≤
      finSum (fun j : Fin I.n => (2 * (I.D : Rat)) / (I.E j : Rat)) := by
  have hout := I.eq2 (fun _ => false)
  have hJ0 : finSum (fun j : Fin I.t =>
      if (false : Bool) then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
      else 0) = 0 := by
    have : (fun j : Fin I.t =>
        if (false : Bool) then (2 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat) - (2 : Rat) / 3
        else 0) = (fun _ => (0 : Rat)) := by funext j; rfl
    rw [this, finSum_const, Rat.mul_zero]
  rwa [hJ0, Rat.add_zero] at hout

/-- `2t < 3r` and `t + q < 2r` (end of Section 1). -/
theorem two_t_lt_three_r_and_t_add_q_lt_two_r (I : MixedInput) :
    2 * I.t < 3 * I.r ∧ I.t + I.q < 2 * I.r := by
  have hbudget := I.hbudget
  rw [finSum_split (by omega : I.r ≤ I.r + I.n)] at hbudget
  have hmid_gt : (I.r : Rat) < finSum (fun i : Fin I.r => (2 * (I.D : Rat)) / (I.dVal ⟨i.val, by omega⟩ : Rat)) := by
    have hr_const : (I.r : Rat) = finSum (fun _ : Fin I.r => (1 : Rat)) := by
      rw [finSum_const, Rat.mul_one]
    rw [hr_const, finSum_split (by have := I.hr; omega : 1 ≤ I.r),
        finSum_split (by have := I.hr; omega : 1 ≤ I.r)]
    apply rat_add_lt_add_of_lt_of_le
    · rw [finSum_succ, finSum_zero, Rat.add_zero, finSum_succ, finSum_zero, Rat.add_zero]
      exact I.mid_cost_gt_one ⟨0, I.hr⟩
    · apply finSum_le
      intro i; exact Rat.le_of_lt (I.mid_cost_gt_one ⟨1 + i.val, by omega⟩)
  have hout_eq : finSum (fun i : Fin (I.r + I.n - I.r) =>
      (2 * (I.D : Rat)) / (I.dVal ⟨I.r + i.val, by omega⟩ : Rat)) =
      finSum (fun j : Fin I.n => (2 * (I.D : Rat)) / (I.E j : Rat)) :=
    finSum_congr_len (by omega) (fun i => rfl)
  rw [hout_eq] at hbudget
  have hlt : (I.r : Rat) + ((2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2) < 2 * (I.r : Rat) :=
    rat_lt_of_lt_of_le (rat_add_lt_add_of_lt_of_le hmid_gt I.eq2_empty) hbudget
  rw [rat_two_mul (I.r : Rat)] at hlt
  have hlt' : (2 * (I.t : Rat)) / 3 + (I.q : Rat) / 2 < (I.r : Rat) :=
    (Rat.add_lt_add_left (c := (I.r : Rat))).mp hlt
  have hmul6 := Rat.mul_lt_mul_of_pos_right hlt' (by decide : (0 : Rat) < 6)
  have h2t6 : (2 * (I.t : Rat)) / 3 * 6 = 4 * (I.t : Rat) :=
    rat_div_mul_eq (by decide) (by
      rw [rat_mul_right_comm 2 (I.t : Rat) 6, rat_mul_right_comm 4 (I.t : Rat) 3]
      exact congrArg (· * (I.t : Rat)) (by
        change ((2 : Nat) : Rat) * ((6 : Nat) : Rat) = ((4 : Nat) : Rat) * ((3 : Nat) : Rat)
        rw [← Rat.natCast_mul, ← Rat.natCast_mul]))
  have hq6 : (I.q : Rat) / 2 * 6 = 3 * (I.q : Rat) :=
    rat_div_mul_eq (by decide) (by
      rw [Rat.mul_comm (I.q : Rat) 6, rat_mul_right_comm 3 (I.q : Rat) 2]
      exact congrArg (· * (I.q : Rat)) (by
        change ((6 : Nat) : Rat) = ((3 : Nat) : Rat) * ((2 : Nat) : Rat)
        rw [← Rat.natCast_mul]))
  rw [Rat.add_mul, h2t6, hq6] at hmul6
  have hnat : 4 * I.t + 3 * I.q < 6 * I.r := by
    have hcast : ((4 * I.t + 3 * I.q : Nat) : Rat) < ((6 * I.r : Nat) : Rat) := by
      rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.mul_comm ((6 : Nat) : Rat)]
      exact hmul6
    exact_mod_cast hcast
  omega

theorem two_t_lt_three_r (I : MixedInput) : 2 * I.t < 3 * I.r :=
  I.two_t_lt_three_r_and_t_add_q_lt_two_r.1

theorem t_add_q_lt_two_r (I : MixedInput) : I.t + I.q < 2 * I.r :=
  I.two_t_lt_three_r_and_t_add_q_lt_two_r.2

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
