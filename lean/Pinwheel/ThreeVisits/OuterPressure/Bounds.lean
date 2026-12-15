import Pinwheel.ThreeVisits.OuterPressure.Defs

namespace Pinwheel.ThreeVisits.OuterPressure

/-!
# Analytical bounds for `outer_pressure.md` (Sections 1, 2, 4, 5)

Zero-search, deterministic proofs (clearing denominators to `Nat` + `omega`).
- Section 1: `t`, `q`, equation `(1)`, equation `(2)` (`W ≥ t + 3q / 4`), and `t + q < 3r`.
- Section 2: Active suffix size `a₀`, witness `(4)`, and `h₀ ≤ a₀`.
-/

/-- Reduced core input after peeling (`2k < 9r`), checking `k > r`, and padding with
dummy outer tasks so `r < n < 7r / 2`. -/
structure CoreInput where
  D : Nat
  r : Nat
  n : Nat
  nReal : Nat
  hr : 0 < r
  hDr : 7 * r ≤ D
  hn_lo : r < n
  hn_hi : 2 * n < 7 * r
  hnReal : nReal ≤ n
  s : Fin r → Nat
  E : Fin n → Nat
  hs_sorted : ∀ i j : Fin r, i.val ≤ j.val → s i ≤ s j
  hE_sorted : ∀ i j : Fin n, i.val ≤ j.val → E i ≤ E j
  hmid_le_E : ∀ (i : Fin r) (j : Fin n), D + s i ≤ E j
  hE_ge_2D : ∀ j : Fin n, 2 * D ≤ E j
  hdummy : ∀ j : Fin n, nReal ≤ j.val → 3 * D + 3 * r + n < E j
  hbudget : finSum (fun j : Fin nReal => (3 * (D : Rat)) / (E ⟨j.val, by omega⟩ : Rat)) ≤
            finSum (fun i : Fin r => weight D (s i))

namespace CoreInput

variable (I : CoreInput)

theorem hD_pos : 0 < I.D := by have := I.hr; have := I.hDr; omega

/-- Total middle weight `W = ∑_{i=0}^{r-1} F(s_i)`. -/
def W : Rat := finSum (fun i : Fin I.r => weight I.D (I.s i))

/-- Number of outer firsts needed through day `3D`:
`t = max(0, max_{1 ≤ j ≤ n} (j - (E_j - 3D)_+))`. -/
def t : Nat :=
  ((List.finRange I.n).map (fun j => (j.val + 1) - (I.E j - 3 * I.D))).foldl max 0

/-- Tail cutoff `q = max {j - t : E_j ≤ 3D + 3r + j - t}` (0 if empty). -/
def q : Nat :=
  ((List.finRange I.n).map (fun j =>
    if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0)).foldl max 0

/-! ## Helper lemmas for `foldl max` and `finSum` splitting -/

theorem foldl_max_ge_init (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init x) (ih (max init x))

theorem foldl_max_ge_mem (l : List Nat) (init : Nat) {x : Nat} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init as (max init x))
    · exact ih (max init a) hx

theorem foldl_max_eq_init_or_mem (l : List Nat) (init : Nat) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases ih (max init a) with h | h
    · rw [h]
      by_cases hle : init ≤ a
      · right; simp [Nat.max_eq_right hle]
      · left; exact Nat.max_eq_left (by omega)
    · exact Or.inr (List.mem_cons_of_mem a h)

/-- Reindex a `finSum` along an equality of sizes `m₁ = m₂`. -/
theorem finSum_congr_size {m₁ m₂ : Nat} (heq : m₁ = m₂) (f : Fin m₁ → Rat) (g : Fin m₂ → Rat)
    (hfg : ∀ (i : Nat) (h1 : i < m₁) (h2 : i < m₂), f ⟨i, h1⟩ = g ⟨i, h2⟩) :
    finSum f = finSum g := by
  subst heq
  congr 1; funext i; exact hfg i.val i.isLt i.isLt

/-- Split `finSum` at `k ≤ m` into the prefix `0..k-1` and suffix `k..m-1`. -/
theorem finSum_split {m k : Nat} (hk : k ≤ m) (f : Fin m → Rat) :
    finSum f =
      finSum (fun i : Fin k => f ⟨i.val, by omega⟩) +
      finSum (fun i : Fin (m - k) => f ⟨k + i.val, by omega⟩) := by
  induction k generalizing m with
  | zero =>
    simp only [finSum_zero, Nat.sub_zero, Nat.zero_add, Rat.zero_add]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [finSum_succ, finSum_succ]
      have hrec := ih (by omega : k ≤ m) (fun i : Fin m => f i.succ)
      have htail : finSum (fun i : Fin (m + 1 - (k + 1)) => f ⟨k + 1 + i.val, by omega⟩) =
          finSum (fun i : Fin (m - k) => f (Fin.succ ⟨k + i.val, by omega⟩)) :=
        finSum_congr_size (by omega) _ _ (fun i h1 h2 => by congr 1; apply Fin.ext; dsimp; omega)
      rw [htail, hrec, Rat.add_assoc]; rfl

/-- Lower bound on `finSum` when all terms are nonnegative: can restrict to prefix `k ≤ m`. -/
theorem finSum_ge_prefix {m k : Nat} (hk : k ≤ m) {f : Fin m → Rat}
    (hnn : ∀ i, 0 ≤ f i) :
    finSum (fun i : Fin k => f ⟨i.val, by omega⟩) ≤ finSum f := by
  rw [finSum_split hk f]
  have hsuf : 0 ≤ finSum (fun i : Fin (m - k) => f ⟨k + i.val, by omega⟩) := by
    have h0 : (0 : Rat) = finSum (fun _ : Fin (m - k) => (0 : Rat)) := by
      rw [finSum_const, Rat.mul_zero]
    rw [h0]
    exact finSum_le (fun i => hnn _)
  have h := (Rat.add_le_add_left (c := finSum (fun i : Fin k => f ⟨i.val, by omega⟩))).mpr hsuf
  rwa [Rat.add_zero] at h

/-! ## Section 1: Outer bounds `(1)` and `(2)` -/

theorem t_le_n : I.t ≤ I.n := by
  unfold t
  rcases foldl_max_eq_init_or_mem _ 0 with h | h
  · rw [h]; exact Nat.zero_le _
  · rcases List.mem_map.mp h with ⟨j, _, hval⟩
    have := j.isLt; omega

theorem exists_t_witness (ht : 0 < I.t) :
    ∃ (v : Nat) (_htv : I.t + v ≤ I.nReal), v ≤ I.q ∧
      I.E ⟨I.t + v - 1, by have := I.hnReal; omega⟩ ≤ 3 * I.D + v := by
  rcases foldl_max_eq_init_or_mem
      ((List.finRange I.n).map (fun j => (j.val + 1) - (I.E j - 3 * I.D))) 0 with h | h
  · change I.t = 0 at h; omega
  · rcases List.mem_map.mp h with ⟨j, _, hj⟩
    change (j.val + 1) - (I.E j - 3 * I.D) = I.t at hj
    have htv_eq : I.t ≤ j.val + 1 := by omega
    let v := j.val + 1 - I.t
    have hEj : I.E j ≤ 3 * I.D + v := by omega
    have hj_real : j.val < I.nReal := by
      apply Classical.byContradiction
      intro hge
      have hdum := I.hdummy j (by omega)
      omega
    have hv_le_q : v ≤ I.q := by
      unfold q
      have hmem : (if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0) ∈
          (List.finRange I.n).map (fun j =>
            if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0) :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hge := foldl_max_ge_mem _ 0 hmem
      have hcond : I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) := by omega
      simp only [hcond, ↓reduceIte] at hge
      exact hge
    have htv_real : I.t + v ≤ I.nReal := by omega
    have htv_n : I.t + v - 1 < I.n := by have := I.hnReal; omega
    have hidx : (⟨I.t + v - 1, htv_n⟩ : Fin I.n) = j := by
      apply Fin.ext; dsimp only [v]; omega
    exact ⟨v, htv_real, hv_le_q, hidx ▸ hEj⟩

theorem t_add_q_le_nReal (ht : 0 < I.t) : I.t + I.q ≤ I.nReal := by
  rcases I.exists_t_witness ht with ⟨v, htv, hvq, _⟩
  by_cases hq0 : I.q = 0
  · omega
  · rcases foldl_max_eq_init_or_mem
        ((List.finRange I.n).map (fun j =>
          if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0)) 0 with h | h
    · change I.q = 0 at h; omega
    · rcases List.mem_map.mp h with ⟨j, _, hj⟩
      change (if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0) = I.q at hj
      split at hj
      · rename_i hcond
        have hj_real : j.val < I.nReal := by
          apply Classical.byContradiction
          intro hge
          have hdum := I.hdummy j (by omega)
          omega
        omega
      · omega

/-- Equation `(1)`, part 1: `E_j ≥ 3D + j - t` for `j > t` (0-indexed: `t ≤ j.val`). -/
theorem eq1_first (j : Fin I.n) (hj : I.t ≤ j.val) :
    3 * I.D + (j.val + 1 - I.t) ≤ I.E j := by
  have hmem : (j.val + 1) - (I.E j - 3 * I.D) ∈
      (List.finRange I.n).map (fun j => (j.val + 1) - (I.E j - 3 * I.D)) :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hle : (j.val + 1) - (I.E j - 3 * I.D) ≤ I.t := foldl_max_ge_mem _ 0 hmem
  omega

/-- Equation `(1)`, part 2: `E_j > 3D + 3r + j - t` for `j > t + q` (0-indexed: `t + q ≤ j.val`). -/
theorem eq1_second (j : Fin I.n) (hj : I.t + I.q ≤ j.val) :
    3 * I.D + 3 * I.r + (j.val + 1 - I.t) < I.E j := by
  apply Classical.byContradiction
  intro hle
  have hmem : (if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0) ∈
      (List.finRange I.n).map (fun j =>
        if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0) :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hge : (if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0) ≤ I.q :=
    foldl_max_ge_mem _ 0 hmem
  have hcond : I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) := by omega
  simp only [hcond, ↓reduceIte] at hge
  omega

/-- General outer-cost lower bound with an improved prefix `0 .. k - 1` (`k ≤ t`) where each
term has `3D / E_j ≥ 1 + δ`. Recovers `(2)` when `k = 0`, `(8)` when `k = j₀`,
and the Section 5 lower bound when `k = a + j`. -/
theorem weight_sum_lower_bound (ht : 0 < I.t) {k : Nat} (hk : k ≤ I.t) (δ : Rat)
    (hprefix : ∀ j : Fin k, 1 + δ ≤ (3 * (I.D : Rat)) / (I.E ⟨j.val, by have := I.t_le_n; omega⟩ : Rat)) :
    (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (k : Rat) * δ ≤ I.W := by
  rcases I.exists_t_witness ht with ⟨v, htv_real, hvq, hEv⟩
  have hnR : I.nReal ≤ I.n := I.hnReal
  have htq_real : I.t + I.q ≤ I.nReal := I.t_add_q_le_nReal ht
  have hD_pos : 0 < I.D := I.hD_pos
  have h3D_nn : (0 : Rat) ≤ 3 * (I.D : Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  let f : Fin I.nReal → Rat := fun j => (3 * (I.D : Rat)) / (I.E ⟨j.val, by omega⟩ : Rat)
  have hf_nn : ∀ j : Fin I.nReal, 0 ≤ f j := by
    intro j; dsimp only [f]
    have hEpos : 0 < I.E ⟨j.val, by omega⟩ := by have := I.hE_ge_2D ⟨j.val, by omega⟩; omega
    exact rat_div_nonneg h3D_nn (rat_natCast_pos hEpos)
  have h1 : finSum (fun j : Fin (I.t + I.q) => f ⟨j.val, by omega⟩) ≤ I.W :=
    Rat.le_trans (finSum_ge_prefix htq_real hf_nn) I.hbudget
  rw [finSum_split (by omega : I.t + v ≤ I.t + I.q),
      finSum_split (by omega : k ≤ I.t + v)] at h1
  -- Bound 1: prefix `0 .. k - 1` is `≥ k * (1 + δ)`.
  have hb1 : (k : Rat) * (1 + δ) ≤
      finSum (fun i : Fin k => f ⟨i.val, by omega⟩) := by
    rw [← finSum_const]
    exact finSum_le (fun i => hprefix i)
  -- Bound 2: middle `k .. t + v - 1` has `E_j ≤ 3D + v`, so sum is `≥ (t - k) + (3/4) * v`.
  have hb2 : ((I.t - k : Nat) : Rat) + (3 : Rat) / 4 * (v : Rat) ≤
      finSum (fun i : Fin (I.t + v - k) => f ⟨k + i.val, by omega⟩) := by
    have hpt : ∀ i : Fin (I.t + v - k),
        (3 * (I.D : Rat)) / ((3 * I.D + v : Nat) : Rat) ≤ f ⟨k + i.val, by omega⟩ := by
      intro i; dsimp only [f]
      have hEj_pos : 0 < I.E ⟨k + i.val, by omega⟩ := by
        have := I.hE_ge_2D ⟨k + i.val, by omega⟩; omega
      have hEj_le : I.E ⟨k + i.val, by omega⟩ ≤ 3 * I.D + v :=
        Nat.le_trans (I.hE_sorted ⟨k + i.val, by omega⟩ ⟨I.t + v - 1, by omega⟩ (show k + i.val ≤ I.t + v - 1 by omega)) hEv
      exact rat_div_le_div_of_le_right h3D_nn (rat_natCast_pos hEj_pos) (rat_natCast_le hEj_le)
    have hsum := finSum_le hpt
    rw [finSum_const] at hsum
    have hden_pos : (0 : Rat) < ((3 * I.D + v : Nat) : Rat) := rat_natCast_pos (by omega)
    have hstep : ((I.t - k : Nat) : Rat) + (3 : Rat) / 4 * (v : Rat) ≤
        ((I.t + v - k : Nat) : Rat) * ((3 * (I.D : Rat)) / ((3 * I.D + v : Nat) : Rat)) := by
      rw [rat_mul_div_assoc, rat_le_div_iff hden_pos]
      -- Clear denominator `4`: prove `4 * (t - k) * (3D + v) + 3 * v * (3D + v) ≤ 4 * (t + v - k) * 3D` in `Nat`!
      have hnat : (4 * (I.t - k) + 3 * v) * (3 * I.D + v) ≤ 4 * ((I.t + v - k) * (3 * I.D)) := by
        have htv_n : I.t + v ≤ I.n := by have := I.hnReal; omega
        have h4tv : 4 * (I.t - k) + 3 * v ≤ 3 * I.D := by
          have := I.hDr; have := I.hn_hi; omega
        have hsplit_nat : I.t + v - k = (I.t - k) + v := by omega
        rw [hsplit_nat]
        have hmul1 : (4 * (I.t - k) + 3 * v) * v ≤ 3 * I.D * v :=
          Nat.mul_le_mul_right v h4tv
        have hL : (4 * (I.t - k) + 3 * v) * (3 * I.D + v) =
            4 * (I.t - k) * (3 * I.D) + 3 * v * (3 * I.D) + (4 * (I.t - k) + 3 * v) * v := by
          rw [Nat.mul_add, Nat.add_mul]
        have hR : 4 * (((I.t - k) + v) * (3 * I.D)) =
            4 * (I.t - k) * (3 * I.D) + 3 * v * (3 * I.D) + 3 * I.D * v := by
          rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
          have h1 : 4 * (v * (3 * I.D)) = 3 * v * (3 * I.D) + 3 * I.D * v := by
            have h31 : 4 * (v * (3 * I.D)) = (3 + 1) * (v * (3 * I.D)) := rfl
            rw [h31, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc 3 v (3 * I.D), Nat.mul_comm v (3 * I.D)]
          omega
        omega
      have hrat : (((4 * (I.t - k) + 3 * v) * (3 * I.D + v) : Nat) : Rat) ≤
          ((4 * ((I.t + v - k) * (3 * I.D)) : Nat) : Rat) := rat_natCast_le hnat
      have h4_pos : (0 : Rat) < 4 := by decide
      apply rat_le_of_mul_le_mul_right h4_pos
      have hLHS : (((I.t - k : Nat) : Rat) + (3 : Rat) / 4 * (v : Rat)) *
          ((3 * I.D + v : Nat) : Rat) * 4 =
          (((4 * (I.t - k) + 3 * v) * (3 * I.D + v) : Nat) : Rat) := by
        rw [rat_mul_right_comm, Rat.add_mul, Rat.mul_comm ((I.t - k : Nat) : Rat) 4,
            Rat.mul_assoc ((3 : Rat) / 4), Rat.mul_comm (v : Rat) 4, ← Rat.mul_assoc ((3 : Rat) / 4),
            rat_div_mul_cancel (by decide : (4 : Rat) ≠ 0)]
        simp only [Rat.natCast_mul, Rat.natCast_add]; rfl
      have hRHS : ((I.t + v - k : Nat) : Rat) * (3 * (I.D : Rat)) * 4 =
          ((4 * ((I.t + v - k) * (3 * I.D)) : Nat) : Rat) := by
        rw [Rat.mul_comm _ (4 : Rat)]
        simp only [Rat.natCast_mul]; rfl
      rw [hLHS, hRHS]
      exact hrat
    exact Rat.le_trans hstep hsum
  -- Bound 3: tail `t + v .. t + q - 1` has `E_j ≤ 3D + 3r + q`, so each term is `≥ 3/4`.
  have hb3 : (3 : Rat) / 4 * ((I.q - v : Nat) : Rat) ≤
      finSum (fun i : Fin (I.t + I.q - (I.t + v)) => f ⟨I.t + v + i.val, by omega⟩) := by
    by_cases hqv : I.q = v
    · have hsub0 : I.q - v = 0 := by omega
      have h0cast : ((0 : Nat) : Rat) = 0 := rfl
      rw [hsub0, h0cast, Rat.mul_zero]
      have h0 : (0 : Rat) = finSum (fun _ : Fin (I.t + I.q - (I.t + v)) => (0 : Rat)) := by
        rw [finSum_const, Rat.mul_zero]
      rw [h0]
      exact finSum_le (fun i => hf_nn ⟨I.t + v + i.val, by omega⟩)
    · have hq_pos : 0 < I.q := by omega
      have hEq : I.E ⟨I.t + I.q - 1, by have := I.hnReal; omega⟩ ≤ 3 * I.D + 3 * I.r + I.q := by
        rcases foldl_max_eq_init_or_mem
            ((List.finRange I.n).map (fun j =>
              if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0)) 0 with h | h
        · change I.q = 0 at h; omega
        · rcases List.mem_map.mp h with ⟨j, _, hj⟩
          change (if I.E j ≤ 3 * I.D + 3 * I.r + (j.val + 1 - I.t) then j.val + 1 - I.t else 0) = I.q at hj
          split at hj
          · rename_i hcond
            have hidx : (⟨I.t + I.q - 1, by have := I.hnReal; omega⟩ : Fin I.n) = j := by
              apply Fin.ext; dsimp; omega
            rw [hidx]; omega
          · omega
      have hpt : ∀ i : Fin (I.t + I.q - (I.t + v)), (3 : Rat) / 4 ≤ f ⟨I.t + v + i.val, by omega⟩ := by
        intro i; dsimp only [f]
        have hEj_pos : 0 < I.E ⟨I.t + v + i.val, by omega⟩ := by
          have := I.hE_ge_2D ⟨I.t + v + i.val, by omega⟩; omega
        have hEj_le : I.E ⟨I.t + v + i.val, by omega⟩ ≤ 3 * I.D + 3 * I.r + I.q :=
          Nat.le_trans (I.hE_sorted ⟨I.t + v + i.val, by omega⟩
            ⟨I.t + I.q - 1, by omega⟩ (show I.t + v + i.val ≤ I.t + I.q - 1 by omega)) hEq
        have h1' : (3 * (I.D : Rat)) / ((3 * I.D + 3 * I.r + I.q : Nat) : Rat) ≤
            (3 * (I.D : Rat)) / (I.E ⟨I.t + v + i.val, by omega⟩ : Rat) :=
          rat_div_le_div_of_le_right h3D_nn (rat_natCast_pos hEj_pos) (rat_natCast_le hEj_le)
        have h2' : (3 : Rat) / 4 ≤ (3 * (I.D : Rat)) / ((3 * I.D + 3 * I.r + I.q : Nat) : Rat) := by
          rw [rat_le_div_iff (rat_natCast_pos (by omega))]
          have hq_le_n : I.q ≤ I.n := by have := I.hnReal; omega
          have hnat : 3 * (3 * I.D + 3 * I.r + I.q) ≤ 4 * (3 * I.D) := by
            have := I.hDr; have := I.hn_hi; omega
          have hrat : ((3 * (3 * I.D + 3 * I.r + I.q) : Nat) : Rat) ≤ ((4 * (3 * I.D) : Nat) : Rat) :=
            rat_natCast_le hnat
          apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 4)
          have hL : (3 : Rat) / 4 * ((3 * I.D + 3 * I.r + I.q : Nat) : Rat) * 4 =
              ((3 * (3 * I.D + 3 * I.r + I.q) : Nat) : Rat) := by
            rw [rat_mul_right_comm, rat_div_mul_cancel (by decide : (4 : Rat) ≠ 0)]
            simp only [Rat.natCast_mul]; rfl
          have hR : 3 * (I.D : Rat) * 4 = ((4 * (3 * I.D) : Nat) : Rat) := by
            rw [Rat.mul_comm _ (4 : Rat)]; simp only [Rat.natCast_mul]; rfl
          rw [hL, hR]; exact hrat
        exact Rat.le_trans h2' h1'
      have hsum := finSum_le hpt
      rw [finSum_const] at hsum
      have hlen : I.t + I.q - (I.t + v) = I.q - v := by omega
      have hrew : ((I.t + I.q - (I.t + v) : Nat) : Rat) * ((3 : Rat) / 4) =
          (3 : Rat) / 4 * ((I.q - v : Nat) : Rat) := by
        rw [hlen, Rat.mul_comm]
      rwa [hrew] at hsum
  -- Combine `hb1`, `hb2`, `hb3` and `h1`.
  have hcomb := Rat.le_trans (rat_add_le_add (rat_add_le_add hb1 hb2) hb3) h1
  have hk_split : (k : Rat) + ((I.t - k : Nat) : Rat) = (I.t : Rat) := by
    rw [← Rat.natCast_add]; congr 1; omega
  have hqv_split : (v : Rat) + ((I.q - v : Nat) : Rat) = (I.q : Rat) := by
    rw [← Rat.natCast_add]; congr 1; omega
  have heq_lhs : (k : Rat) * (1 + δ) + (((I.t - k : Nat) : Rat) + (3 : Rat) / 4 * (v : Rat)) +
      (3 : Rat) / 4 * ((I.q - v : Nat) : Rat) =
      (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (k : Rat) * δ := by
    rw [Rat.mul_add, Rat.mul_one]
    have hstep1 : (k : Rat) + (k : Rat) * δ + (((I.t - k : Nat) : Rat) + (3 : Rat) / 4 * (v : Rat)) =
        ((k : Rat) + ((I.t - k : Nat) : Rat)) + ((3 : Rat) / 4 * (v : Rat) + (k : Rat) * δ) := by
      rw [Rat.add_assoc (k : Rat), ← Rat.add_assoc ((k : Rat) * δ),
          Rat.add_comm ((k : Rat) * δ) ((I.t - k : Nat) : Rat),
          Rat.add_assoc ((I.t - k : Nat) : Rat), Rat.add_comm ((k : Rat) * δ),
          ← Rat.add_assoc (k : Rat) ((I.t - k : Nat) : Rat)]
    rw [hstep1, hk_split, Rat.add_assoc (I.t : Rat), Rat.add_assoc ((3 : Rat) / 4 * (v : Rat)),
        Rat.add_comm ((k : Rat) * δ), ← Rat.add_assoc ((3 : Rat) / 4 * (v : Rat)),
        ← Rat.mul_add, hqv_split, ← Rat.add_assoc]
  rwa [heq_lhs] at hcomb

/-- Equation `(2)`: `t + (3/4) * q ≤ W`. -/
theorem eq2 (ht : 0 < I.t) : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) ≤ I.W := by
  have h := I.weight_sum_lower_bound ht (Nat.zero_le I.t) 0 (fun j => Fin.elim0 j)
  simpa [Rat.mul_zero, Rat.add_zero] using h

/-- Every middle weight is at most `2 + q / (3D)` (Section 1). -/
theorem weight_le_two_add (ht : 0 < I.t) (i : Fin I.r) :
    weight I.D (I.s i) ≤ 2 + (I.q : Rat) / (3 * (I.D : Rat)) := by
  rcases I.exists_t_witness ht with ⟨v, htv_real, hvq, hEv⟩
  have hD_pos : 0 < I.D := I.hD_pos
  have hsi_le : I.s i ≤ 2 * I.D + I.q := by
    have h1 := I.hmid_le_E i ⟨I.t + v - 1, by have := I.hnReal; omega⟩
    omega
  have hmono : weight I.D (I.s i) ≤ weight I.D (2 * I.D + I.q) :=
    weight_mono hD_pos hsi_le
  have hbound : weight I.D (2 * I.D + I.q) ≤ 2 + (I.q : Rat) / (3 * (I.D : Rat)) := by
    unfold weight
    have hpos1 : (0 : Rat) < (I.D : Rat) + ((2 * I.D + I.q : Nat) : Rat) :=
      rat_add_pos_of_pos_of_nonneg (rat_natCast_pos hD_pos) Rat.natCast_nonneg
    rw [rat_div_le_iff hpos1]
    have h3D_pos : (0 : Rat) < 3 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)
    have h3D_ne : 3 * (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos h3D_pos
    have hcast : (I.D : Rat) + ((2 * I.D + I.q : Nat) : Rat) = 3 * (I.D : Rat) + (I.q : Rat) := by
      rw [← Rat.natCast_add]; have : I.D + (2 * I.D + I.q) = 3 * I.D + I.q := by omega
      rw [this, Rat.natCast_add, Rat.natCast_mul]; rfl
    rw [hcast, Rat.add_mul, Rat.mul_add, Rat.mul_add, rat_div_mul_cancel h3D_ne]
    have hq_div_nn : (0 : Rat) ≤ (I.q : Rat) / (3 * (I.D : Rat)) * (I.q : Rat) :=
      Rat.mul_nonneg (rat_div_nonneg Rat.natCast_nonneg h3D_pos) Rat.natCast_nonneg
    have hL : 3 * ((2 * I.D + I.q : Nat) : Rat) = 2 * (3 * (I.D : Rat)) + 2 * (I.q : Rat) + (I.q : Rat) := by
      have : 3 * (2 * I.D + I.q) = 2 * (3 * I.D) + 2 * I.q + I.q := by omega
      have h' : ((3 * (2 * I.D + I.q) : Nat) : Rat) = ((2 * (3 * I.D) + 2 * I.q + I.q : Nat) : Rat) :=
        congrArg Nat.cast this
      simpa [Rat.natCast_add, Rat.natCast_mul] using h'
    rw [hL, ← Rat.add_assoc (2 * (3 * (I.D : Rat)) + 2 * (I.q : Rat))]
    have h := (Rat.add_le_add_left (c := 2 * (3 * (I.D : Rat)) + 2 * (I.q : Rat) + (I.q : Rat))).mpr hq_div_nn
    rwa [Rat.add_zero] at h
  exact Rat.le_trans hmono hbound

/-- Helper: `r * (q / (3D)) ≤ q / 21` (since `7r ≤ D`). -/
theorem r_mul_q_div_3D_le (q : Nat) :
    (I.r : Rat) * ((q : Rat) / (3 * (I.D : Rat))) ≤ (q : Rat) / 21 := by
  have h3D_pos : (0 : Rat) < 3 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos I.hD_pos)
  rw [rat_mul_div_assoc, rat_div_le_iff h3D_pos]
  apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 21)
  have hL : (I.r : Rat) * (q : Rat) * 21 = ((21 * I.r * q : Nat) : Rat) := by
    rw [Rat.mul_comm _ (21 : Rat), ← Rat.mul_assoc]
    simp only [Rat.natCast_mul]; rfl
  have hR : (q : Rat) / 21 * (3 * (I.D : Rat)) * 21 = ((3 * I.D * q : Nat) : Rat) := by
    rw [rat_mul_right_comm, rat_div_mul_cancel (by decide : (21 : Rat) ≠ 0), Rat.mul_comm (q : Rat)]
    simp only [Rat.natCast_mul]; rfl
  rw [hL, hR]
  have hnat : 21 * I.r * q ≤ 3 * I.D * q := Nat.mul_le_mul_right q (by have := I.hDr; omega)
  exact rat_natCast_le hnat

/-- `W ≤ 2r + q / 21` (Section 1). -/
theorem W_le_two_r_add_q_div_21 (ht : 0 < I.t) :
    I.W ≤ 2 * (I.r : Rat) + (I.q : Rat) / 21 := by
  have h1 : I.W ≤ finSum (fun _ : Fin I.r => 2 + (I.q : Rat) / (3 * (I.D : Rat))) :=
    finSum_le (fun i => I.weight_le_two_add ht i)
  rw [finSum_const, Rat.mul_add, Rat.mul_comm (I.r : Rat) 2] at h1
  exact Rat.le_trans h1 ((Rat.add_le_add_left (c := 2 * (I.r : Rat))).mpr (I.r_mul_q_div_3D_le I.q))

/-- `t + q < 3r` (Section 1). -/
theorem t_add_q_lt_three_r (ht : 0 < I.t) : I.t + I.q < 3 * I.r := by
  have h1 := Rat.le_trans (I.eq2 ht) (I.W_le_two_r_add_q_div_21 ht)
  -- Multiply by `84 > 0`: `84 * t + 63 * q ≤ 168 * r + 4 * q`, so `84 * t + 59 * q ≤ 168 * r`.
  have hmul := Rat.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Rat) ≤ 84)
  have hL : ((I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat)) * 84 = ((84 * I.t + 63 * I.q : Nat) : Rat) := by
    rw [Rat.add_mul, Rat.mul_comm (I.t : Rat) 84, rat_mul_right_comm]
    have h63 : (3 : Rat) / 4 * 84 = 63 := rat_nat_div_mul (a := 3) (b := 4) (c := 84) (d := 63) (by omega) rfl
    rw [h63]
    simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  have hR : (2 * (I.r : Rat) + (I.q : Rat) / 21) * 84 = ((168 * I.r + 4 * I.q : Nat) : Rat) := by
    rw [Rat.add_mul, rat_mul_right_comm 2 (I.r : Rat) 84]
    have h168 : (2 : Rat) * 84 = 168 := by
      change ((2 : Nat) : Rat) * ((84 : Nat) : Rat) = ((168 : Nat) : Rat)
      rw [← Rat.natCast_mul]
    have h4 : (I.q : Rat) / 21 * 84 = 4 * (I.q : Rat) := by
      have h1 : (1 : Rat) / 21 * 84 = 4 := rat_nat_div_mul (a := 1) (b := 21) (c := 84) (d := 4) (by omega) rfl
      rw [← Rat.mul_one (I.q : Rat), ← rat_mul_div_assoc, Rat.mul_assoc, h1, Rat.mul_comm, Rat.mul_one]
    rw [h168, h4]
    simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  rw [hL, hR] at hmul
  have hnat : 84 * I.t + 63 * I.q ≤ 168 * I.r + 4 * I.q := by exact_mod_cast hmul
  have := I.hr
  omega

/-! ## Section 2: Active suffix selection (`L`, `a₀`, `h_le_a₀`) -/

/-- Number of middle tasks with slack `s_i ≥ D`. -/
def L : Nat :=
  (List.finRange I.r).countP (fun i => decide (I.D ≤ I.s i))

/-- Suffix qualification condition `(3)` for size `a ≤ r`. -/
def suffixQualifies (a : Nat) : Bool :=
  (List.finRange a).all (fun i =>
    if h : I.r - a + i.val < I.r then
      decide (max (i.val + 1) (max I.q (I.q + (I.t - a) - I.L)) ≤ I.s ⟨I.r - a + i.val, h⟩)
    else true)

/-- Initial largest qualifying suffix size `a₀ ≤ r`. -/
def a₀ : Nat :=
  ((List.range (I.r + 1)).filter (fun a => I.suffixQualifies a)).foldl max 0

theorem a₀_le_r : I.a₀ ≤ I.r := by
  unfold a₀
  rcases foldl_max_eq_init_or_mem _ 0 with h | h
  · rw [h]; exact Nat.zero_le _
  · have hm := (List.mem_filter.mp h).1
    rw [List.mem_range] at hm; omega

theorem suffixQualifies_zero : I.suffixQualifies 0 = true := by
  simp [suffixQualifies]

theorem a₀_qualifies : I.suffixQualifies I.a₀ = true := by
  unfold a₀
  rcases foldl_max_eq_init_or_mem _ 0 with h | h
  · rw [h]; exact I.suffixQualifies_zero
  · exact (List.mem_filter.mp h).2

theorem a₀_max {a : Nat} (ha : a ≤ I.r) (hq : I.suffixQualifies a = true) : a ≤ I.a₀ := by
  unfold a₀
  have hmem : a ∈ (List.range (I.r + 1)).filter (fun a => I.suffixQualifies a) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hq⟩
  exact foldl_max_ge_mem _ 0 hmem

theorem suffixQualifies_iff {a : Nat} (ha : a ≤ I.r) :
    I.suffixQualifies a = true ↔
      ∀ i : Fin a, max (i.val + 1) (max I.q (I.q + (I.t - a) - I.L)) ≤
        I.s ⟨I.r - a + i.val, by omega⟩ := by
  unfold suffixQualifies
  rw [List.all_eq_true]
  constructor
  · intro h i
    have hi := h i (List.mem_finRange i)
    have hlt : I.r - a + i.val < I.r := by omega
    simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at hi
    exact hi
  · intro h i _
    have hlt : I.r - a + i.val < I.r := by omega
    simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
    exact h i

theorem L_le_r : I.L ≤ I.r := by
  unfold L
  have := List.countP_le_length (p := fun i : Fin I.r => decide (I.D ≤ I.s i)) (l := List.finRange I.r)
  simpa using this

theorem ge_D_iff_ge_r_sub_L (i : Fin I.r) : I.D ≤ I.s i ↔ I.r - I.L ≤ i.val := by
  let cntLt := (List.finRange I.r).countP (fun j => decide (I.s j < I.D))
  have hsum : cntLt + I.L = I.r := by
    have hgen : ∀ (l : List (Fin I.r)),
        l.countP (fun j => decide (I.s j < I.D)) + l.countP (fun j => decide (I.D ≤ I.s j)) = l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.countP_cons, List.length_cons]
        by_cases h : I.s x < I.D
        · simp [h, show ¬(I.D ≤ I.s x) by omega]; omega
        · simp [h, show I.D ≤ I.s x by omega]; omega
    have := hgen (List.finRange I.r)
    simpa [cntLt, L] using this
  have hlt_iff : ∀ k : Fin I.r, I.s k < I.D ↔ k.val < cntLt := by
    have hlist : cntLt = ((List.finRange I.r).map I.s).countP (fun x => decide (x < I.D)) := by
      unfold cntLt; rw [List.countP_map]; rfl
    have hsort : ((List.finRange I.r).map I.s).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      have hpw : (List.finRange I.r).Pairwise (fun a b => a.val < b.val) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab; simp [hab]
      exact hpw.imp (fun {a b} h => I.hs_sorted a b (Nat.le_of_lt h))
    have haux : ∀ (l : List Nat), l.Pairwise (· ≤ ·) → ∀ (idx : Fin l.length),
        l[idx] < I.D ↔ idx.val < l.countP (fun x => decide (x < I.D)) := by
      intro l hs
      induction l with
      | nil => intro idx; exact Fin.elim0 idx
      | cons x xs ih =>
        have hpw := List.pairwise_cons.mp hs
        intro idx
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, List.countP_cons]
          by_cases hx : x < I.D
          · simp [hx]
          · have hz : xs.countP (fun y => decide (y < I.D)) = 0 := by
              rw [List.countP_eq_zero]; intro y hy; have := hpw.1 y hy; simp [show ¬(y < I.D) by omega]
            simp [hx, hz]
        | succ j =>
          simp only [Fin.val_succ, List.countP_cons]
          by_cases hx : x < I.D
          · simp only [hx, decide_true, ↓reduceIte]
            have hih := ih hpw.2 j
            exact ⟨fun h => by have := hih.mp h; omega, fun h => hih.mpr (by omega)⟩
          · have hz : xs.countP (fun y => decide (y < I.D)) = 0 := by
              rw [List.countP_eq_zero]; intro y hy; have := hpw.1 y hy; simp [show ¬(y < I.D) by omega]
            have hge : ¬(xs[j] < I.D) := by have := hpw.1 xs[j] (List.getElem_mem j.isLt); omega
            simpa [hx, hz] using hge
    intro k
    have := haux ((List.finRange I.r).map I.s) hsort ⟨k.val, by simp⟩
    rw [hlist]
    simpa using this
  have := hlt_iff i
  omega

theorem L_le_a₀ (ht : 0 < I.t) : I.L ≤ I.a₀ := by
  apply I.a₀_max I.L_le_r
  rw [I.suffixQualifies_iff I.L_le_r]
  intro i
  have hi := i.isLt
  have hL := I.L_le_r
  have hge : I.D ≤ I.s ⟨I.r - I.L + i.val, by omega⟩ :=
    (I.ge_D_iff_ge_r_sub_L ⟨I.r - I.L + i.val, by omega⟩).mpr (show I.r - I.L ≤ I.r - I.L + i.val by omega)
  have htq := I.t_add_q_lt_three_r ht
  have hDr := I.hDr
  omega

/-- Failure witness `(4)` for `a₀ < r`. -/
theorem a₀_witness (hd : I.a₀ < I.r) :
    ∃ (i₀ : Nat) (_hi₀ : i₀ ≤ I.a₀),
      I.s ⟨I.r - (I.a₀ + 1) + i₀, by omega⟩ ≤
        max i₀ ((I.q + (I.t - I.a₀ - I.L)) - 1) := by
  have hnot : I.suffixQualifies (I.a₀ + 1) = false := by
    by_cases h : I.suffixQualifies (I.a₀ + 1) = true
    · have := I.a₀_max (by omega) h; omega
    · cases h' : I.suffixQualifies (I.a₀ + 1)
      · rfl
      · exact absurd h' h
  have hfail : ¬ ∀ i : Fin (I.a₀ + 1),
      max (i.val + 1) (max I.q (I.q + (I.t - (I.a₀ + 1)) - I.L)) ≤
        I.s ⟨I.r - (I.a₀ + 1) + i.val, by omega⟩ := by
    intro hall
    have := (I.suffixQualifies_iff (by omega : I.a₀ + 1 ≤ I.r)).mpr hall
    rw [hnot] at this; cases this
  have hex : ∃ i : Fin (I.a₀ + 1),
      I.s ⟨I.r - (I.a₀ + 1) + i.val, by omega⟩ <
        max (i.val + 1) (max I.q (I.q + (I.t - (I.a₀ + 1)) - I.L)) := by
    apply Classical.byContradiction
    intro hno
    apply hfail
    intro i
    apply Classical.byContradiction
    intro hlt
    exact hno ⟨i, by omega⟩
  rcases hex with ⟨i, hi⟩
  refine ⟨i.val, by omega, ?_⟩
  omega

/-- `weight D x ≤ 3/2` whenever `x ≤ D`. -/
theorem weight_le_three_halves {x : Nat} (hx : x ≤ I.D) :
    weight I.D x ≤ (3 : Rat) / 2 := by
  have hD_pos := I.hD_pos
  have h1 := weight_mono hD_pos hx
  unfold weight at h1
  have hpos : (0 : Rat) < (I.D : Rat) + (I.D : Rat) :=
    rat_add_pos_of_pos_of_nonneg (rat_natCast_pos hD_pos) Rat.natCast_nonneg
  have h2 : (3 * (I.D : Rat)) / ((I.D : Rat) + (I.D : Rat)) ≤ (3 : Rat) / 2 := by
    rw [rat_div_le_iff hpos]
    apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 2)
    rw [rat_mul_right_comm ((3 : Rat) / 2), rat_div_mul_cancel (by decide : (2 : Rat) ≠ 0),
        Rat.mul_add, Rat.mul_comm (3 * (I.D : Rat)) 2, ← Rat.mul_assoc]
    have h6 : (2 : Rat) * 3 = 3 + 3 := by
      change ((2 : Nat) : Rat) * ((3 : Nat) : Rat) = ((3 : Nat) : Rat) + ((3 : Nat) : Rat)
      rw [← Rat.natCast_mul, ← Rat.natCast_add]
    rw [h6, Rat.add_mul]
    exact Rat.le_refl
  exact Rat.le_trans h1 h2

/-- Helper: `k * (3 * x / D) ≤ (3 / 7) * x` whenever `k ≤ r` (since `7r ≤ D`). -/
theorem k_mul_3x_div_D_le {k : Nat} (hk : k ≤ I.r) (x : Nat) :
    (k : Rat) * ((3 * (x : Rat)) / (I.D : Rat)) ≤ (3 : Rat) / 7 * (x : Rat) := by
  have hD_pos := I.hD_pos
  have h1 : (k : Rat) * ((3 * (x : Rat)) / (I.D : Rat)) ≤ (I.r : Rat) * ((3 * (x : Rat)) / (I.D : Rat)) :=
    Rat.mul_le_mul_of_nonneg_right (rat_natCast_le hk)
      (rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (rat_natCast_pos hD_pos))
  have h2 : (I.r : Rat) * ((3 * (x : Rat)) / (I.D : Rat)) ≤ (3 : Rat) / 7 * (x : Rat) := by
    rw [rat_mul_div_assoc, rat_div_le_iff (rat_natCast_pos hD_pos)]
    apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 7)
    have hL : (I.r : Rat) * (3 * (x : Rat)) * 7 = ((21 * I.r * x : Nat) : Rat) := by
      rw [Rat.mul_comm _ (7 : Rat), ← Rat.mul_assoc, Rat.mul_assoc 7 (I.r : Rat),
          rat_mul_left_comm (I.r : Rat) 3 (x : Rat), ← Rat.mul_assoc 7 3, ← Rat.mul_assoc (7 * 3 : Rat)]
      have h21 : (7 : Rat) * 3 = 21 := by
        change ((7 : Nat) : Rat) * ((3 : Nat) : Rat) = ((21 : Nat) : Rat)
        rw [← Rat.natCast_mul]
      rw [h21]
      simp only [Rat.natCast_mul]; rfl
    have hR : (3 : Rat) / 7 * (x : Rat) * (I.D : Rat) * 7 = ((3 * I.D * x : Nat) : Rat) := by
      rw [rat_mul_right_comm ((3 : Rat) / 7 * (x : Rat)),
          rat_mul_right_comm ((3 : Rat) / 7), rat_div_mul_cancel (by decide : (7 : Rat) ≠ 0),
          Rat.mul_assoc, Rat.mul_comm (x : Rat) (I.D : Rat), ← Rat.mul_assoc]
      simp only [Rat.natCast_mul]; rfl
    rw [hL, hR]
    exact rat_natCast_le (Nat.mul_le_mul_right x (by have := I.hDr; omega))
  exact Rat.le_trans h1 h2

/-- Section 2: `t - a₀ ≤ a₀` (i.e. `h ≤ a` at `a = a₀`). -/
theorem h_le_a₀ (ht : 0 < I.t) : I.t - I.a₀ ≤ I.a₀ := by
  apply Classical.byContradiction
  intro hgt
  have hL_le : I.L ≤ I.a₀ := I.L_le_a₀ ht
  let h₀ := I.t - I.a₀
  let z₀ := h₀ - I.L
  let Q₀ := I.q + z₀
  let d₀ := I.r - I.a₀
  have hh₀_gt : I.a₀ < h₀ := by omega
  have hz₀_pos : 0 < z₀ := by omega
  have hQ₀_lt : Q₀ < 3 * I.r := by have := I.t_add_q_lt_three_r ht; omega
  have ha₀_le := I.a₀_le_r
  have hD_pos := I.hD_pos
  -- Step 1: Prefix bound `∑_{i < d₀ + i₀} weight D (s i) ≤ (3/7) * Q₀ + i₀`.
  have hprefix : ∃ (i₀ : Nat) (_hi₀ : i₀ ≤ I.a₀),
      finSum (fun i : Fin (d₀ + i₀) => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
        (3 : Rat) / 7 * (Q₀ : Rat) + (i₀ : Rat) := by
    by_cases hd0 : d₀ = 0
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have h0 : finSum (fun i : Fin (d₀ + 0) => weight I.D (I.s ⟨i.val, by omega⟩)) = 0 := by
        rw [finSum_congr_size (by omega : d₀ + 0 = 0) _ (fun i => Fin.elim0 i) (fun i h1 h2 => by omega)]
        rfl
      have h0cast : ((0 : Nat) : Rat) = 0 := rfl
      rw [h0, h0cast, Rat.add_zero]
      exact Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) Rat.natCast_nonneg
    · have ha₀_lt : I.a₀ < I.r := by omega
      rcases I.a₀_witness ha₀_lt with ⟨i₀, hi₀_le, hsi₀⟩
      refine ⟨i₀, hi₀_le, ?_⟩
      by_cases hcase : i₀ ≥ Q₀ - 1
      · have hsum_le : finSum (fun i : Fin (d₀ + i₀) => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
            ((d₀ + i₀ : Nat) : Rat) * ((3 * (i₀ : Rat)) / (I.D : Rat)) := by
          rw [← finSum_const]
          apply finSum_le; intro i
          have hle : I.s ⟨i.val, by omega⟩ ≤ i₀ := by
            have hi := i.isLt
            have h1 := I.hs_sorted ⟨i.val, by omega⟩ ⟨I.r - (I.a₀ + 1) + i₀, by omega⟩
              (show i.val ≤ I.r - (I.a₀ + 1) + i₀ by omega)
            omega
          exact Rat.le_trans (weight_mono hD_pos hle) (weight_le_linear hD_pos i₀)
        have h1 := Rat.le_trans hsum_le (I.k_mul_3x_div_D_le (by omega : d₀ + i₀ ≤ I.r) i₀)
        have h37_le1 : (3 : Rat) / 7 ≤ 1 := (rat_div_le_iff (by decide : (0 : Rat) < 7)).mpr
          (by rw [Rat.one_mul]; exact rat_natCast_le (a := 3) (b := 7) (by omega))
        have h37_nn : (0 : Rat) ≤ (3 : Rat) / 7 := rat_div_nonneg (by decide) (by decide)
        have h2 : (3 : Rat) / 7 * (i₀ : Rat) ≤ (i₀ : Rat) := by
          have := Rat.mul_le_mul_of_nonneg_right h37_le1 (Rat.natCast_nonneg (a := i₀))
          rwa [Rat.one_mul] at this
        have h3 : (i₀ : Rat) ≤ (3 : Rat) / 7 * (Q₀ : Rat) + (i₀ : Rat) := by
          have := (Rat.add_le_add_right (c := (i₀ : Rat))).mpr
            (Rat.mul_nonneg h37_nn (Rat.natCast_nonneg (a := Q₀)))
          rwa [Rat.zero_add] at this
        exact Rat.le_trans (Rat.le_trans h1 h2) h3
      · rw [finSum_split (by omega : d₀ ≤ d₀ + i₀)]
        have hp1 : finSum (fun i : Fin d₀ => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
            (3 : Rat) / 7 * (Q₀ : Rat) := by
          have h1 : finSum (fun i : Fin d₀ => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
              (d₀ : Rat) * ((3 * (Q₀ : Rat)) / (I.D : Rat)) := by
            rw [← finSum_const]
            apply finSum_le; intro i
            have hle : I.s ⟨i.val, by omega⟩ ≤ Q₀ := by
              have hi := i.isLt
              have hs := I.hs_sorted ⟨i.val, by omega⟩ ⟨I.r - (I.a₀ + 1) + i₀, by omega⟩
                (show i.val ≤ I.r - (I.a₀ + 1) + i₀ by omega)
              omega
            exact Rat.le_trans (weight_mono hD_pos hle) (weight_le_linear hD_pos Q₀)
          exact Rat.le_trans h1 (I.k_mul_3x_div_D_le (by omega : d₀ ≤ I.r) Q₀)
        have hp2 : finSum (fun i : Fin (d₀ + i₀ - d₀) => weight I.D (I.s ⟨d₀ + i.val, by omega⟩)) ≤
            (i₀ : Rat) := by
          have h1 : finSum (fun i : Fin (d₀ + i₀ - d₀) => weight I.D (I.s ⟨d₀ + i.val, by omega⟩)) ≤
              ((d₀ + i₀ - d₀ : Nat) : Rat) * 1 := by
            rw [← finSum_const]
            apply finSum_le; intro i
            have h2s : 2 * I.s ⟨d₀ + i.val, by omega⟩ ≤ I.D := by
              have hi := i.isLt
              have hs := I.hs_sorted ⟨d₀ + i.val, by omega⟩ ⟨I.r - (I.a₀ + 1) + i₀, by omega⟩
                (show d₀ + i.val ≤ I.r - (I.a₀ + 1) + i₀ by omega)
              have := I.hDr; omega
            unfold weight
            have hpos : (0 : Rat) < (I.D : Rat) + (I.s ⟨d₀ + i.val, by omega⟩ : Rat) :=
              rat_add_pos_of_pos_of_nonneg (rat_natCast_pos hD_pos) Rat.natCast_nonneg
            rw [rat_div_le_iff hpos, Rat.one_mul]
            have hnat : 3 * I.s ⟨d₀ + i.val, by omega⟩ ≤ I.D + I.s ⟨d₀ + i.val, by omega⟩ := by omega
            have hrat : ((3 * I.s ⟨d₀ + i.val, by omega⟩ : Nat) : Rat) ≤
                ((I.D + I.s ⟨d₀ + i.val, by omega⟩ : Nat) : Rat) := rat_natCast_le hnat
            simpa [Rat.natCast_add, Rat.natCast_mul] using hrat
          have hrew : ((d₀ + i₀ - d₀ : Nat) : Rat) * 1 = (i₀ : Rat) := by
            have hlen : d₀ + i₀ - d₀ = i₀ := by omega
            rw [hlen, Rat.mul_one]
          rwa [hrew] at h1
        exact rat_add_le_add hp1 hp2
  -- Step 2: Suffix bound on `d₀ + i₀ .. r - 1`.
  rcases hprefix with ⟨i₀, hi₀_le, hpref⟩
  have hW_split : I.W =
      finSum (fun i : Fin (d₀ + i₀) => weight I.D (I.s ⟨i.val, by omega⟩)) +
      finSum (fun i : Fin (I.r - (d₀ + i₀)) => weight I.D (I.s ⟨d₀ + i₀ + i.val, by omega⟩)) :=
    finSum_split (by omega : d₀ + i₀ ≤ I.r) (fun i => weight I.D (I.s i))
  have hsuf_bound :
      finSum (fun i : Fin (I.r - (d₀ + i₀)) => weight I.D (I.s ⟨d₀ + i₀ + i.val, by omega⟩)) ≤
        ((I.a₀ - i₀ : Nat) : Rat) * ((3 : Rat) / 2) +
        (I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21 := by
    let m := I.r - (d₀ + i₀)
    have hm_eq : m = I.a₀ - i₀ := by omega
    let c := (1 : Rat) / 2 + (I.q : Rat) / (3 * (I.D : Rat))
    have hpt : ∀ i : Fin m,
        weight I.D (I.s ⟨d₀ + i₀ + i.val, by omega⟩) ≤
          (3 : Rat) / 2 + (if I.r - I.L ≤ d₀ + i₀ + i.val then c else 0) := by
      intro i
      by_cases hL : I.r - I.L ≤ d₀ + i₀ + i.val
      · simp only [hL, ↓reduceIte, c]
        have h := I.weight_le_two_add ht ⟨d₀ + i₀ + i.val, by omega⟩
        rw [← Rat.add_assoc]
        have h2eq : (3 : Rat) / 2 + (1 : Rat) / 2 = 2 := by
          rw [← rat_add_div]
          apply rat_div_eq_of_eq_mul (by decide)
          change ((3 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
          rw [← Rat.natCast_add, ← Rat.natCast_mul]
        rwa [h2eq]
      · simp only [hL, ↓reduceIte, Rat.add_zero]
        have hlt : ¬(I.D ≤ I.s ⟨d₀ + i₀ + i.val, by omega⟩) := fun h =>
          hL ((I.ge_D_iff_ge_r_sub_L ⟨d₀ + i₀ + i.val, by omega⟩).mp h)
        exact I.weight_le_three_halves (by omega : I.s ⟨d₀ + i₀ + i.val, by omega⟩ ≤ I.D)
    have hsum := finSum_le hpt
    rw [finSum_add, finSum_const] at hsum
    have h3D_pos : (0 : Rat) < 3 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)
    have hhalf_nn : (0 : Rat) ≤ (1 : Rat) / 2 := rat_div_nonneg (by decide) (by decide)
    have hc_nn : 0 ≤ c := rat_add_le_add hhalf_nn
      (rat_div_nonneg Rat.natCast_nonneg h3D_pos) |> fun h => by rwa [Rat.zero_add] at h
    have hcnt_le :
        finSum (fun i : Fin m => if I.r - I.L ≤ d₀ + i₀ + i.val then c else 0) ≤ (I.L : Rat) * c := by
      let k := (I.r - I.L) - (d₀ + i₀)
      have hk_le : k ≤ m := by omega
      rw [finSum_split hk_le]
      have hleft : finSum (fun i : Fin k => if I.r - I.L ≤ d₀ + i₀ + i.val then c else 0) = 0 := by
        have h0 : (fun i : Fin k => if I.r - I.L ≤ d₀ + i₀ + i.val then c else 0) = fun _ => 0 := by
          funext i; have hi := i.isLt; have hnot : ¬(I.r - I.L ≤ d₀ + i₀ + i.val) := by omega
          simp [hnot]
        rw [h0, finSum_const, Rat.mul_zero]
      have hright : finSum (fun i : Fin (m - k) =>
          if I.r - I.L ≤ d₀ + i₀ + (k + i.val) then c else 0) ≤ ((m - k : Nat) : Rat) * c := by
        rw [← finSum_const]
        apply finSum_le; intro i
        by_cases hc : I.r - I.L ≤ d₀ + i₀ + (k + i.val)
        · simp [hc]
        · simp [hc, hc_nn]
      rw [hleft, Rat.zero_add]
      exact Rat.le_trans hright (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by omega)) hc_nn)
    have hLc : (I.L : Rat) * c ≤ (I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21 := by
      dsimp only [c]; rw [Rat.mul_add]
      have hLq : (I.L : Rat) * ((I.q : Rat) / (3 * (I.D : Rat))) ≤ (I.q : Rat) / 21 :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le I.L_le_r)
          (rat_div_nonneg Rat.natCast_nonneg h3D_pos)) (I.r_mul_q_div_3D_le I.q)
      exact (Rat.add_le_add_left (c := (I.L : Rat) * ((1 : Rat) / 2))).mpr hLq
    have hrew_m : (m : Rat) * ((3 : Rat) / 2) = ((I.a₀ - i₀ : Nat) : Rat) * ((3 : Rat) / 2) := by
      rw [hm_eq]
    rw [hrew_m] at hsum
    have hfin := Rat.le_trans hsum ((Rat.add_le_add_left (c := ((I.a₀ - i₀ : Nat) : Rat) * ((3 : Rat) / 2))).mpr
      (Rat.le_trans hcnt_le hLc))
    rwa [← Rat.add_assoc] at hfin
  -- Step 3: Combine `eq2`, `hpref`, `hsuf_bound` and clear denominator `84` to `Nat` + `omega`!
  have hcomb : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) ≤
      (3 : Rat) / 7 * (Q₀ : Rat) + (i₀ : Rat) +
      (((I.a₀ - i₀ : Nat) : Rat) * ((3 : Rat) / 2) + (I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21) := by
    have hW := I.eq2 ht
    rw [hW_split] at hW
    exact Rat.le_trans hW (rat_add_le_add hpref hsuf_bound)
  have hmul := Rat.mul_le_mul_of_nonneg_right hcomb (by decide : (0 : Rat) ≤ 84)
  have hL : ((I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat)) * 84 = ((84 * I.t + 63 * I.q : Nat) : Rat) := by
    rw [Rat.add_mul, Rat.mul_comm (I.t : Rat) 84, rat_mul_right_comm]
    have h63 : (3 : Rat) / 4 * 84 = 63 := rat_nat_div_mul (a := 3) (b := 4) (c := 84) (d := 63) (by omega) rfl
    rw [h63]
    simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  have hR : ((3 : Rat) / 7 * (Q₀ : Rat) + (i₀ : Rat) +
      (((I.a₀ - i₀ : Nat) : Rat) * ((3 : Rat) / 2) + (I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21)) * 84 =
      ((36 * Q₀ + 84 * i₀ + (126 * (I.a₀ - i₀) + 42 * I.L + 4 * I.q) : Nat) : Rat) := by
    rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul]
    have t1 : (3 : Rat) / 7 * (Q₀ : Rat) * 84 = 36 * (Q₀ : Rat) := by
      rw [rat_mul_right_comm]
      have h36 : (3 : Rat) / 7 * 84 = 36 := rat_nat_div_mul (a := 3) (b := 7) (c := 84) (d := 36) (by omega) rfl
      rw [h36]
    have t2 : (i₀ : Rat) * 84 = 84 * (i₀ : Rat) := Rat.mul_comm _ _
    have t3 : ((I.a₀ - i₀ : Nat) : Rat) * ((3 : Rat) / 2) * 84 = 126 * ((I.a₀ - i₀ : Nat) : Rat) := by
      rw [Rat.mul_assoc]
      have h126 : (3 : Rat) / 2 * 84 = 126 := rat_nat_div_mul (a := 3) (b := 2) (c := 84) (d := 126) (by omega) rfl
      rw [h126, Rat.mul_comm]
    have t4 : (I.L : Rat) * ((1 : Rat) / 2) * 84 = 42 * (I.L : Rat) := by
      rw [Rat.mul_assoc]
      have h42 : (1 : Rat) / 2 * 84 = 42 := rat_nat_div_mul (a := 1) (b := 2) (c := 84) (d := 42) (by omega) rfl
      rw [h42, Rat.mul_comm]
    have t5 : (I.q : Rat) / 21 * 84 = 4 * (I.q : Rat) := by
      have h4 : (1 : Rat) / 21 * 84 = 4 := rat_nat_div_mul (a := 1) (b := 21) (c := 84) (d := 4) (by omega) rfl
      rw [← Rat.mul_one (I.q : Rat), ← rat_mul_div_assoc, Rat.mul_assoc, h4, Rat.mul_comm, Rat.mul_one]
    rw [t1, t2, t3, t4, t5]
    simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  rw [hL, hR] at hmul
  have hnat : 84 * I.t + 63 * I.q ≤ 36 * Q₀ + 84 * i₀ + (126 * (I.a₀ - i₀) + 42 * I.L + 4 * I.q) := by
    exact_mod_cast hmul
  -- `84 * (a₀ + L + z₀) + 63 * q ≤ 36 * (q + z₀) + 84 * i₀ + 126 * (a₀ - i₀) + 42 * L + 4 * q`
  -- Since `a₀ - i₀ ≤ a₀ ≤ h₀ - 1 = L + z₀ - 1`, `omega` closes it immediately!
  omega

end CoreInput

end Pinwheel.ThreeVisits.OuterPressure
