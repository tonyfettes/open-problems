import Pinwheel.ThreeVisits.OuterPressure.Calendar

namespace Pinwheel.ThreeVisits.OuterPressure

namespace CoreInput

/-!
# Ordinary-case offsets (`outer_pressure.md`, Sections 6 & 7)

When `t > 0` and `l = 0`:
- `highTau j`: 1-indexed tail position (`3D + highTau j`) of high middle rank `j` (0-indexed, `0 ≤ j < m`).
- `crossX j`: crossing offset recurrence (`x_0 = g + u`, `x_j = max(x_{j-1} + 1, D + τ_j - S_j)`).
- `pairX i`: paired offset (`X_i`) for `0 ≤ i < p`.
- `freeLow`: strictly increasing list of unused offsets in `[g + u + 1, 2g + 3e]` for nonurgent lows.
- `ordUnused1`, `ordUnused2`: sorted unused offsets of Rows 1 and 2 for rank-filled common triples.
-/

section OrdinaryOffsets

variable (I : CoreInput)

/-- Number of low active middle tasks `ℓ = a - m`. -/
def lowCnt : Nat := I.a - I.m

/-- High slack `S_j = s_{r - 1 - j}` (0-indexed `j`, clamped to `r - 1`). -/
def highSlack (j : Nat) : Nat :=
  I.s ⟨I.r - 1 - min j (I.r - 1), by have := I.hr; omega⟩

theorem highSlack_anti {j1 j2 : Nat} (h : j1 ≤ j2) :
    I.highSlack j2 ≤ I.highSlack j1 := by
  unfold highSlack
  exact I.hs_sorted _ _ (show I.r - 1 - min j2 (I.r - 1) ≤ I.r - 1 - min j1 (I.r - 1) by omega)

theorem highSlack_ge_K (ht : 0 < I.t) (hl : I.l = 0) {j : Nat} (hj : j < I.m) :
    I.K ≤ I.highSlack j := by
  have hcap := (I.capacity_claim ht hl).2 ⟨j, hj⟩
  have hm_le_r : I.m ≤ I.r := by have := (I.capacity_claim ht hl).1; have := I.a_le_r; omega
  unfold highSlack
  have hfin : (⟨I.r - 1 - min j (I.r - 1), by have := I.hr; omega⟩ : Fin I.r) =
      ⟨I.r - 1 - j, by have := I.hr; omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [hfin]; exact hcap

theorem highSlack_ge_C_add_2a {j : Nat} (hj : j < I.G) :
    I.C + 2 * I.a ≤ I.highSlack j := by
  have hG_le : I.G ≤ I.a := I.G_le_a
  have ha_le : I.a ≤ I.r := I.a_le_r
  have hd_add : I.d + I.a = I.r := by unfold d; omega
  have hidx : I.a - 1 - j < I.a := by omega
  have hiff := (I.large_G_iff ⟨I.a - 1 - j, hidx⟩).mpr (show I.a - I.G ≤ I.a - 1 - j by omega)
  unfold highSlack
  have hfin : (⟨I.r - 1 - min j (I.r - 1), by have := I.hr; omega⟩ : Fin I.r) =
      ⟨I.d + (I.a - 1 - j), by unfold d; omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [hfin]; exact hiff

theorem highSlack_ge_D {j : Nat} (hj : j < I.L) :
    I.D ≤ I.highSlack j := by
  have hL_le : I.L ≤ I.r := I.L_le_r
  unfold highSlack
  exact (I.ge_D_iff_ge_r_sub_L _).mpr (by dsimp only; omega)

/-- 1-indexed tail position `τ_j` of high middle rank `j` (0-indexed, `0 ≤ j < m`). -/
def highTau (j : Nat) : Nat :=
  if 0 < I.p then
    if j < I.f then
      I.q + I.u + (j + 1)
    else if I.G ≤ j then
      I.q + I.u + I.f + (j - I.G + 1)
    else
      I.q + I.J + I.lowCnt + (j - I.h + 1)
  else
    if I.L ≤ j then
      I.q + I.u + (j - I.L + 1)
    else
      I.q + I.u + I.z₀ + (j + 1)

theorem highTau_crossing_pos (hp : 0 < I.p) {j : Nat} (hj : j < I.h) :
    I.highTau j = I.q + I.u + (j + 1) := by
  unfold highTau
  have hf_eq : I.f = min I.G I.h := by unfold f; simp [hp]
  simp only [hp, ↓reduceIte]
  by_cases h1 : j < I.f
  · simp only [h1, ↓reduceIte]
  · have h2 : I.G ≤ j := by omega
    simp only [h1, h2, ↓reduceIte]; omega

theorem highTau_le_Z {j : Nat} (hj : j < I.h) :
    I.highTau j ≤ I.q + I.u + (j + 1) + (if I.p = 0 then I.z₀ else 0) := by
  by_cases hp : 0 < I.p
  · rw [I.highTau_crossing_pos hp hj]
    have hp0 : ¬(I.p = 0) := by omega
    simp only [hp0, ↓reduceIte]; omega
  · have hp0 : I.p = 0 := by omega
    unfold highTau
    simp only [hp0, Nat.lt_irrefl, ↓reduceIte]
    by_cases hL : I.L ≤ j <;> simp only [hL, ↓reduceIte] <;> omega

theorem highTau_paired_early (hp : 0 < I.p) {j : Nat} (hG : I.G ≤ j) (hj : j < I.m) :
    I.highTau j + I.m = I.q + I.u + I.J + (j + 1) := by
  unfold highTau
  have hf_eq : I.f = min I.G I.h := by unfold f; simp [hp]
  have hz_eq : I.z = I.m - I.G := by unfold z; simp [hp]
  have hJ_eq : I.J = I.f + I.z := rfl
  have hnot : ¬(j < I.f) := by omega
  simp only [hp, hnot, hG, ↓reduceIte]; omega

theorem highTau_paired_late (hp : 0 < I.p) {j : Nat} (hh : I.h ≤ j) (hG : j < I.G) :
    I.highTau j = I.q + I.J + I.lowCnt + (j - I.h + 1) := by
  unfold highTau
  have hf_eq : I.f = min I.G I.h := by unfold f; simp [hp]
  have h1 : ¬(j < I.f) := by omega
  have h2 : ¬(I.G ≤ j) := by omega
  simp only [hp, h1, h2, ↓reduceIte]

theorem highTau_le_q_add_a (ht : 0 < I.t) (hl : I.l = 0) {j : Nat} (hj : j < I.m) :
    I.highTau j ≤ I.q + I.a := by
  have hcap := (I.capacity_claim ht hl).1
  unfold m at hcap hj
  unfold highTau lowCnt J f z z₀ m
  by_cases hp : 0 < I.p
  · simp only [hp, ↓reduceIte]
    by_cases h1 : j < min I.G I.h
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : I.G ≤ j
      · simp only [h2, ↓reduceIte]; omega
      · simp only [h2, ↓reduceIte]; omega
  · simp only [hp, ↓reduceIte]
    by_cases h1 : I.L ≤ j
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]; omega

/-- Crossing offset recurrence `x_0 = g + u`, `x_{j+1} = max(x_j + 1, D + τ_j - S_j)`. -/
def crossX (I : CoreInput) : Nat → Nat
  | 0 => I.g + I.u
  | j + 1 => max (I.crossX j + 1) (I.D + I.highTau j - I.highSlack j)

theorem crossX_strict_mono {j1 j2 : Nat} (h : j1 < j2) :
    I.crossX j1 < I.crossX j2 := by
  induction j2 with
  | zero => omega
  | succ k ih =>
    have hstep : I.crossX k < I.crossX (k + 1) := by simp only [crossX]; omega
    by_cases heq : j1 = k
    · subst heq; exact hstep
    · exact Nat.lt_trans (ih (by omega)) hstep

theorem crossX_ge_base (j : Nat) : I.g + I.u + j ≤ I.crossX j := by
  induction j with
  | zero => unfold crossX; omega
  | succ k ih => unfold crossX; omega

/-- Upper bound on `crossX` when `p > 0` and `G < h`: `crossX j ≤ K - m + j`. -/
theorem crossX_le_pos_ltG (ht : 0 < I.t) (hl : I.l = 0) (hp : 0 < I.p) (hGh : I.G < I.h)
    {j : Nat} (hj : j ≤ I.h) :
    I.crossX j ≤ I.K - I.m + j := by
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hJ : I.J = I.m := by unfold J f z m; simp [hp]; omega
  have h2K : I.D + I.q + I.u + I.m ≤ 2 * I.K := by unfold K; rw [hJ]; omega
  induction j with
  | zero =>
    unfold crossX; have hm_def : I.m = I.h + I.p := rfl; omega
  | succ k ih =>
    have hk_ih := ih (by omega)
    have htau := I.highTau_crossing_pos hp (by omega : k < I.h)
    have hS := I.highSlack_ge_K ht hl (by unfold m; omega : k < I.m)
    unfold crossX; rw [htau]; omega

/-- Upper bound on `crossX` when `p > 0` and `h ≤ G`: `crossX j ≤ C - a - (h - j)`. -/
theorem crossX_le_pos_geG (ht : 0 < I.t) (hl : I.l = 0) (hp : 0 < I.p) (hhG : I.h ≤ I.G)
    {j : Nat} (hj : j ≤ I.h) :
    I.crossX j ≤ I.C - I.a - (I.h - j) := by
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have h2C : I.D + I.q ≤ 2 * I.C := by unfold C; omega
  induction j with
  | zero =>
    unfold crossX; have hm_def : I.m = I.h + I.p := rfl; omega
  | succ k ih =>
    have hk_ih := ih (by omega)
    have htau := I.highTau_crossing_pos hp (by omega : k < I.h)
    have hS := I.highSlack_ge_C_add_2a (by omega : k < I.G)
    unfold crossX; rw [htau]; have hm_def : I.m = I.h + I.p := rfl; omega

/-- Upper bound on `crossX` when `p = 0`: `crossX j ≤ K - (h - j)`. -/
theorem crossX_le_zero (ht : 0 < I.t) (hl : I.l = 0) (hp0 : I.p = 0)
    {j : Nat} (hj : j ≤ I.h) :
    I.crossX j ≤ I.K - (I.h - j) := by
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have htq := I.t_add_q_lt_three_r ht
  have hJ : I.J = I.z₀ := by unfold J f z; simp [hp0]
  have h2K : I.D + I.q + I.u + I.z₀ ≤ 2 * I.K := by unfold K; rw [hJ]; omega
  induction j with
  | zero =>
    unfold crossX; have hm_def : I.m = I.h + I.p := rfl; omega
  | succ k ih =>
    have hk_ih := ih (by omega)
    have hS_K := I.highSlack_ge_K ht hl (by unfold m; omega : k < I.m)
    unfold crossX
    unfold highTau
    have hnotp : ¬(0 < I.p) := by omega
    simp only [hnotp, ↓reduceIte]
    by_cases hLk : I.L ≤ k
    · simp only [hLk, ↓reduceIte]
      have hz₀_def : I.z₀ = I.h - I.L := rfl
      omega
    · simp only [hLk, ↓reduceIte]
      have hSD := I.highSlack_ge_D (by omega : k < I.L)
      have hz₀_def : I.z₀ = I.h - I.L := rfl
      have hm_def : I.m = I.h + I.p := rfl
      omega

theorem crossX_le_K (ht : 0 < I.t) (hl : I.l = 0) {j : Nat} (hj : j ≤ I.h) :
    I.crossX j ≤ I.K := by
  by_cases hp : 0 < I.p
  · by_cases hGh : I.G < I.h
    · have := I.crossX_le_pos_ltG ht hl hp hGh hj
      have := (I.capacity_claim ht hl).1; have := I.a_le_r; have := I.hDr
      unfold K m at *; omega
    · have h1 := I.crossX_le_pos_geG ht hl hp (by omega) hj
      have hCK : I.C ≤ I.K := by unfold C K; omega
      omega
  · have := I.crossX_le_zero ht hl (by omega) hj; omega

/-- Recurrence upper bound: `crossX (j + 1) ≤ max (g + u + j + 1) (D + q + u + j + 1 + Z - S_j)`. -/
theorem crossX_le_crossing_rhs {j : Nat} (hj : j < I.h) :
    let Z := if I.p = 0 then I.z₀ else 0
    I.crossX (j + 1) ≤ max (I.g + I.u + (j + 1)) (I.D + I.q + I.u + (j + 1) + Z - I.highSlack j) := by
  induction j with
  | zero =>
    dsimp only; simp only [crossX]
    have htau := I.highTau_le_Z hj
    omega
  | succ k ih =>
    dsimp only at ih ⊢
    have hprev := ih (by omega)
    have htau := I.highTau_le_Z hj
    have hanti := I.highSlack_anti (by omega : k ≤ k + 1)
    change max (I.crossX (k + 1) + 1) (I.D + I.highTau (k + 1) - I.highSlack (k + 1)) ≤ _
    omega

/-- Crossing outer deadline verification: `2D + crossX (j + 1) ≤ E_{a + j}`. -/
theorem crossX_outer_deadline (ht : 0 < I.t) (hl : I.l = 0) (hh : 0 < I.h) (j : Fin I.h) :
    2 * I.D + I.crossX (j.val + 1) ≤
      I.E ⟨I.a + j.val, by have := I.t_le_n; have := I.ordinary_counts hl; omega⟩ := by
  have h1 := I.crossX_le_K ht hl (by omega : j.val + 1 ≤ I.h)
  have h2 := I.crossX_le_crossing_rhs j.isLt
  have h3 := I.crossing_ineq ht hl hh j
  dsimp only at h2 h3
  have hS : I.highSlack j.val =
      I.s ⟨I.r - 1 - j.val, by have := I.a_le_r; have := I.h_le_a_of_l_eq_zero ht hl; omega⟩ := by
    unfold highSlack
    have hhr : j.val ≤ I.r - 1 := by have := I.a_le_r; have := I.h_le_a_of_l_eq_zero ht hl; have := j.isLt; omega
    congr 1; apply Fin.ext; dsimp only; omega
  rw [hS] at h2
  omega

/-- Paired offset `X_i` for 0-indexed `i < p` (corresponding to high rank `j = h + i`). -/
def pairX (i : Nat) : Nat :=
  if I.h + i < I.G then
    I.C - I.a + (i + 1)
  else
    I.K - I.m + (I.h + i + 1)

theorem pairX_strict_mono (ht : 0 < I.t) (hl : I.l = 0) {i1 i2 : Nat}
    (h12 : i1 < i2) (_hi2 : i2 < I.p) :
    I.pairX i1 < I.pairX i2 := by
  have hcap := (I.capacity_claim ht hl).1
  have hCK : I.C ≤ I.K := by unfold C K; omega
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hm_def : I.m = I.h + I.p := rfl
  unfold pairX
  by_cases c1 : I.h + i1 < I.G <;> by_cases c2 : I.h + i2 < I.G
  · simp only [c1, c2, ↓reduceIte]; omega
  · simp only [c1, c2, ↓reduceIte]; omega
  · omega
  · simp only [c1, c2, ↓reduceIte]; omega

theorem pairX_bounds (ht : 0 < I.t) (hl : I.l = 0) {i : Nat} (hi : i < I.p) :
    2 * I.a < I.pairX i ∧
    I.pairX i ≤ I.K ∧
    I.K ≤ I.D - I.e ∧
    I.pairX i ≤ I.highSlack (I.h + i) ∧
    I.D + I.highTau (I.h + i) ≤ I.pairX i + I.highSlack (I.h + i) := by
  have hcap := (I.capacity_claim ht hl).1
  have hord := I.ordinary_counts hl
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have htq := I.t_add_q_lt_three_r ht
  have hp_pos : 0 < I.p := by omega
  have hm_def : I.m = I.h + I.p := rfl
  have hS_K := I.highSlack_ge_K ht hl (by omega : I.h + i < I.m)
  have h2C : I.D + I.q ≤ 2 * I.C := by unfold C; omega
  have h2K : I.D + I.q + I.u + I.J ≤ 2 * I.K := by unfold K; omega
  have hJ_le_m : I.J ≤ I.m := by unfold J f z; simp [hp_pos]; omega
  have hK_le : I.K ≤ I.D - I.e := by unfold K; omega
  have hCK : I.C ≤ I.K := by unfold C K; omega
  unfold pairX
  by_cases hG : I.h + i < I.G
  · simp only [hG, ↓reduceIte]
    have hS_C := I.highSlack_ge_C_add_2a hG
    have htau := I.highTau_le_q_add_a ht hl (by omega : I.h + i < I.m)
    omega
  · simp only [hG, ↓reduceIte]
    have htau := I.highTau_paired_early hp_pos (by omega : I.G ≤ I.h + i) (by omega : I.h + i < I.m)
    omega

/-- Crossing offsets and paired offsets never collide: `crossX h < pairX 0` when `p > 0`. -/
theorem crossX_lt_pairX (ht : 0 < I.t) (hl : I.l = 0) (hp : 0 < I.p) :
    I.crossX I.h < I.pairX 0 := by
  unfold pairX
  by_cases hGh : I.G < I.h
  · have hnot : ¬(I.h + 0 < I.G) := by omega
    simp only [hnot, ↓reduceIte]
    have h1 := I.crossX_le_pos_ltG ht hl hp hGh (Nat.le_refl I.h)
    omega
  · have h1 := I.crossX_le_pos_geG ht hl hp (by omega) (Nat.le_refl I.h)
    by_cases hlt : I.h + 0 < I.G
    · simp only [hlt, ↓reduceIte]; omega
    · simp only [hlt, ↓reduceIte]
      have hcap := (I.capacity_claim ht hl).1
      have hCK : I.C ≤ I.K := by unfold C K; omega
      have hDr := I.hDr
      have ha_le := I.a_le_r
      have hm_def : I.m = I.h + I.p := rfl
      omega

end OrdinaryOffsets

end CoreInput

end Pinwheel.ThreeVisits.OuterPressure
