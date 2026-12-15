import Pinwheel.ThreeVisits.OuterPressure.Capacity

namespace Pinwheel.ThreeVisits.OuterPressure

namespace CoreInput

variable (I : CoreInput)

/-!
# Capacity Claim (Section 4) and Crossing Inequality (Section 5)
(`outer_pressure.md`, zero-search deterministic proofs)
-/

/-- Helper: `h ≤ a` in the ordinary case (`l = 0`). -/
theorem h_le_a_of_l_eq_zero (ht : 0 < I.t) (hl : I.l = 0) : I.h ≤ I.a := by
  have ha : I.a = I.a₀ := I.a_eq_a₀_of_l_eq_zero hl
  unfold h; rw [ha]; exact I.h_le_a₀ ht

/-- Helper: `t + e = a + h`, `2 * e ≤ t`, and `h = 0 ∨ e = 0` when `l = 0`. -/
theorem ordinary_counts (hl : I.l = 0) :
    I.t + I.e = I.a + I.h ∧ 2 * I.e ≤ I.t ∧ (I.h = 0 ∨ I.e = 0) := by
  unfold l e w at hl
  unfold e w h
  omega

/-- Helper: `p ≤ t - 2 * e` when `l = 0` (actually always!). -/
theorem p_le_t_sub_2e : I.p ≤ I.t - 2 * I.e := by
  unfold p
  rcases foldl_max_eq_init_or_mem _ 0 with h0 | hm
  · rw [h0]; exact Nat.zero_le _
  · rcases List.mem_map.mp hm with ⟨j, _, hj⟩
    have := j.isLt; omega

/-- Helper: when `p > 0`, there is a maximizing index `j₀ = 2e + p + y ≤ t`
with `E ⟨j₀ - 1, ...⟩ ≤ 2D + u + y`. -/
theorem exists_p_witness (hp : 0 < I.p) :
    ∃ (y : Nat) (_hj₀ : 2 * I.e + I.p + y ≤ I.t),
      I.E ⟨2 * I.e + I.p + y - 1, by have := I.t_le_n; omega⟩ ≤ 2 * I.D + I.u + y := by
  have hfold := foldl_max_eq_init_or_mem
      ((List.finRange I.t).map (fun j =>
        (j.val + 1) - 2 * I.e - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)))) 0
  rcases hfold with h0 | hm
  · change I.p = 0 at h0; omega
  · rcases List.mem_map.mp hm with ⟨j, _, hj⟩
    change (j.val + 1) - 2 * I.e - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)) = I.p at hj
    have hj_lt := j.isLt
    have hj_ge : 2 * I.e + I.p ≤ j.val + 1 := by omega
    let y := j.val + 1 - (2 * I.e + I.p)
    have hEj : I.E ⟨j.val, by have := I.t_le_n; omega⟩ ≤ 2 * I.D + I.u + y := by omega
    have hidx : (⟨2 * I.e + I.p + y - 1, by have := I.t_le_n; omega⟩ : Fin I.n) =
        ⟨j.val, by have := I.t_le_n; omega⟩ := by
      apply Fin.ext; dsimp only [y]; omega
    exact ⟨y, by omega, hidx ▸ hEj⟩

/-- **Capacity Claim (Section 4)**: In the ordinary case (`t > 0`, `l = 0`),
we have `u + m ≤ a` and every high slack (`r - m ≤ idx < r`) is at least `K`. -/
theorem capacity_claim (ht : 0 < I.t) (hl : I.l = 0) :
    I.u + I.m ≤ I.a ∧
    ∀ j : Fin I.m, I.K ≤ I.s ⟨I.r - 1 - j.val, by have := I.hr; omega⟩ := by
  have ha_eq : I.a = I.a₀ := I.a_eq_a₀_of_l_eq_zero hl
  have hL_le : I.L ≤ I.a := by rw [ha_eq]; exact I.L_le_a₀ ht
  have hh_le_a : I.h ≤ I.a := I.h_le_a_of_l_eq_zero ht hl
  have hord := I.ordinary_counts hl
  have hD_pos := I.hD_pos
  have hr_pos : (0 : Rat) < (I.r : Rat) := rat_natCast_pos I.hr
  have h21r_pos : (0 : Rat) < 21 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
  have h7r_pos : (0 : Rat) < 7 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
  have hu_le : I.u ≤ I.a := I.u_le_a
  have ha_le_r : I.a ≤ I.r := I.a_le_r
  have hd_add_a : I.d + I.a = I.r := by unfold d; omega
  have htq_lt : I.t + I.q < 3 * I.r := I.t_add_q_lt_three_r ht
  -- If `m = 0`, the claim is immediate!
  by_cases hm0 : I.m = 0
  · refine ⟨by omega, fun j => by have := j.isLt; omega⟩
  have hm_pos : 0 < I.m := by omega
  -- Helper: if the claim fails, then either `a - u < m` or `s ⟨r - m, ...⟩ < K`.
  suffices hcap : I.u + I.m ≤ I.a ∧ I.K ≤ I.s ⟨I.r - I.m, by have := I.hr; omega⟩ by
    refine ⟨hcap.1, fun j => ?_⟩
    have hj := j.isLt
    exact Nat.le_trans hcap.2 (I.hs_sorted ⟨I.r - I.m, by omega⟩ ⟨I.r - 1 - j.val, by omega⟩
      (show I.r - I.m ≤ I.r - 1 - j.val by omega))
  apply Classical.byContradiction
  intro hfail
  -- So either `a - u < m` or `s ⟨r - m, ...⟩ < K`.
  have hbad : I.a - I.u < I.m ∨ (∃ hlt : I.r - I.m < I.r, I.s ⟨I.r - I.m, hlt⟩ < I.K) := by
    by_cases h1 : I.u + I.m ≤ I.a
    · right
      refine ⟨by omega, ?_⟩
      apply Classical.byContradiction
      intro hge; exact hfail ⟨h1, by omega⟩
    · left; omega
  have heq6 := I.eq6 hl
  have hW_split : I.W =
      finSum (fun i : Fin (I.d + I.u) => weight I.D (I.s ⟨i.val, by omega⟩)) +
      finSum (fun i : Fin (I.r - (I.d + I.u)) => weight I.D (I.s ⟨I.d + I.u + i.val, by omega⟩)) :=
    finSum_split (by omega : I.d + I.u ≤ I.r) (fun i => weight I.D (I.s i))
  have hrem_len : I.r - (I.d + I.u) = I.a - I.u := by omega
  -- Every non-exceptional remaining task (index `< r - (m - 1)`) has `s_i < K`,
  -- hence `weight D (s_i) ≤ 1 + 2 * (q + u + J) / (21 * r)`.
  have hlow_pt : ∀ (idx : Nat) (h1 : idx < I.r) (h2 : idx + (I.m - 1) < I.r),
      I.d + I.u ≤ idx →
      weight I.D (I.s ⟨idx, h1⟩) ≤ 1 + (2 * ((I.q + I.u + I.J : Nat) : Rat)) / (21 * (I.r : Rat)) := by
    intro idx h1 h2 hge
    have hlt_K : I.s ⟨idx, h1⟩ < I.K := by
      rcases hbad with hlt_m | ⟨hlt_r, hs_lt⟩
      · omega
      · exact Nat.lt_of_le_of_lt
          (I.hs_sorted ⟨idx, h1⟩ ⟨I.r - I.m, hlt_r⟩ (show idx ≤ I.r - I.m by omega)) hs_lt
    have h2s : 2 * I.s ⟨idx, h1⟩ ≤ I.D + (I.q + I.u + I.J) := by unfold K at hlt_K; omega
    exact I.weight_lt_half_add_bound h2s
  -- Split into **No pairs (`p = 0`)** vs **Positive pairs (`p > 0`)**.
  by_cases hp0 : I.p = 0
  · -- **No pairs (`p = 0`)**: `m = h > 0`, `f = 0`, `z = z₀ = h - L`, `J = z₀`, `e = 0`, `t = a + h`.
    have hm_eq_h : I.m = I.h := by unfold m; omega
    have hh_pos : 0 < I.h := by omega
    have he0 : I.e = 0 := by rcases hord.2.2 with h0 | e0 <;> omega
    have ht_eq : I.t = I.a + I.h := by omega
    have hJ_eq : I.J = I.z₀ := by unfold J f z; simp [hp0]
    -- First rule out `h ≤ L`: then all `h` top tasks have `s_i ≥ D`, which exceeds `max(2a, q + a)` and `K`!
    by_cases hhL : I.h ≤ I.L
    · have hz0 : I.z₀ = 0 := by unfold z₀; omega
      have hK_le_D : I.K ≤ I.D := by
        unfold K; rw [hJ_eq, hz0]; have := I.hDr; omega
      have hmax_le_D : max (2 * I.a) (I.q + I.a) ≤ I.D := by have := I.hDr; omega
      have hu_le_sub : I.u + I.L ≤ I.a := by
        by_cases hL0 : I.L = 0
        · omega
        · have hnot : ¬(I.s ⟨I.d + (I.a - I.L), by omega⟩ < max (2 * I.a) (I.q + I.a)) := by
            have hgeD : I.D ≤ I.s ⟨I.d + (I.a - I.L), by omega⟩ :=
              (I.ge_D_iff_ge_r_sub_L ⟨I.d + (I.a - I.L), by omega⟩).mpr (show I.r - I.L ≤ I.d + (I.a - I.L) by omega)
            omega
          have hnot_lt : ¬(I.a - I.L < I.u) := fun hlt => hnot ((I.urgent_iff ⟨I.a - I.L, by omega⟩).mpr hlt)
          omega
      have hs_ge_D : I.D ≤ I.s ⟨I.r - I.m, by omega⟩ :=
        (I.ge_D_iff_ge_r_sub_L ⟨I.r - I.m, by omega⟩).mpr (show I.r - I.L ≤ I.r - I.m by omega)
      exact hfail ⟨by omega, by omega⟩
    · -- `L < h`, so `z₀ = h - L ≥ 1`.
      have hz₀_pos : 0 < I.z₀ := by unfold z₀; omega
      -- Bound each remaining task `idx ∈ [d + u, r - 1]` by:
      --   baseline `1 + 2(q + u + z₀)/(21r)`
      --   plus `(1/2)` if `idx ≥ r - (h - 1)` (at most `h - 1 = L + z₀ - 1` tasks)
      --   plus `(1/2 + q/(3D))` if `idx ≥ r - L` (at most `L` tasks).
      -- Wait: check the 3 regions of `[d + u, r - 1]`:
      --   - `idx < r - (h - 1)`: weight `≤ 1 + 2(q + u + z₀)/(21r)` (by `hlow_pt`)
      --   - `r - (h - 1) ≤ idx < r - L`: `s_idx < D`, so weight `≤ 3/2` (by `weight_le_three_halves`)
      --   - `r - L ≤ idx < r`: weight `≤ 2 + q/(3D)` (by `weight_le_two_add`).
      -- All three are `≤ (1 + 2(q + u + z₀)/(21r)) + (if r - (h - 1) ≤ idx then 1/2 else 0) + (if r - L ≤ idx then 1/2 + q/(3D) else 0)`!
      let base : Rat := 1 + (2 * ((I.q + I.u + I.z₀ : Nat) : Rat)) / (21 * (I.r : Rat))
      let cL : Rat := (1 : Rat) / 2 + (I.q : Rat) / (3 * (I.D : Rat))
      have hbase_ge1 : (1 : Rat) ≤ base := by
        dsimp only [base]
        have hnn := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg : (0 : Rat) ≤ ((I.q + I.u + I.z₀ : Nat) : Rat))) h21r_pos
        have := (Rat.add_le_add_left (c := 1)).mpr hnn
        rwa [Rat.add_zero] at this
      have hhalf_nn : (0 : Rat) ≤ (1 : Rat) / 2 := rat_div_nonneg (by decide) (by decide)
      have h3D_pos : (0 : Rat) < 3 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)
      have hcL_nn : (0 : Rat) ≤ cL :=
        rat_add_le_add hhalf_nn (rat_div_nonneg Rat.natCast_nonneg h3D_pos) |> fun h => by rwa [Rat.zero_add] at h
      have hrem_pt : ∀ i : Fin (I.r - (I.d + I.u)),
          weight I.D (I.s ⟨I.d + I.u + i.val, by omega⟩) ≤
            base + (if I.r - (I.h - 1) ≤ I.d + I.u + i.val then (1 : Rat) / 2 else 0) +
                   (if I.r - I.L ≤ I.d + I.u + i.val then cL else 0) := by
        intro i
        let idx := I.d + I.u + i.val
        have hidx_lt : idx < I.r := by have := i.isLt; omega
        by_cases hL : I.r - I.L ≤ I.d + I.u + i.val
        · have hh1 : I.r - (I.h - 1) ≤ I.d + I.u + i.val := by omega
          simp only [hL, hh1, ↓reduceIte]
          have h1 := I.weight_le_two_add ht ⟨idx, hidx_lt⟩
          have h2 : (2 : Rat) + (I.q : Rat) / (3 * (I.D : Rat)) ≤ base + (1 : Rat) / 2 + cL := by
            dsimp only [cL]
            have h11 : (1 : Rat) + (1 : Rat) / 2 + (1 : Rat) / 2 = 2 := by
              rw [Rat.add_assoc, ← rat_add_div]
              have h11' : ((1 : Rat) + 1) / 2 = 1 := rat_div_eq_of_eq_mul (by decide)
                (by change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((1 : Nat) : Rat) * ((2 : Nat) : Rat)
                    rw [← Rat.natCast_add, ← Rat.natCast_mul])
              rw [h11']
              change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat); rw [← Rat.natCast_add]
            have hstep := (Rat.add_le_add_right (c := (1 : Rat) / 2 + ((1 : Rat) / 2 + (I.q : Rat) / (3 * (I.D : Rat))))).mpr hbase_ge1
            rw [← Rat.add_assoc 1 ((1 : Rat) / 2), ← Rat.add_assoc (1 + (1 : Rat) / 2) ((1 : Rat) / 2), h11] at hstep
            rwa [Rat.add_assoc base]
          exact Rat.le_trans h1 h2
        · simp only [hL, ↓reduceIte, Rat.add_zero]
          by_cases hh1 : I.r - (I.h - 1) ≤ I.d + I.u + i.val
          · simp only [hh1, ↓reduceIte]
            have hltD : ¬(I.D ≤ I.s ⟨idx, hidx_lt⟩) := fun h =>
              hL ((I.ge_D_iff_ge_r_sub_L ⟨idx, hidx_lt⟩).mp h)
            have h1 := I.weight_le_three_halves (by omega : I.s ⟨idx, hidx_lt⟩ ≤ I.D)
            have h32 : (1 : Rat) + (1 : Rat) / 2 = (3 : Rat) / 2 := by
              have h1eq : (1 : Rat) = (2 : Rat) / 2 := (rat_div_eq_of_eq_mul (by decide) (by rw [Rat.one_mul])).symm
              calc (1 : Rat) + (1 : Rat) / 2 = (2 : Rat) / 2 + (1 : Rat) / 2 := by rw [h1eq]
                _ = (2 + 1) / 2 := (rat_add_div 2 1 2).symm
                _ = (3 : Rat) / 2 := by
                  congr 1; change ((2 : Nat) : Rat) + ((1 : Nat) : Rat) = ((3 : Nat) : Rat); rw [← Rat.natCast_add]
            have h2 := (Rat.add_le_add_right (c := (1 : Rat) / 2)).mpr hbase_ge1
            rw [h32] at h2
            exact Rat.le_trans h1 h2
          · simp only [hh1, ↓reduceIte, Rat.add_zero]
            have h1 := hlow_pt idx hidx_lt (by omega) (by omega)
            rwa [hJ_eq] at h1
      have hrem_sum := finSum_le hrem_pt
      rw [finSum_add, finSum_add, finSum_const] at hrem_sum
      -- Helper to bound tail-indicator sum over `Fin (I.r - (I.d + I.u))` by `cap * val`:
      have htail_ind : ∀ (cap : Nat) (val : Rat), 0 ≤ val →
          finSum (fun i : Fin (I.r - (I.d + I.u)) =>
            if I.r - cap ≤ I.d + I.u + i.val then val else 0) ≤ (cap : Rat) * val := by
        intro cap val hval
        let M := I.r - (I.d + I.u)
        let k := (I.r - cap) - (I.d + I.u)
        have hk_le : k ≤ M := by omega
        rw [finSum_split hk_le]
        have hleft : finSum (fun i : Fin k => if I.r - cap ≤ I.d + I.u + i.val then val else 0) = 0 := by
          have h0 : (fun i : Fin k => if I.r - cap ≤ I.d + I.u + i.val then val else 0) = fun _ => 0 := by
            funext i; have hi := i.isLt; have hnot : ¬(I.r - cap ≤ I.d + I.u + i.val) := by omega
            simp [hnot]
          rw [h0, finSum_const, Rat.mul_zero]
        have hright : finSum (fun i : Fin (M - k) =>
            if I.r - cap ≤ I.d + I.u + (k + i.val) then val else 0) ≤ ((M - k : Nat) : Rat) * val := by
          rw [← finSum_const]; apply finSum_le; intro i
          by_cases hc : I.r - cap ≤ I.d + I.u + (k + i.val)
          · simp [hc]
          · simp [hc, hval]
        rw [hleft, Rat.zero_add]
        exact Rat.le_trans hright (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by omega)) hval)
      have h1 := htail_ind (I.h - 1) ((1 : Rat) / 2) hhalf_nn
      have h2 := htail_ind I.L cL hcL_nn
      have hLcL : (I.L : Rat) * cL ≤ (I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21 := by
        dsimp only [cL]; rw [Rat.mul_add]
        have hLq : (I.L : Rat) * ((I.q : Rat) / (3 * (I.D : Rat))) ≤ (I.q : Rat) / 21 :=
          Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le I.L_le_r)
            (rat_div_nonneg Rat.natCast_nonneg h3D_pos)) (I.r_mul_q_div_3D_le I.q)
        exact (Rat.add_le_add_left (c := (I.L : Rat) * ((1 : Rat) / 2))).mpr hLq
      -- Combine `d` and `a - u` using `d + a = r`:
      --   `(3*(d+u)*q)/(7r) + (2*(a-u)*q)/(21r) ≤ 3*q/7`
      --   `(3*d*z₀)/(7r) + (2*(a-u)*z₀)/(21r) ≤ 3*z₀/7`
      --   `(2*(a-u)*u)/(21r) ≤ 2*u/21`.
      have hcomb_r : ∀ (c1 c2 x : Nat), 9 * c1 + 2 * c2 ≤ 9 * I.r →
          (3 * (c1 : Rat) * (x : Rat)) / (7 * (I.r : Rat)) +
          ((c2 : Rat) * ((2 * (x : Rat)) / (21 * (I.r : Rat)))) ≤ (3 * (x : Rat)) / 7 := by
        intro c1 c2 x hle
        have h1 : (3 * (c1 : Rat) * (x : Rat)) / (7 * (I.r : Rat)) =
            (9 * (c1 : Rat) * (x : Rat)) / (21 * (I.r : Rat)) := by
          rw [rat_div_scale (rat_ne_zero_of_pos h7r_pos) (by decide : (3 : Rat) ≠ 0)]
          have hnum : 3 * (3 * (c1 : Rat) * (x : Rat)) = 9 * (c1 : Rat) * (x : Rat) := by
            rw [← Rat.mul_assoc, ← Rat.mul_assoc]
            congr 2; change ((3 : Nat) : Rat) * ((3 : Nat) : Rat) = ((9 : Nat) : Rat); rw [← Rat.natCast_mul]
          have hden : 3 * (7 * (I.r : Rat)) = 21 * (I.r : Rat) := by
            rw [← Rat.mul_assoc]
            congr 1; change ((3 : Nat) : Rat) * ((7 : Nat) : Rat) = ((21 : Nat) : Rat); rw [← Rat.natCast_mul]
          rw [hnum, hden]
        have h2 : (c2 : Rat) * ((2 * (x : Rat)) / (21 * (I.r : Rat))) =
            (2 * (c2 : Rat) * (x : Rat)) / (21 * (I.r : Rat)) := by
          rw [rat_mul_div_assoc, rat_mul_left_comm (c2 : Rat) 2 (x : Rat), ← Rat.mul_assoc]
        rw [h1, h2, ← rat_add_div]
        have hnum : 9 * (c1 : Rat) * (x : Rat) + 2 * (c2 : Rat) * (x : Rat) =
            ((9 * c1 + 2 * c2 : Nat) : Rat) * (x : Rat) := by
          rw [← Rat.add_mul]; congr 1
          simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
        rw [hnum]
        have hstep : ((9 * c1 + 2 * c2 : Nat) : Rat) * (x : Rat) / (21 * (I.r : Rat)) ≤
            ((9 * I.r : Nat) : Rat) * (x : Rat) / (21 * (I.r : Rat)) :=
          rat_div_le_div_of_le_left h21r_pos
            (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le hle) Rat.natCast_nonneg)
        have hcancel : ((9 * I.r : Nat) : Rat) * (x : Rat) / (21 * (I.r : Rat)) = (3 * (x : Rat)) / 7 := by
          have hnum' : ((9 * I.r : Nat) : Rat) * (x : Rat) = (3 * (x : Rat)) * (3 * (I.r : Rat)) := by
            rw [Rat.natCast_mul]
            have h9 : ((9 : Nat) : Rat) = 3 * 3 := by
              change ((9 : Nat) : Rat) = ((3 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul]
            rw [h9, Rat.mul_assoc 3 3, rat_mul_right_comm 3 (3 * (I.r : Rat)) (x : Rat)]
          have hden' : 21 * (I.r : Rat) = 7 * (3 * (I.r : Rat)) := by
            rw [← Rat.mul_assoc]; congr 1
            change ((21 : Nat) : Rat) = ((7 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul]
          rw [hnum', hden', rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos (Rat.mul_pos (by decide) hr_pos))]
        rwa [hcancel] at hstep
      -- Expand `(a - u) * base` into `(a - u) + (a - u)*(2q/(21r)) + (a - u)*(2u/(21r)) + (a - u)*(2z₀/(21r))`.
      have hbase_exp : ((I.r - (I.d + I.u) : Nat) : Rat) * base =
          ((I.a - I.u : Nat) : Rat) +
          ((I.a - I.u : Nat) : Rat) * ((2 * (I.q : Rat)) / (21 * (I.r : Rat))) +
          ((I.a - I.u : Nat) : Rat) * ((2 * (I.u : Rat)) / (21 * (I.r : Rat))) +
          ((I.a - I.u : Nat) : Rat) * ((2 * (I.z₀ : Rat)) / (21 * (I.r : Rat))) := by
        rw [hrem_len]; dsimp only [base]
        have hsum3 : (2 * ((I.q + I.u + I.z₀ : Nat) : Rat)) / (21 * (I.r : Rat)) =
            (2 * (I.q : Rat)) / (21 * (I.r : Rat)) +
            (2 * (I.u : Rat)) / (21 * (I.r : Rat)) +
            (2 * (I.z₀ : Rat)) / (21 * (I.r : Rat)) := by
          simp only [Rat.natCast_add, Rat.mul_add, rat_add_div]
        rw [hsum3, Rat.mul_add, Rat.mul_one, Rat.mul_add, Rat.mul_add, ← Rat.add_assoc, ← Rat.add_assoc]
      have hu_term : ((I.a - I.u : Nat) : Rat) * ((2 * (I.u : Rat)) / (21 * (I.r : Rat))) ≤
          (2 * (I.u : Rat)) / 21 := by
        have hstep : ((I.a - I.u : Nat) : Rat) * ((2 * (I.u : Rat)) / (21 * (I.r : Rat))) ≤
            (I.r : Rat) * ((2 * (I.u : Rat)) / (21 * (I.r : Rat))) :=
          Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by omega))
            (rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) h21r_pos)
        have hc : (I.r : Rat) * ((2 * (I.u : Rat)) / (21 * (I.r : Rat))) = (2 * (I.u : Rat)) / 21 := by
          rw [rat_mul_div_assoc, Rat.mul_comm (I.r : Rat), rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos hr_pos)]
        rwa [hc] at hstep
      have hq_comb := hcomb_r (I.d + I.u) (I.a - I.u) I.q (by omega)
      have hz_comb := hcomb_r I.d (I.a - I.u) I.z₀ (by omega)
      -- Combine with `eq2` and clear denominator `84` to `Nat` + `omega`!
      have hcomb : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) ≤
          (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
          ((I.a - I.u : Nat) : Rat) + (2 * (I.u : Rat)) / 21 +
          ((I.h - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
          ((I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21) := by
        have hW := I.eq2 ht
        rw [hW_split] at hW
        rw [hbase_exp] at hrem_sum
        have hrem_ub := Rat.le_trans hrem_sum
          (rat_add_le_add
            (rat_add_le_add Rat.le_refl h1)
            (Rat.le_trans h2 hLcL))
        have htot := Rat.le_trans hW (rat_add_le_add heq6 hrem_ub)
        -- Reassociate to group `hq_comb`, `hz_comb`, `hu_term`.
        have hre :
            ((2 * (I.u : Rat)) / 3 +
              (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
              (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat))) +
            (((I.a - I.u : Nat) : Rat) +
              ((I.a - I.u : Nat) : Rat) * ((2 * (I.q : Rat)) / (21 * (I.r : Rat))) +
              ((I.a - I.u : Nat) : Rat) * ((2 * (I.u : Rat)) / (21 * (I.r : Rat))) +
              ((I.a - I.u : Nat) : Rat) * ((2 * (I.z₀ : Rat)) / (21 * (I.r : Rat))) +
              ((I.h - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
              ((I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21)) =
            (2 * (I.u : Rat)) / 3 +
            ((3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
              ((I.a - I.u : Nat) : Rat) * ((2 * (I.q : Rat)) / (21 * (I.r : Rat)))) +
            ((3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) +
              ((I.a - I.u : Nat) : Rat) * ((2 * (I.z₀ : Rat)) / (21 * (I.r : Rat)))) +
            ((I.a - I.u : Nat) : Rat) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.u : Rat)) / (21 * (I.r : Rat))) +
            ((I.h - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
            ((I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21) := by
          ac_rfl
        rw [hre] at htot
        have hub :
            (2 * (I.u : Rat)) / 3 +
            ((3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
              ((I.a - I.u : Nat) : Rat) * ((2 * (I.q : Rat)) / (21 * (I.r : Rat)))) +
            ((3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) +
              ((I.a - I.u : Nat) : Rat) * ((2 * (I.z₀ : Rat)) / (21 * (I.r : Rat)))) +
            ((I.a - I.u : Nat) : Rat) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.u : Rat)) / (21 * (I.r : Rat))) +
            ((I.h - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
            ((I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21) ≤
            (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
            ((I.a - I.u : Nat) : Rat) + (2 * (I.u : Rat)) / 21 +
            ((I.h - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
            ((I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21) :=
          rat_add_le_add
            (rat_add_le_add
              (rat_add_le_add
                (rat_add_le_add
                  (rat_add_le_add
                    ((Rat.add_le_add_left (c := (2 * (I.u : Rat)) / 3)).mpr hq_comb)
                    hz_comb)
                  Rat.le_refl)
                hu_term)
              Rat.le_refl)
            Rat.le_refl
        exact Rat.le_trans htot hub
      have hmul := Rat.mul_le_mul_of_nonneg_right hcomb (by decide : (0 : Rat) ≤ 84)
      have hL84 : ((I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat)) * 84 = ((84 * I.t + 63 * I.q : Nat) : Rat) := by
        rw [Rat.add_mul, Rat.mul_comm (I.t : Rat) 84, rat_mul_right_comm]
        have h63 : (3 : Rat) / 4 * 84 = 63 := rat_nat_div_mul (a := 3) (b := 4) (c := 84) (d := 63) (by omega) rfl
        rw [h63]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
      have hR84 : ((2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
          ((I.a - I.u : Nat) : Rat) + (2 * (I.u : Rat)) / 21 +
          ((I.h - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
          ((I.L : Rat) * ((1 : Rat) / 2) + (I.q : Rat) / 21)) * 84 =
          ((56 * I.u + 36 * I.q + 36 * I.z₀ + 84 * (I.a - I.u) + 8 * I.u +
            42 * (I.h - 1) + (42 * I.L + 4 * I.q) : Nat) : Rat) := by
        simp only [Rat.add_mul]
        have t1 : (2 * (I.u : Rat)) / 3 * 84 = 56 * (I.u : Rat) := by
          rw [Rat.mul_comm 2 (I.u : Rat), ← rat_mul_div_assoc, Rat.mul_assoc]
          have h56 : (2 : Rat) / 3 * 84 = 56 := rat_nat_div_mul (a := 2) (b := 3) (c := 84) (d := 56) (by omega) rfl
          rw [h56, Rat.mul_comm]
        have t2 : (3 * (I.q : Rat)) / 7 * 84 = 36 * (I.q : Rat) := by
          rw [Rat.mul_comm 3 (I.q : Rat), ← rat_mul_div_assoc, Rat.mul_assoc]
          have h36 : (3 : Rat) / 7 * 84 = 36 := rat_nat_div_mul (a := 3) (b := 7) (c := 84) (d := 36) (by omega) rfl
          rw [h36, Rat.mul_comm]
        have t3 : (3 * (I.z₀ : Rat)) / 7 * 84 = 36 * (I.z₀ : Rat) := by
          rw [Rat.mul_comm 3 (I.z₀ : Rat), ← rat_mul_div_assoc, Rat.mul_assoc]
          have h36 : (3 : Rat) / 7 * 84 = 36 := rat_nat_div_mul (a := 3) (b := 7) (c := 84) (d := 36) (by omega) rfl
          rw [h36, Rat.mul_comm]
        have t4 : ((I.a - I.u : Nat) : Rat) * 84 = 84 * ((I.a - I.u : Nat) : Rat) := Rat.mul_comm _ _
        have t5 : (2 * (I.u : Rat)) / 21 * 84 = 8 * (I.u : Rat) := by
          rw [Rat.mul_comm 2 (I.u : Rat), ← rat_mul_div_assoc, Rat.mul_assoc]
          have h8 : (2 : Rat) / 21 * 84 = 8 := rat_nat_div_mul (a := 2) (b := 21) (c := 84) (d := 8) (by omega) rfl
          rw [h8, Rat.mul_comm]
        have t6 : ((I.h - 1 : Nat) : Rat) * ((1 : Rat) / 2) * 84 = 42 * ((I.h - 1 : Nat) : Rat) := by
          rw [Rat.mul_assoc]
          have h42 : (1 : Rat) / 2 * 84 = 42 := rat_nat_div_mul (a := 1) (b := 2) (c := 84) (d := 42) (by omega) rfl
          rw [h42, Rat.mul_comm]
        have t7 : (I.L : Rat) * ((1 : Rat) / 2) * 84 = 42 * (I.L : Rat) := by
          rw [Rat.mul_assoc]
          have h42 : (1 : Rat) / 2 * 84 = 42 := rat_nat_div_mul (a := 1) (b := 2) (c := 84) (d := 42) (by omega) rfl
          rw [h42, Rat.mul_comm]
        have t8 : (I.q : Rat) / 21 * 84 = 4 * (I.q : Rat) := by
          have h4 : (1 : Rat) / 21 * 84 = 4 := rat_nat_div_mul (a := 1) (b := 21) (c := 84) (d := 4) (by omega) rfl
          rw [← Rat.mul_one (I.q : Rat), ← rat_mul_div_assoc, Rat.mul_assoc, h4, Rat.mul_comm, Rat.mul_one]
        rw [t1, t2, t3, t4, t5, t6, t7, t8]
        simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
      rw [hL84, hR84] at hmul
      have hnat : 84 * I.t + 63 * I.q ≤
          56 * I.u + 36 * I.q + 36 * I.z₀ + 84 * (I.a - I.u) + 8 * I.u +
          42 * (I.h - 1) + (42 * I.L + 4 * I.q) := by
        exact_mod_cast hmul
      have hz₀_def : I.z₀ = I.h - I.L := rfl
      omega
  · -- **Positive pairs (`p > 0`)**:
    have hp_pos : 0 < I.p := by omega
    rcases I.exists_p_witness hp_pos with ⟨y, hj₀_le_t, hEj₀⟩
    let j₀ := 2 * I.e + I.p + y
    have hj₀_pos : 0 < j₀ := by omega
    have h4D_pos : (0 : Rat) < 4 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)
    let η : Rat := (3 * ((I.u + y : Nat) : Rat)) / (4 * (I.D : Rat))
    have hη_nn : 0 ≤ η := rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) h4D_pos
    -- Equation `(8)`: `t + (3/4)*q + j₀ * (1/2 - η) ≤ W`.
    have heq8 : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (j₀ : Rat) * ((1 : Rat) / 2 - η) ≤ I.W := by
      apply I.weight_sum_lower_bound ht hj₀_le_t ((1 : Rat) / 2 - η)
      intro j
      have hj_lt : j.val < j₀ := j.isLt
      have hEj_le : I.E ⟨j.val, by have := I.t_le_n; omega⟩ ≤ 2 * I.D + (I.u + y) := by
        have hsort := I.hE_sorted ⟨j.val, by have := I.t_le_n; omega⟩
          ⟨j₀ - 1, by have := I.t_le_n; omega⟩ (show j.val ≤ j₀ - 1 by omega)
        have hfin : (⟨j₀ - 1, by have := I.t_le_n; omega⟩ : Fin I.n) =
            ⟨2 * I.e + I.p + y - 1, by have := I.t_le_n; omega⟩ := by apply Fin.ext; rfl
        rw [hfin] at hsort
        omega
      have hEj_pos : 0 < I.E ⟨j.val, by have := I.t_le_n; omega⟩ := by
        have := I.hE_ge_2D ⟨j.val, by have := I.t_le_n; omega⟩; omega
      have hstep1 := rat_div_le_div_of_le_right
        (Rat.mul_nonneg (by decide) Rat.natCast_nonneg : (0 : Rat) ≤ 3 * (I.D : Rat))
        (rat_natCast_pos hEj_pos) (rat_natCast_le hEj_le)
      have hstep2 := I.threeD_div_twoD_add_ge (I.u + y)
      have h12 : (1 : Rat) + ((1 : Rat) / 2 - η) = (3 : Rat) / 2 - η := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc]
        congr 1
        have h1eq : (1 : Rat) = (2 : Rat) / 2 := (rat_div_eq_of_eq_mul (by decide) (by rw [Rat.one_mul])).symm
        calc (1 : Rat) + (1 : Rat) / 2 = (2 : Rat) / 2 + (1 : Rat) / 2 := by rw [h1eq]
          _ = (2 + 1) / 2 := (rat_add_div 2 1 2).symm
          _ = (3 : Rat) / 2 := by
            congr 1; change ((2 : Nat) : Rat) + ((1 : Nat) : Rat) = ((3 : Nat) : Rat); rw [← Rat.natCast_add]
      rw [h12]
      exact Rat.le_trans hstep2 hstep1
    -- Every middle slack satisfies `s_i ≤ D + (u + y)` since `D + s_i ≤ E_{j₀ - 1} ≤ 2D + u + y`.
    have hs_le_Duy : ∀ i : Fin I.r, I.s i ≤ I.D + (I.u + y) := by
      intro i
      have hmid := I.hmid_le_E i ⟨2 * I.e + I.p + y - 1, by have := I.t_le_n; omega⟩
      omega
    -- Cap the number of exceptional tasks at `m' = min (m - 1) (a - u) ≤ a`.
    let m' := min (I.m - 1) (I.a - I.u)
    let k₁ := min m' I.G
    let k₂ := m' - k₁
    have hm'_le_a : m' ≤ I.a := by omega
    have hm'_le_m1 : m' ≤ I.m - 1 := by omega
    have hm'_le_au : m' ≤ I.a - I.u := by omega
    have hk₁_le_m' : k₁ ≤ m' := by omega
    have hk₁_le_G : k₁ ≤ I.G := by omega
    have hz_eq : I.z = I.m - I.G := by unfold z; simp [hp_pos]
    have hf_eq : I.f = min I.G I.h := by unfold f; simp [hp_pos]
    have hf_le_h : I.f ≤ I.h := by omega
    have hJ_eq : I.J = I.f + I.z := rfl
    let base : Rat := 1 + (2 * ((I.q + I.u + I.J : Nat) : Rat)) / (21 * (I.r : Rat))
    have hbase_ge1 : (1 : Rat) ≤ base := by
      dsimp only [base]
      have hnn := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg : (0 : Rat) ≤ ((I.q + I.u + I.J : Nat) : Rat))) h21r_pos
      have := (Rat.add_le_add_left (c := 1)).mpr hnn
      rwa [Rat.add_zero] at this
    have hbase_ge_q : 1 + (2 * (I.q : Rat)) / (21 * (I.r : Rat)) ≤ base := by
      dsimp only [base]
      apply (Rat.add_le_add_left (c := 1)).mpr
      exact rat_div_le_div_of_le_left h21r_pos
        (Rat.mul_le_mul_of_nonneg_left (rat_natCast_le (by omega)) (by decide))
    have h825_nn : (0 : Rat) ≤ (8 : Rat) / 25 := rat_div_nonneg (by decide) (by decide)
    have hhalf_η_nn : (0 : Rat) ≤ (1 : Rat) / 2 + η := by
      have h := rat_add_le_add (rat_div_nonneg (by decide) (by decide) : (0 : Rat) ≤ (1 : Rat) / 2) hη_nn
      rwa [Rat.zero_add] at h
    -- Pointwise bound on `[d + u, r - 1]`:
    have hrem_pt : ∀ i : Fin (I.r - (I.d + I.u)),
        weight I.D (I.s ⟨I.d + I.u + i.val, by omega⟩) ≤
          base +
          (if I.r - m' ≤ I.d + I.u + i.val ∧ I.d + I.u + i.val < I.r - k₁ then (8 : Rat) / 25 else 0) +
          (if I.r - k₁ ≤ I.d + I.u + i.val then (1 : Rat) / 2 + η else 0) := by
      intro i
      let idx := I.d + I.u + i.val
      have hidx_lt : idx < I.r := by have := i.isLt; omega
      by_cases hk1 : I.r - k₁ ≤ I.d + I.u + i.val
      · have hnot : ¬(I.r - m' ≤ I.d + I.u + i.val ∧ I.d + I.u + i.val < I.r - k₁) := by omega
        simp only [hk1, hnot, ↓reduceIte, Rat.add_zero]
        have h1 := I.weight_le_three_halves_add (hs_le_Duy ⟨idx, hidx_lt⟩)
        have h2 : (3 : Rat) / 2 + η ≤ base + ((1 : Rat) / 2 + η) := by
          have hstep := (Rat.add_le_add_right (c := (1 : Rat) / 2 + η)).mpr hbase_ge1
          rw [← Rat.add_assoc 1 ((1 : Rat) / 2)] at hstep
          have h32 : (1 : Rat) + (1 : Rat) / 2 = (3 : Rat) / 2 := by
            have h1eq : (1 : Rat) = (2 : Rat) / 2 := (rat_div_eq_of_eq_mul (by decide) (by rw [Rat.one_mul])).symm
            calc (1 : Rat) + (1 : Rat) / 2 = (2 : Rat) / 2 + (1 : Rat) / 2 := by rw [h1eq]
              _ = (2 + 1) / 2 := (rat_add_div 2 1 2).symm
              _ = (3 : Rat) / 2 := by
                congr 1; change ((2 : Nat) : Rat) + ((1 : Nat) : Rat) = ((3 : Nat) : Rat); rw [← Rat.natCast_add]
          rwa [h32] at hstep
        exact Rat.le_trans h1 h2
      · simp only [hk1, ↓reduceIte, Rat.add_zero]
        by_cases hm'c : I.r - m' ≤ I.d + I.u + i.val
        · have hcond : I.r - m' ≤ I.d + I.u + i.val ∧ I.d + I.u + i.val < I.r - k₁ := ⟨hm'c, by omega⟩
          simp only [hcond]
          -- Since `idx < r - k₁` and `idx ≥ r - m'`, we must have `k₁ = G` and `idx < r - G`, so `s_idx < C + 2a`!
          have hltG : idx < I.r - I.G := by omega
          have hs_lt : I.s ⟨idx, hidx_lt⟩ < I.C + 2 * I.a := by
            apply Classical.byContradiction; intro hge
            have hidx_a : idx - I.d < I.a := by omega
            have hge' : I.C + 2 * I.a ≤ I.s ⟨I.d + (idx - I.d), by omega⟩ := by
              have hfin : (⟨I.d + (idx - I.d), by omega⟩ : Fin I.r) = ⟨idx, hidx_lt⟩ := by
                apply Fin.ext; dsimp only; omega
              rw [hfin]; omega
            have hG_ge := (I.large_G_iff ⟨idx - I.d, hidx_a⟩).mp hge'
            dsimp only at hG_ge
            have hG_le := I.G_le_a
            have hd_le : I.d ≤ idx := by omega
            omega
          have h1 := I.weight_lt_C_add_2a_bound hs_lt
          have h2 : 1 + (8 : Rat) / 25 + (2 * (I.q : Rat)) / (21 * (I.r : Rat)) ≤ base + (8 : Rat) / 25 := by
            have hre : 1 + (8 : Rat) / 25 + (2 * (I.q : Rat)) / (21 * (I.r : Rat)) =
                (1 + (2 * (I.q : Rat)) / (21 * (I.r : Rat))) + (8 : Rat) / 25 := by ac_rfl
            rw [hre]
            exact (Rat.add_le_add_right (c := (8 : Rat) / 25)).mpr hbase_ge_q
          exact Rat.le_trans h1 h2
        · have hnot : ¬(I.r - m' ≤ I.d + I.u + i.val ∧ I.d + I.u + i.val < I.r - k₁) := fun h => hm'c h.1
          simp only [hnot, ↓reduceIte, Rat.add_zero]
          -- Since `idx < r - m'` and `idx ≥ d + u = r - (a - u)`, we have `m' < a - u`, so `m' = m - 1`!
          exact hlow_pt idx hidx_lt (by omega) (by omega)
    have hrem_sum := finSum_le hrem_pt
    rw [finSum_add, finSum_add, finSum_const] at hrem_sum
    -- Bound the two indicator sums by `k₂ * (8/25)` and `k₁ * (1/2 + η)`.
    have hsum_k2 : finSum (fun i : Fin (I.r - (I.d + I.u)) =>
        if I.r - m' ≤ I.d + I.u + i.val ∧ I.d + I.u + i.val < I.r - k₁ then (8 : Rat) / 25 else 0) ≤
        (k₂ : Rat) * ((8 : Rat) / 25) := by
      let M := I.r - (I.d + I.u)
      let p1 := M - m'
      let p2 := M - k₁
      have hp1 : p1 ≤ p2 := by omega
      have hp2 : p2 ≤ M := by omega
      rw [finSum_split hp2, finSum_split hp1]
      have hleft : finSum (fun i : Fin p1 =>
          if I.r - m' ≤ I.d + I.u + i.val ∧ I.d + I.u + i.val < I.r - k₁ then (8 : Rat) / 25 else 0) = 0 := by
        have h0 : (fun i : Fin p1 =>
            if I.r - m' ≤ I.d + I.u + i.val ∧ I.d + I.u + i.val < I.r - k₁ then (8 : Rat) / 25 else 0) = fun _ => 0 := by
          funext i; have hi := i.isLt
          have hnot : ¬(I.r - m' ≤ I.d + I.u + i.val ∧ I.d + I.u + i.val < I.r - k₁) := by omega
          simp only [hnot, ↓reduceIte]
        rw [h0, finSum_const, Rat.mul_zero]
      have hright : finSum (fun i : Fin (M - p2) =>
          if I.r - m' ≤ I.d + I.u + (p2 + i.val) ∧ I.d + I.u + (p2 + i.val) < I.r - k₁ then (8 : Rat) / 25 else 0) = 0 := by
        have h0 : (fun i : Fin (M - p2) =>
            if I.r - m' ≤ I.d + I.u + (p2 + i.val) ∧ I.d + I.u + (p2 + i.val) < I.r - k₁ then (8 : Rat) / 25 else 0) = fun _ => 0 := by
          funext i
          have hnot : ¬(I.r - m' ≤ I.d + I.u + (p2 + i.val) ∧ I.d + I.u + (p2 + i.val) < I.r - k₁) := by omega
          simp only [hnot, ↓reduceIte]
        rw [h0, finSum_const, Rat.mul_zero]
      have hmid : finSum (fun i : Fin (p2 - p1) =>
          if I.r - m' ≤ I.d + I.u + (p1 + i.val) ∧ I.d + I.u + (p1 + i.val) < I.r - k₁ then (8 : Rat) / 25 else 0) ≤
          ((p2 - p1 : Nat) : Rat) * ((8 : Rat) / 25) := by
        rw [← finSum_const]; apply finSum_le; intro i
        split
        · exact Rat.le_refl
        · exact h825_nn
      rw [hleft, Rat.zero_add, hright, Rat.add_zero]
      exact Rat.le_trans hmid (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by omega)) h825_nn)
    have hsum_k1 : finSum (fun i : Fin (I.r - (I.d + I.u)) =>
        if I.r - k₁ ≤ I.d + I.u + i.val then (1 : Rat) / 2 + η else 0) ≤
        (k₁ : Rat) * ((1 : Rat) / 2 + η) := by
      let M := I.r - (I.d + I.u)
      let p2 := M - k₁
      have hp2 : p2 ≤ M := by omega
      rw [finSum_split hp2]
      have hleft : finSum (fun i : Fin p2 =>
          if I.r - k₁ ≤ I.d + I.u + i.val then (1 : Rat) / 2 + η else 0) = 0 := by
        have h0 : (fun i : Fin p2 =>
            if I.r - k₁ ≤ I.d + I.u + i.val then (1 : Rat) / 2 + η else 0) = fun _ => 0 := by
          funext i; have hi := i.isLt; have hnot : ¬(I.r - k₁ ≤ I.d + I.u + i.val) := by omega
          simp [hnot]
        rw [h0, finSum_const, Rat.mul_zero]
      have hright : finSum (fun i : Fin (M - p2) =>
          if I.r - k₁ ≤ I.d + I.u + (p2 + i.val) then (1 : Rat) / 2 + η else 0) ≤
          ((M - p2 : Nat) : Rat) * ((1 : Rat) / 2 + η) := by
        rw [← finSum_const]; apply finSum_le; intro i
        split
        · exact Rat.le_refl
        · exact hhalf_η_nn
      rw [hleft, Rat.zero_add]
      exact Rat.le_trans hright (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by omega)) hhalf_η_nn)
    -- Combine `k₂ * (8/25) + k₁ * (1/2 + η) + (9/50) * (z - 1) ≤ (m - 1) * (1/2) + m' * η`.
    have hk12_bound : (k₂ : Rat) * ((8 : Rat) / 25) + (k₁ : Rat) * ((1 : Rat) / 2 + η) +
        ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat) ≤
        ((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) + (m' : Rat) * η := by
      rw [Rat.mul_add (k₁ : Rat) ((1 : Rat) / 2) η]
      have hη_le : (k₁ : Rat) * η ≤ (m' : Rat) * η :=
        Rat.mul_le_mul_of_nonneg_right (rat_natCast_le hk₁_le_m') hη_nn
      have hconst_le : (k₂ : Rat) * ((8 : Rat) / 25) + (k₁ : Rat) * ((1 : Rat) / 2) +
          ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat) ≤
          ((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) := by
        -- Clear denominator `50` to `Nat`: `16 * k₂ + 25 * k₁ + 9 * (z - 1) ≤ 25 * (m - 1)`!
        have hnat : 16 * k₂ + 25 * k₁ + 9 * (I.z - 1) ≤ 25 * (I.m - 1) := by omega
        have hrat : ((16 * k₂ + 25 * k₁ + 9 * (I.z - 1) : Nat) : Rat) ≤ ((25 * (I.m - 1) : Nat) : Rat) :=
          rat_natCast_le hnat
        have h50_pos : (0 : Rat) < 50 := by decide
        have hL50 : ((k₂ : Rat) * ((8 : Rat) / 25) + (k₁ : Rat) * ((1 : Rat) / 2) +
            ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat)) * 50 =
            ((16 * k₂ + 25 * k₁ + 9 * (I.z - 1) : Nat) : Rat) := by
          simp only [Rat.add_mul]
          have t1 : (k₂ : Rat) * ((8 : Rat) / 25) * 50 = 16 * (k₂ : Rat) := by
            rw [Rat.mul_assoc]
            have h16 : (8 : Rat) / 25 * 50 = 16 := rat_nat_div_mul (a := 8) (b := 25) (c := 50) (d := 16) (by omega) rfl
            rw [h16, Rat.mul_comm]
          have t2 : (k₁ : Rat) * ((1 : Rat) / 2) * 50 = 25 * (k₁ : Rat) := by
            rw [Rat.mul_assoc]
            have h25 : (1 : Rat) / 2 * 50 = 25 := rat_nat_div_mul (a := 1) (b := 2) (c := 50) (d := 25) (by omega) rfl
            rw [h25, Rat.mul_comm]
          have t3 : (9 : Rat) / 50 * ((I.z - 1 : Nat) : Rat) * 50 = 9 * ((I.z - 1 : Nat) : Rat) := by
            rw [rat_mul_right_comm]
            have h9 : (9 : Rat) / 50 * 50 = 9 := rat_nat_div_mul (a := 9) (b := 50) (c := 50) (d := 9) (by omega) rfl
            rw [h9]
          rw [t1, t2, t3]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
        have hR50 : ((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) * 50 = ((25 * (I.m - 1) : Nat) : Rat) := by
          rw [Rat.mul_assoc]
          have h25 : (1 : Rat) / 2 * 50 = 25 := rat_nat_div_mul (a := 1) (b := 2) (c := 50) (d := 25) (by omega) rfl
          rw [h25, Rat.mul_comm, Rat.natCast_mul]; rfl
        rw [← hL50, ← hR50] at hrat
        have hdiv := rat_div_le_div_of_le_left h50_pos hrat
        rwa [rat_mul_div_cancel_right (rat_ne_zero_of_pos h50_pos),
             rat_mul_div_cancel_right (rat_ne_zero_of_pos h50_pos)] at hdiv
      have hre : (k₂ : Rat) * ((8 : Rat) / 25) + ((k₁ : Rat) * ((1 : Rat) / 2) + (k₁ : Rat) * η) +
          ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat) =
          ((k₂ : Rat) * ((8 : Rat) / 25) + (k₁ : Rat) * ((1 : Rat) / 2) +
            ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat)) + (k₁ : Rat) * η := by ac_rfl
      rw [hre]
      exact rat_add_le_add hconst_le hη_le
    -- Bound `(m' + j₀) * η ≤ (3/14)*u + (3*a/(28*r))*h + (9/28)*y`.
    have hη_tot : ((m' + j₀ : Nat) : Rat) * η ≤
        (3 * (I.u : Rat)) / 14 + (3 * (I.a : Rat) * (I.h : Rat)) / (28 * (I.r : Rat)) + (9 * (y : Rat)) / 28 := by
      have h28r_pos : (0 : Rat) < 28 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
      have hm'j₀ : m' + j₀ ≤ 2 * I.a + I.h := by omega
      have h4D_ge : 28 * (I.r : Rat) ≤ 4 * (I.D : Rat) := by
        have hnat : 28 * I.r ≤ 4 * I.D := by have := I.hDr; omega
        have hrat : ((28 * I.r : Nat) : Rat) ≤ ((4 * I.D : Nat) : Rat) := rat_natCast_le hnat
        rw [Rat.natCast_mul, Rat.natCast_mul] at hrat
        exact hrat
      have hstep1 : ((m' + j₀ : Nat) : Rat) * η ≤
          ((2 * I.a + I.h : Nat) : Rat) * ((3 * ((I.u + y : Nat) : Rat)) / (28 * (I.r : Rat))) :=
        Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le hm'j₀) hη_nn)
          (Rat.mul_le_mul_of_nonneg_left
            (rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) h28r_pos h4D_ge)
            Rat.natCast_nonneg)
      rw [rat_mul_div_assoc ((2 * I.a + I.h : Nat) : Rat)] at hstep1
      -- Prove numerator inequality in `Nat`: `(2a + h) * (3 * (u + y)) ≤ 6*r*u + 3*a*h + 9*r*y`.
      have hnum_nat : (2 * I.a + I.h) * (3 * (I.u + y)) ≤ 6 * I.r * I.u + 3 * I.a * I.h + 9 * I.r * y := by
        have h1 : 6 * I.a * I.u ≤ 6 * I.r * I.u := Nat.mul_le_mul_right I.u (by omega)
        have h2 : 3 * I.h * I.u ≤ 3 * I.a * I.h := by
          have := Nat.mul_le_mul_left (3 * I.h) hu_le
          rw [Nat.mul_comm (3 * I.h) I.a] at this
          have h3 : I.a * (3 * I.h) = 3 * I.a * I.h := by
            rw [← Nat.mul_assoc, Nat.mul_comm I.a 3]
          omega
        have h3 : (2 * I.a + I.h) * (3 * y) ≤ 9 * I.r * y := by
          have ha_h : 2 * I.a + I.h ≤ 3 * I.r := by omega
          have := Nat.mul_le_mul_right (3 * y) ha_h
          have h3r : 3 * I.r * (3 * y) = 9 * I.r * y := by
            calc 3 * I.r * (3 * y) = (3 * 3) * I.r * y := by ac_rfl
              _ = 9 * I.r * y := rfl
          omega
        have hexp : (2 * I.a + I.h) * (3 * (I.u + y)) =
            6 * I.a * I.u + 3 * I.h * I.u + (2 * I.a + I.h) * (3 * y) := by
          rw [Nat.mul_add 3 I.u y, Nat.mul_add, Nat.add_mul (2 * I.a) I.h (3 * I.u)]
          have t1 : 2 * I.a * (3 * I.u) = 6 * I.a * I.u := by
            calc 2 * I.a * (3 * I.u) = (2 * 3) * I.a * I.u := by ac_rfl
              _ = 6 * I.a * I.u := rfl
          have t2 : I.h * (3 * I.u) = 3 * I.h * I.u := by ac_rfl
          omega
        omega
      have hnum_rat : ((2 * I.a + I.h : Nat) : Rat) * (3 * ((I.u + y : Nat) : Rat)) ≤
          ((6 * I.r * I.u + 3 * I.a * I.h + 9 * I.r * y : Nat) : Rat) := by
        have hcast : ((2 * I.a + I.h : Nat) : Rat) * (3 * ((I.u + y : Nat) : Rat)) =
            (((2 * I.a + I.h) * (3 * (I.u + y)) : Nat) : Rat) := by
          simp only [Rat.natCast_mul]; rfl
        rw [hcast]; exact rat_natCast_le hnum_nat
      have hstep2 := Rat.le_trans hstep1 (rat_div_le_div_of_le_left h28r_pos hnum_rat)
      have hsplit : ((6 * I.r * I.u + 3 * I.a * I.h + 9 * I.r * y : Nat) : Rat) / (28 * (I.r : Rat)) =
          (3 * (I.u : Rat)) / 14 + (3 * (I.a : Rat) * (I.h : Rat)) / (28 * (I.r : Rat)) + (9 * (y : Rat)) / 28 := by
        simp only [Rat.natCast_add, rat_add_div]
        have t1 : ((6 * I.r * I.u : Nat) : Rat) / (28 * (I.r : Rat)) = (3 * (I.u : Rat)) / 14 := by
          have hnum : ((6 * I.r * I.u : Nat) : Rat) = (3 * (I.u : Rat)) * (2 * (I.r : Rat)) := by
            simp only [Rat.natCast_mul]
            have h6 : ((6 : Nat) : Rat) = 3 * 2 := by
              change ((6 : Nat) : Rat) = ((3 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul]
            rw [h6, Rat.mul_assoc 3 2, rat_mul_right_comm 3 (2 * (I.r : Rat)) (I.u : Rat)]
          have hden : 28 * (I.r : Rat) = 14 * (2 * (I.r : Rat)) := by
            rw [← Rat.mul_assoc]; congr 1
            change ((28 : Nat) : Rat) = ((14 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul]
          rw [hnum, hden, rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos (Rat.mul_pos (by decide) hr_pos))]
        have t2 : ((3 * I.a * I.h : Nat) : Rat) / (28 * (I.r : Rat)) =
            (3 * (I.a : Rat) * (I.h : Rat)) / (28 * (I.r : Rat)) := by
          simp only [Rat.natCast_mul]; rfl
        have t3 : ((9 * I.r * y : Nat) : Rat) / (28 * (I.r : Rat)) = (9 * (y : Rat)) / 28 := by
          have hnum : ((9 * I.r * y : Nat) : Rat) = (9 * (y : Rat)) * (I.r : Rat) := by
            simp only [Rat.natCast_mul]; rw [rat_mul_right_comm]; rfl
          rw [hnum, rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos hr_pos)]
        rw [t1, t2, t3]
      rwa [hsplit] at hstep2
    -- Combine `q` and `h` coefficients using `d + a = r`:
    have hq_comb : (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
        ((I.a - I.u : Nat) : Rat) * ((2 * (I.q : Rat)) / (21 * (I.r : Rat))) ≤ (3 * (I.q : Rat)) / 7 := by
      have h1 : (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) =
          (9 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (21 * (I.r : Rat)) := by
        rw [rat_div_scale (rat_ne_zero_of_pos h7r_pos) (by decide : (3 : Rat) ≠ 0)]
        have hnum : 3 * (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) =
            9 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat) := by
          rw [← Rat.mul_assoc, ← Rat.mul_assoc]
          congr 2; change ((3 : Nat) : Rat) * ((3 : Nat) : Rat) = ((9 : Nat) : Rat); rw [← Rat.natCast_mul]
        have hden : 3 * (7 * (I.r : Rat)) = 21 * (I.r : Rat) := by
          rw [← Rat.mul_assoc]; congr 1
          change ((3 : Nat) : Rat) * ((7 : Nat) : Rat) = ((21 : Nat) : Rat); rw [← Rat.natCast_mul]
        rw [hnum, hden]
      have h2 : ((I.a - I.u : Nat) : Rat) * ((2 * (I.q : Rat)) / (21 * (I.r : Rat))) =
          (2 * ((I.a - I.u : Nat) : Rat) * (I.q : Rat)) / (21 * (I.r : Rat)) := by
        rw [rat_mul_div_assoc, rat_mul_left_comm _ 2 (I.q : Rat), ← Rat.mul_assoc]
      rw [h1, h2, ← rat_add_div]
      have hnum : 9 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat) + 2 * ((I.a - I.u : Nat) : Rat) * (I.q : Rat) =
          ((9 * (I.d + I.u) + 2 * (I.a - I.u) : Nat) : Rat) * (I.q : Rat) := by
        rw [← Rat.add_mul]; congr 1; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
      rw [hnum]
      have hstep : ((9 * (I.d + I.u) + 2 * (I.a - I.u) : Nat) : Rat) * (I.q : Rat) / (21 * (I.r : Rat)) ≤
          ((9 * I.r : Nat) : Rat) * (I.q : Rat) / (21 * (I.r : Rat)) :=
        rat_div_le_div_of_le_left h21r_pos
          (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by omega)) Rat.natCast_nonneg)
      have hc : ((9 * I.r : Nat) : Rat) * (I.q : Rat) / (21 * (I.r : Rat)) = (3 * (I.q : Rat)) / 7 := by
        have hnum' : ((9 * I.r : Nat) : Rat) * (I.q : Rat) = (3 * (I.q : Rat)) * (3 * (I.r : Rat)) := by
          rw [Rat.natCast_mul]
          have h9 : ((9 : Nat) : Rat) = 3 * 3 := by
            change ((9 : Nat) : Rat) = ((3 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul]
          rw [h9, Rat.mul_assoc 3 3, rat_mul_right_comm 3 (3 * (I.r : Rat)) (I.q : Rat)]
        have hden' : 21 * (I.r : Rat) = 7 * (3 * (I.r : Rat)) := by
          rw [← Rat.mul_assoc]; congr 1
          change ((21 : Nat) : Rat) = ((7 : Nat) : Rat) * ((3 : Nat) : Rat); rw [← Rat.natCast_mul]
        rw [hnum', hden', rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos (Rat.mul_pos (by decide) hr_pos))]
      rwa [hc] at hstep
    have hh_comb : (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) +
        ((I.a - I.u : Nat) : Rat) * ((2 * (I.f : Rat)) / (21 * (I.r : Rat))) +
        (3 * (I.a : Rat) * (I.h : Rat)) / (28 * (I.r : Rat)) ≤ (3 * (I.h : Rat)) / 7 := by
      have hz₀_le_h : I.z₀ ≤ I.h := by unfold z₀; omega
      have h84r_pos : (0 : Rat) < 84 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
      have h28r_pos : (0 : Rat) < 28 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
      have h1 : (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) ≤
          (36 * (I.d : Rat) * (I.h : Rat)) / (84 * (I.r : Rat)) := by
        have hs := rat_div_le_div_of_le_left h7r_pos
          (Rat.mul_le_mul_of_nonneg_left (rat_natCast_le hz₀_le_h)
            (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 3) (Rat.natCast_nonneg : (0 : Rat) ≤ (I.d : Rat))))
        have heq : (3 * (I.d : Rat) * (I.h : Rat)) / (7 * (I.r : Rat)) =
            (36 * (I.d : Rat) * (I.h : Rat)) / (84 * (I.r : Rat)) := by
          rw [rat_div_scale (rat_ne_zero_of_pos h7r_pos) (by decide : (12 : Rat) ≠ 0)]
          have hnum : 12 * (3 * (I.d : Rat) * (I.h : Rat)) = 36 * (I.d : Rat) * (I.h : Rat) := by
            rw [← Rat.mul_assoc, ← Rat.mul_assoc]; congr 2
            change ((12 : Nat) : Rat) * ((3 : Nat) : Rat) = ((36 : Nat) : Rat); rw [← Rat.natCast_mul]
          have hden : 12 * (7 * (I.r : Rat)) = 84 * (I.r : Rat) := by
            rw [← Rat.mul_assoc]; congr 1
            change ((12 : Nat) : Rat) * ((7 : Nat) : Rat) = ((84 : Nat) : Rat); rw [← Rat.natCast_mul]
          rw [hnum, hden]
        rwa [heq] at hs
      have h2 : ((I.a - I.u : Nat) : Rat) * ((2 * (I.f : Rat)) / (21 * (I.r : Rat))) ≤
          (8 * (I.a : Rat) * (I.h : Rat)) / (84 * (I.r : Rat)) := by
        rw [rat_mul_div_assoc, rat_mul_left_comm _ 2 (I.f : Rat), ← Rat.mul_assoc]
        have hs : (2 * ((I.a - I.u : Nat) : Rat) * (I.f : Rat)) / (21 * (I.r : Rat)) ≤
            (2 * (I.a : Rat) * (I.h : Rat)) / (21 * (I.r : Rat)) :=
          rat_div_le_div_of_le_left h21r_pos
            (Rat.le_trans
              (Rat.mul_le_mul_of_nonneg_right
                (Rat.mul_le_mul_of_nonneg_left (rat_natCast_le (by omega)) (by decide)) Rat.natCast_nonneg)
              (Rat.mul_le_mul_of_nonneg_left (rat_natCast_le hf_le_h)
                (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg : (0 : Rat) ≤ (I.a : Rat)))))
        have heq : (2 * (I.a : Rat) * (I.h : Rat)) / (21 * (I.r : Rat)) =
            (8 * (I.a : Rat) * (I.h : Rat)) / (84 * (I.r : Rat)) := by
          rw [rat_div_scale (rat_ne_zero_of_pos h21r_pos) (by decide : (4 : Rat) ≠ 0)]
          have hnum : 4 * (2 * (I.a : Rat) * (I.h : Rat)) = 8 * (I.a : Rat) * (I.h : Rat) := by
            rw [← Rat.mul_assoc, ← Rat.mul_assoc]; congr 2
            change ((4 : Nat) : Rat) * ((2 : Nat) : Rat) = ((8 : Nat) : Rat); rw [← Rat.natCast_mul]
          have hden : 4 * (21 * (I.r : Rat)) = 84 * (I.r : Rat) := by
            rw [← Rat.mul_assoc]; congr 1
            change ((4 : Nat) : Rat) * ((21 : Nat) : Rat) = ((84 : Nat) : Rat); rw [← Rat.natCast_mul]
          rw [hnum, hden]
        rwa [heq] at hs
      have h3 : (3 * (I.a : Rat) * (I.h : Rat)) / (28 * (I.r : Rat)) =
          (9 * (I.a : Rat) * (I.h : Rat)) / (84 * (I.r : Rat)) := by
        rw [rat_div_scale (rat_ne_zero_of_pos h28r_pos) (by decide : (3 : Rat) ≠ 0)]
        have hnum : 3 * (3 * (I.a : Rat) * (I.h : Rat)) = 9 * (I.a : Rat) * (I.h : Rat) := by
          rw [← Rat.mul_assoc, ← Rat.mul_assoc]; congr 2
          change ((3 : Nat) : Rat) * ((3 : Nat) : Rat) = ((9 : Nat) : Rat); rw [← Rat.natCast_mul]
        have hden : 3 * (28 * (I.r : Rat)) = 84 * (I.r : Rat) := by
          rw [← Rat.mul_assoc]; congr 1
          change ((3 : Nat) : Rat) * ((28 : Nat) : Rat) = ((84 : Nat) : Rat); rw [← Rat.natCast_mul]
        rw [hnum, hden]
      have hsum := rat_add_le_add (rat_add_le_add h1 h2)
        (show (3 * (I.a : Rat) * (I.h : Rat)) / (28 * (I.r : Rat)) ≤
          (9 * (I.a : Rat) * (I.h : Rat)) / (84 * (I.r : Rat)) by rw [h3]; exact Rat.le_refl)
      rw [← rat_add_div, ← rat_add_div] at hsum
      have hnum : 36 * (I.d : Rat) * (I.h : Rat) + 8 * (I.a : Rat) * (I.h : Rat) + 9 * (I.a : Rat) * (I.h : Rat) =
          ((36 * I.d + 17 * I.a : Nat) : Rat) * (I.h : Rat) := by
        rw [← Rat.add_mul, ← Rat.add_mul]; congr 1
        have h17 : 8 * (I.a : Rat) + 9 * (I.a : Rat) = 17 * (I.a : Rat) := by
          rw [← Rat.add_mul]; congr 1
          change ((8 : Nat) : Rat) + ((9 : Nat) : Rat) = ((17 : Nat) : Rat); rw [← Rat.natCast_add]
        rw [Rat.add_assoc, h17]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
      rw [hnum] at hsum
      have hstep : ((36 * I.d + 17 * I.a : Nat) : Rat) * (I.h : Rat) / (84 * (I.r : Rat)) ≤
          ((36 * I.r : Nat) : Rat) * (I.h : Rat) / (84 * (I.r : Rat)) :=
        rat_div_le_div_of_le_left h84r_pos
          (Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by omega)) Rat.natCast_nonneg)
      have hc : ((36 * I.r : Nat) : Rat) * (I.h : Rat) / (84 * (I.r : Rat)) = (3 * (I.h : Rat)) / 7 := by
        have hnum' : ((36 * I.r : Nat) : Rat) * (I.h : Rat) = (3 * (I.h : Rat)) * (12 * (I.r : Rat)) := by
          rw [Rat.natCast_mul]
          have h36 : ((36 : Nat) : Rat) = 3 * 12 := by
            change ((36 : Nat) : Rat) = ((3 : Nat) : Rat) * ((12 : Nat) : Rat); rw [← Rat.natCast_mul]
          rw [h36, Rat.mul_assoc 3 12, rat_mul_right_comm 3 (12 * (I.r : Rat)) (I.h : Rat)]
        have hden' : 84 * (I.r : Rat) = 7 * (12 * (I.r : Rat)) := by
          rw [← Rat.mul_assoc]; congr 1
          change ((84 : Nat) : Rat) = ((7 : Nat) : Rat) * ((12 : Nat) : Rat); rw [← Rat.natCast_mul]
        rw [hnum', hden', rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos (Rat.mul_pos (by decide) hr_pos))]
      exact Rat.le_trans hsum (hc ▸ hstep)
    -- Bound `(a - u) * (2 * (u + z) / (21 * r)) ≤ 2 * (u + z) / 21`.
    have huz_term : ((I.a - I.u : Nat) : Rat) * ((2 * ((I.u + I.z : Nat) : Rat)) / (21 * (I.r : Rat))) ≤
        (2 * ((I.u + I.z : Nat) : Rat)) / 21 := by
      have hstep : ((I.a - I.u : Nat) : Rat) * ((2 * ((I.u + I.z : Nat) : Rat)) / (21 * (I.r : Rat))) ≤
          (I.r : Rat) * ((2 * ((I.u + I.z : Nat) : Rat)) / (21 * (I.r : Rat))) :=
        Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by omega))
          (rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) h21r_pos)
      have hc : (I.r : Rat) * ((2 * ((I.u + I.z : Nat) : Rat)) / (21 * (I.r : Rat))) =
          (2 * ((I.u + I.z : Nat) : Rat)) / 21 := by
        rw [rat_mul_div_assoc, Rat.mul_comm (I.r : Rat), rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos hr_pos)]
      rwa [hc] at hstep
    -- Expand `(a - u) * base`.
    have hbase_exp : ((I.r - (I.d + I.u) : Nat) : Rat) * base =
        ((I.a - I.u : Nat) : Rat) +
        ((I.a - I.u : Nat) : Rat) * ((2 * (I.q : Rat)) / (21 * (I.r : Rat))) +
        ((I.a - I.u : Nat) : Rat) * ((2 * (I.f : Rat)) / (21 * (I.r : Rat))) +
        ((I.a - I.u : Nat) : Rat) * ((2 * ((I.u + I.z : Nat) : Rat)) / (21 * (I.r : Rat))) := by
      rw [hrem_len]; dsimp only [base]
      have hsum3 : (2 * ((I.q + I.u + I.J : Nat) : Rat)) / (21 * (I.r : Rat)) =
          (2 * (I.q : Rat)) / (21 * (I.r : Rat)) +
          (2 * (I.f : Rat)) / (21 * (I.r : Rat)) +
          (2 * ((I.u + I.z : Nat) : Rat)) / (21 * (I.r : Rat)) := by
        have heq_nat : I.q + I.u + I.J = I.q + I.f + (I.u + I.z) := by omega
        rw [heq_nat]; simp only [Rat.natCast_add, Rat.mul_add, rat_add_div]
      rw [hsum3, Rat.mul_add, Rat.mul_one, Rat.mul_add, Rat.mul_add, ← Rat.add_assoc, ← Rat.add_assoc]
    -- Combine `(8)` and `(9)`: add `(j₀ : Rat) * η + (9/50) * (z - 1)` to both sides!
    have hcomb : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (j₀ : Rat) * ((1 : Rat) / 2) +
        ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat) ≤
        (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.h : Rat)) / 7 +
        ((I.a - I.u : Nat) : Rat) + (2 * ((I.u + I.z : Nat) : Rat)) / 21 +
        ((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
        (3 * (I.u : Rat)) / 14 + (9 * (y : Rat)) / 28 := by
      have hW := heq8
      rw [hW_split] at hW
      have hW' : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (j₀ : Rat) * ((1 : Rat) / 2) +
          ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat) ≤
          I.W + (j₀ : Rat) * η + ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat) := by
        rw [← hW_split] at hW
        have hstep := (Rat.add_le_add_right (c := (j₀ : Rat) * η + ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat))).mpr hW
        have hL_simp : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (j₀ : Rat) * ((1 : Rat) / 2 - η) +
            ((j₀ : Rat) * η + ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat)) =
            (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (j₀ : Rat) * ((1 : Rat) / 2) +
            ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat) := by
          rw [rat_mul_sub, Rat.sub_eq_add_neg, Rat.add_assoc ((I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat)),
              ← Rat.add_assoc ((j₀ : Rat) * ((1 : Rat) / 2) + -((j₀ : Rat) * η)),
              Rat.add_assoc ((j₀ : Rat) * ((1 : Rat) / 2)), Rat.neg_add_cancel, Rat.add_zero,
              ← Rat.add_assoc]
        rw [hL_simp] at hstep
        rwa [← Rat.add_assoc I.W] at hstep
      rw [hW_split] at hW'
      rw [hbase_exp] at hrem_sum
      have hrem_ub := Rat.le_trans hrem_sum (rat_add_le_add (rat_add_le_add Rat.le_refl hsum_k2) hsum_k1)
      have hstep1 := Rat.le_trans hW'
        (rat_add_le_add
          (rat_add_le_add (rat_add_le_add heq6 hrem_ub) Rat.le_refl)
          Rat.le_refl)
      -- Regroup to apply `hk12_bound`, `hη_tot`, `hq_comb`, `hh_comb`, `huz_term`.
      have hre1 :
          ((2 * (I.u : Rat)) / 3 +
            (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
            (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat))) +
          (((I.a - I.u : Nat) : Rat) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.q : Rat)) / (21 * (I.r : Rat))) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.f : Rat)) / (21 * (I.r : Rat))) +
            ((I.a - I.u : Nat) : Rat) * ((2 * ((I.u + I.z : Nat) : Rat)) / (21 * (I.r : Rat))) +
            (k₂ : Rat) * ((8 : Rat) / 25) +
            (k₁ : Rat) * ((1 : Rat) / 2 + η)) +
          (j₀ : Rat) * η + ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat) =
          (2 * (I.u : Rat)) / 3 +
          ((3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.q : Rat)) / (21 * (I.r : Rat)))) +
          ((3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.f : Rat)) / (21 * (I.r : Rat)))) +
          ((I.a - I.u : Nat) : Rat) +
          ((I.a - I.u : Nat) : Rat) * ((2 * ((I.u + I.z : Nat) : Rat)) / (21 * (I.r : Rat))) +
          ((k₂ : Rat) * ((8 : Rat) / 25) + (k₁ : Rat) * ((1 : Rat) / 2 + η) +
            ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat)) +
          (j₀ : Rat) * η := by ac_rfl
      rw [hre1] at hstep1
      have hstep2 := Rat.le_trans hstep1
        (rat_add_le_add
          (rat_add_le_add
            (rat_add_le_add
              (rat_add_le_add
                (rat_add_le_add
                  ((Rat.add_le_add_left (c := (2 * (I.u : Rat)) / 3)).mpr hq_comb)
                  Rat.le_refl)
                Rat.le_refl)
              huz_term)
            hk12_bound)
          Rat.le_refl)
      have hre2 :
          (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 +
          ((3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.f : Rat)) / (21 * (I.r : Rat)))) +
          ((I.a - I.u : Nat) : Rat) + (2 * ((I.u + I.z : Nat) : Rat)) / 21 +
          (((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) + (m' : Rat) * η) + (j₀ : Rat) * η =
          (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 +
          ((3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.f : Rat)) / (21 * (I.r : Rat)))) +
          ((I.a - I.u : Nat) : Rat) + (2 * ((I.u + I.z : Nat) : Rat)) / 21 +
          ((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
          ((m' + j₀ : Nat) : Rat) * η := by
        rw [Rat.natCast_add m' j₀, Rat.add_mul (m' : Rat) (j₀ : Rat) η]; ac_rfl
      rw [hre2] at hstep2
      have hstep3 := Rat.le_trans hstep2 ((Rat.add_le_add_left).mpr hη_tot)
      have hre3 :
          (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 +
          ((3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.f : Rat)) / (21 * (I.r : Rat)))) +
          ((I.a - I.u : Nat) : Rat) + (2 * ((I.u + I.z : Nat) : Rat)) / 21 +
          ((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
          ((3 * (I.u : Rat)) / 14 + (3 * (I.a : Rat) * (I.h : Rat)) / (28 * (I.r : Rat)) + (9 * (y : Rat)) / 28) =
          (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 +
          ((3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) +
            ((I.a - I.u : Nat) : Rat) * ((2 * (I.f : Rat)) / (21 * (I.r : Rat))) +
            (3 * (I.a : Rat) * (I.h : Rat)) / (28 * (I.r : Rat))) +
          ((I.a - I.u : Nat) : Rat) + (2 * ((I.u + I.z : Nat) : Rat)) / 21 +
          ((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
          (3 * (I.u : Rat)) / 14 + (9 * (y : Rat)) / 28 := by ac_rfl
      rw [hre3] at hstep3
      exact Rat.le_trans hstep3
        (rat_add_le_add
          (rat_add_le_add
            (rat_add_le_add
              (rat_add_le_add
                (rat_add_le_add
                  ((Rat.add_le_add_left (c := (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7)).mpr hh_comb)
                  Rat.le_refl)
                Rat.le_refl)
              Rat.le_refl)
            Rat.le_refl)
          Rat.le_refl)
    -- Clear denominator `2100` to `Nat` + `omega`!
    have hmul := Rat.mul_le_mul_of_nonneg_right hcomb (by decide : (0 : Rat) ≤ 2100)
    have hL2100 : ((I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (j₀ : Rat) * ((1 : Rat) / 2) +
        ((9 : Rat) / 50) * ((I.z - 1 : Nat) : Rat)) * 2100 =
        ((2100 * I.t + 1575 * I.q + 1050 * j₀ + 378 * (I.z - 1) : Nat) : Rat) := by
      simp only [Rat.add_mul]
      have t1 : (I.t : Rat) * 2100 = 2100 * (I.t : Rat) := Rat.mul_comm _ _
      have t2 : (3 : Rat) / 4 * (I.q : Rat) * 2100 = 1575 * (I.q : Rat) := by
        rw [rat_mul_right_comm]
        have h : (3 : Rat) / 4 * 2100 = 1575 := rat_nat_div_mul (a := 3) (b := 4) (c := 2100) (d := 1575) (by omega) rfl
        rw [h]
      have t3 : (j₀ : Rat) * ((1 : Rat) / 2) * 2100 = 1050 * (j₀ : Rat) := by
        rw [Rat.mul_assoc]
        have h : (1 : Rat) / 2 * 2100 = 1050 := rat_nat_div_mul (a := 1) (b := 2) (c := 2100) (d := 1050) (by omega) rfl
        rw [h, Rat.mul_comm]
      have t4 : (9 : Rat) / 50 * ((I.z - 1 : Nat) : Rat) * 2100 = 378 * ((I.z - 1 : Nat) : Rat) := by
        rw [rat_mul_right_comm]
        have h : (9 : Rat) / 50 * 2100 = 378 := rat_nat_div_mul (a := 9) (b := 50) (c := 2100) (d := 378) (by omega) rfl
        rw [h]
      rw [t1, t2, t3, t4]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
    have hR2100 : ((2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.h : Rat)) / 7 +
        ((I.a - I.u : Nat) : Rat) + (2 * ((I.u + I.z : Nat) : Rat)) / 21 +
        ((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) +
        (3 * (I.u : Rat)) / 14 + (9 * (y : Rat)) / 28) * 2100 =
        ((1400 * I.u + 900 * I.q + 900 * I.h + 2100 * (I.a - I.u) + 200 * (I.u + I.z) +
          1050 * (I.m - 1) + 450 * I.u + 675 * y : Nat) : Rat) := by
      simp only [Rat.add_mul]
      have t1 : (2 * (I.u : Rat)) / 3 * 2100 = 1400 * (I.u : Rat) :=
        rat_nat_mul_div_mul (a := 2) (b := 3) (c := 2100) (d := 1400) _ (by omega) rfl
      have t2 : (3 * (I.q : Rat)) / 7 * 2100 = 900 * (I.q : Rat) :=
        rat_nat_mul_div_mul (a := 3) (b := 7) (c := 2100) (d := 900) _ (by omega) rfl
      have t3 : (3 * (I.h : Rat)) / 7 * 2100 = 900 * (I.h : Rat) :=
        rat_nat_mul_div_mul (a := 3) (b := 7) (c := 2100) (d := 900) _ (by omega) rfl
      have t4 : ((I.a - I.u : Nat) : Rat) * 2100 = 2100 * ((I.a - I.u : Nat) : Rat) := Rat.mul_comm _ _
      have t5 : (2 * ((I.u + I.z : Nat) : Rat)) / 21 * 2100 = 200 * ((I.u + I.z : Nat) : Rat) :=
        rat_nat_mul_div_mul (a := 2) (b := 21) (c := 2100) (d := 200) _ (by omega) rfl
      have t6 : ((I.m - 1 : Nat) : Rat) * ((1 : Rat) / 2) * 2100 = 1050 * ((I.m - 1 : Nat) : Rat) := by
        rw [Rat.mul_assoc]
        have h : (1 : Rat) / 2 * 2100 = 1050 := rat_nat_div_mul (a := 1) (b := 2) (c := 2100) (d := 1050) (by omega) rfl
        rw [h, Rat.mul_comm]
      have t7 : (3 * (I.u : Rat)) / 14 * 2100 = 450 * (I.u : Rat) :=
        rat_nat_mul_div_mul (a := 3) (b := 14) (c := 2100) (d := 450) _ (by omega) rfl
      have t8 : (9 * (y : Rat)) / 28 * 2100 = 675 * (y : Rat) :=
        rat_nat_mul_div_mul (a := 9) (b := 28) (c := 2100) (d := 675) _ (by omega) rfl
      rw [t1, t2, t3, t4, t5, t6, t7, t8]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
    rw [hL2100, hR2100] at hmul
    have hnat : 2100 * I.t + 1575 * I.q + 1050 * j₀ + 378 * (I.z - 1) ≤
        1400 * I.u + 900 * I.q + 900 * I.h + 2100 * (I.a - I.u) + 200 * (I.u + I.z) +
        1050 * (I.m - 1) + 450 * I.u + 675 * y := by
      exact_mod_cast hmul
    have hm_def : I.m = I.h + I.p := rfl
    omega

/-! ## Section 5: The Crossing Inequality `(10)` -/

/-- `g = a - 3e - p` (equals `t - 2e - p - h` when `l = 0`). -/
def g : Nat := I.a - 3 * I.e - I.p

/-- In the ordinary case (`t > 0`, `l = 0`), `3e + p ≤ a` and `g = t - 2e - p - h`. -/
theorem g_props (ht : 0 < I.t) (hl : I.l = 0) :
    3 * I.e + I.p ≤ I.a ∧ I.g + 2 * I.e + I.p + I.h = I.t := by
  have hord := I.ordinary_counts hl
  by_cases hh0 : I.h = 0
  · have hp := I.p_le_t_sub_2e
    unfold g; omega
  · have hcap := (I.capacity_claim ht hl).1
    have he0 : I.e = 0 := by rcases hord.2.2 with h0 | e0 <;> omega
    have hm_def : I.m = I.h + I.p := rfl
    unfold g; omega

/-- Helper: AM-HM inequality `12 * D / (x + y) ≤ 3 * D / x + 3 * D / y` for `x, y > 0`. -/
private theorem am_hm_3D {D x y : Nat} (_hD : 0 < D) (hx : 0 < x) (hy : 0 < y) :
    (12 * (D : Rat)) / ((x + y : Nat) : Rat) ≤ (3 * (D : Rat)) / (x : Rat) + (3 * (D : Rat)) / (y : Rat) := by
  have hx_pos : (0 : Rat) < (x : Rat) := rat_natCast_pos hx
  have hy_pos : (0 : Rat) < (y : Rat) := rat_natCast_pos hy
  have hxy_pos : (0 : Rat) < ((x + y : Nat) : Rat) := rat_natCast_pos (by omega)
  have hprod_pos : (0 : Rat) < (x : Rat) * (y : Rat) := Rat.mul_pos hx_pos hy_pos
  have hsum : (3 * (D : Rat)) / (x : Rat) + (3 * (D : Rat)) / (y : Rat) =
      (3 * (D : Rat) * ((x + y : Nat) : Rat)) / ((x : Rat) * (y : Rat)) := by
    symm
    apply rat_div_eq_of_eq_mul (rat_ne_zero_of_pos hprod_pos)
    rw [Rat.add_mul, Rat.div_def, Rat.div_def,
        Rat.mul_assoc (3 * (D : Rat)) (x : Rat)⁻¹, ← Rat.mul_assoc (x : Rat)⁻¹,
        Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hx_pos), Rat.one_mul,
        Rat.mul_assoc (3 * (D : Rat)) (y : Rat)⁻¹, Rat.mul_comm (x : Rat) (y : Rat),
        ← Rat.mul_assoc (y : Rat)⁻¹, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hy_pos),
        Rat.one_mul, ← Rat.mul_add, Rat.add_comm (y : Rat) (x : Rat), ← Rat.natCast_add]
  rw [hsum, rat_div_le_iff hxy_pos, Rat.mul_comm (_ / _) _, rat_mul_div_assoc, rat_le_div_iff hprod_pos,
      Rat.mul_comm ((x + y : Nat) : Rat) _]
  -- Need `12 * D * x * y ≤ 3 * D * (x + y)^2`, i.e., `4 * x * y ≤ (x + y)^2` in `Nat`!
  have h4xy : 4 * (x * y) ≤ (x + y) * (x + y) := by
    by_cases hle : x ≤ y
    · have heq : (x + y) * (x + y) = 4 * (x * y) + (y - x) * (y - x) := by
        have hyx : y = x + (y - x) := by omega
        generalize y - x = d at hyx ⊢
        subst hyx
        have h4 : 4 * (x * (x + d)) = 4 * (x * x) + 4 * (x * d) := by rw [Nat.mul_add, Nat.mul_add]
        rw [h4, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul]
        have hxd : d * x = x * d := Nat.mul_comm d x
        omega
      omega
    · have heq : (x + y) * (x + y) = 4 * (x * y) + (x - y) * (x - y) := by
        have hxy : x = y + (x - y) := by omega
        generalize x - y = d at hxy ⊢
        subst hxy
        have h4 : 4 * ((y + d) * y) = 4 * (y * y) + 4 * (d * y) := by rw [Nat.add_mul, Nat.mul_add]
        rw [h4, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hyd : d * y = y * d := Nat.mul_comm d y
        omega
      omega
  have hnat : 12 * D * (x * y) ≤ 3 * D * ((x + y) * (x + y)) := by
    have h1 := Nat.mul_le_mul_left (3 * D) h4xy
    have h12 : 3 * D * (4 * (x * y)) = 12 * D * (x * y) := by
      rw [← Nat.mul_assoc, Nat.mul_assoc 3 D 4, Nat.mul_comm D 4, ← Nat.mul_assoc 3 4]
    omega
  have hrat : ((12 * D * (x * y) : Nat) : Rat) ≤ ((3 * D * ((x + y) * (x + y)) : Nat) : Rat) :=
    rat_natCast_le hnat
  have hL : (12 * (D : Rat)) * ((x : Rat) * (y : Rat)) = ((12 * D * (x * y) : Nat) : Rat) := by
    simp only [Rat.natCast_mul]; rfl
  have hR : (3 * (D : Rat) * ((x + y : Nat) : Rat)) * ((x + y : Nat) : Rat) =
      ((3 * D * ((x + y) * (x + y)) : Nat) : Rat) := by
    simp only [Rat.natCast_mul, Rat.mul_assoc]; rfl
  rwa [hL, hR]

/-- Helper: `3 - 3 * X / (4 * D) ≤ 12 * D / (4 * D + X)` for `D > 0`. -/
private theorem three_sub_le_twelveD_div {D X : Nat} (hD : 0 < D) :
    3 - (3 * (X : Rat)) / (4 * (D : Rat)) ≤ (12 * (D : Rat)) / ((4 * D + X : Nat) : Rat) := by
  have h4D_pos : (0 : Rat) < 4 * (D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD)
  have hden_pos : (0 : Rat) < ((4 * D + X : Nat) : Rat) := rat_natCast_pos (by omega)
  have h3 : (3 : Rat) - (3 * (X : Rat)) / (4 * (D : Rat)) =
      (12 * (D : Rat) - 3 * (X : Rat)) / (4 * (D : Rat)) := by
    have h3eq : (3 : Rat) = (12 * (D : Rat)) / (4 * (D : Rat)) :=
      (rat_div_eq_of_eq_mul (rat_ne_zero_of_pos h4D_pos) (by
        rw [← Rat.mul_assoc]; congr 1
        change ((12 : Nat) : Rat) = ((3 : Nat) : Rat) * ((4 : Nat) : Rat); rw [← Rat.natCast_mul])).symm
    calc (3 : Rat) - (3 * (X : Rat)) / (4 * (D : Rat))
        = (12 * (D : Rat)) / (4 * (D : Rat)) + -((3 * (X : Rat)) / (4 * (D : Rat))) := by rw [Rat.sub_eq_add_neg, ← h3eq]
      _ = (12 * (D : Rat)) / (4 * (D : Rat)) + (-(3 * (X : Rat))) / (4 * (D : Rat)) := by rw [rat_neg_div]
      _ = (12 * (D : Rat) + -(3 * (X : Rat))) / (4 * (D : Rat)) := (rat_add_div _ _ _).symm
      _ = (12 * (D : Rat) - 3 * (X : Rat)) / (4 * (D : Rat)) := by rw [← Rat.sub_eq_add_neg]
  rw [h3, rat_div_le_iff h4D_pos, Rat.mul_comm (_ / _) _, rat_mul_div_assoc, rat_le_div_iff hden_pos,
      Rat.mul_comm (4 * (D : Rat)) _]
  have hL : (12 * (D : Rat) - 3 * (X : Rat)) * ((4 * D + X : Nat) : Rat) =
      (12 * (D : Rat) - 3 * (X : Rat)) * (4 * (D : Rat) + (X : Rat)) := by
    simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  have hR : 12 * (D : Rat) * (4 * (D : Rat)) = 48 * ((D : Rat) * (D : Rat)) := by
    rw [Rat.mul_assoc 12 (D : Rat), rat_mul_left_comm (D : Rat) 4 (D : Rat), ← Rat.mul_assoc 12 4]
    congr 1; change ((12 : Nat) : Rat) * ((4 : Nat) : Rat) = ((48 : Nat) : Rat); rw [← Rat.natCast_mul]
  have hdiff : (12 * (D : Rat) - 3 * (X : Rat)) * (4 * (D : Rat) + (X : Rat)) +
      3 * ((X : Rat) * (X : Rat)) = 48 * ((D : Rat) * (D : Rat)) := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.neg_mul, Rat.neg_mul]
    have t1 : 12 * (D : Rat) * (4 * (D : Rat)) = 48 * ((D : Rat) * (D : Rat)) := hR
    have t2 : 3 * (X : Rat) * (4 * (D : Rat)) = 12 * (D : Rat) * (X : Rat) := by
      rw [Rat.mul_assoc 3 (X : Rat), rat_mul_left_comm (X : Rat) 4 (D : Rat), ← Rat.mul_assoc 3 4,
          Rat.mul_comm (X : Rat) (D : Rat), ← Rat.mul_assoc]
      congr 2; change ((3 : Nat) : Rat) * ((4 : Nat) : Rat) = ((12 : Nat) : Rat); rw [← Rat.natCast_mul]
    have t3 : 3 * (X : Rat) * (X : Rat) = 3 * ((X : Rat) * (X : Rat)) := Rat.mul_assoc _ _ _
    rw [t1, t2, t3, Rat.add_assoc (48 * ((D : Rat) * (D : Rat))),
        ← Rat.add_assoc (12 * (D : Rat) * (X : Rat)),
        Rat.add_neg_cancel, Rat.zero_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  rw [hL, hR, ← hdiff]
  have h3x2 : 0 ≤ 3 * ((X : Rat) * (X : Rat)) :=
    Rat.mul_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
  have h := (Rat.add_le_add_left (c := (12 * (D : Rat) - 3 * (X : Rat)) * (4 * (D : Rat) + (X : Rat)))).mpr h3x2
  rwa [Rat.add_zero] at h

/-- **Crossing Inequality `(10)` (Section 5)**: For `t > 0`, `l = 0`, `h > 0`, and `j : Fin h`
(0-indexed, corresponding to `j₁ = j + 1`), with `Z = z₀` if `p = 0` else `0`,
`E_{a + j} ≥ 2D + max(g + u + j + 1, min(K, D + q + u + j + 1 + Z - S_j))`. -/
theorem crossing_ineq (ht : 0 < I.t) (hl : I.l = 0) (hh : 0 < I.h) (j : Fin I.h) :
    let Z := if I.p = 0 then I.z₀ else 0
    2 * I.D + max (I.g + I.u + (j.val + 1))
      (min I.K (I.D + I.q + I.u + (j.val + 1) + Z - I.s ⟨I.r - 1 - j.val, by have := I.a_le_r; have := I.h_le_a_of_l_eq_zero ht hl; omega⟩))
    ≤ I.E ⟨I.a + j.val, by have := I.t_le_n; have := I.ordinary_counts hl; omega⟩ := by
  dsimp only
  let Z := if I.p = 0 then I.z₀ else 0
  have hord := I.ordinary_counts hl
  have he0 : I.e = 0 := by rcases hord.2.2 with h0 | e0 <;> omega
  have ht_eq : I.t = I.a + I.h := by omega
  have hh_le_a : I.h ≤ I.a := I.h_le_a_of_l_eq_zero ht hl
  have ha_le_r : I.a ≤ I.r := I.a_le_r
  have hd_add_a : I.d + I.a = I.r := by unfold d; omega
  have hcap := I.capacity_claim ht hl
  have hm_def : I.m = I.h + I.p := rfl
  have hg_props := I.g_props ht hl
  have hj_lt : j.val < I.h := j.isLt
  -- First branch of `max`: follows directly from `(5)`.
  have hfirst : 2 * I.D + (I.g + I.u + (j.val + 1)) ≤
      I.E ⟨I.a + j.val, by have := I.t_le_n; omega⟩ := by
    have h5 := I.eq5 ⟨I.a + j.val, by omega⟩ (by dsimp only; omega)
    dsimp only at h5
    omega
  -- Reduce to the second branch of `max`.
  suffices hsecond :
      2 * I.D + min I.K (I.D + I.q + I.u + (j.val + 1) + Z - I.s ⟨I.r - 1 - j.val, by omega⟩) ≤
      I.E ⟨I.a + j.val, by have := I.t_le_n; omega⟩ by
    omega
  apply Classical.byContradiction
  intro hlt
  let E := I.E ⟨I.a + j.val, by have := I.t_le_n; omega⟩
  let Sj := I.s ⟨I.r - 1 - j.val, by omega⟩
  let X := I.q + I.u + (j.val + 1) + Z
  have hE_lt_K : E < 2 * I.D + I.K := by omega
  have hES_lt : E + I.D + Sj < 4 * I.D + X := by omega
  have hE_ge_2D : 2 * I.D ≤ E := I.hE_ge_2D ⟨I.a + j.val, by have := I.t_le_n; omega⟩
  have hD_pos := I.hD_pos
  have hE_pos : 0 < E := by omega
  have hr_pos : (0 : Rat) < (I.r : Rat) := rat_natCast_pos I.hr
  have h7r_pos : (0 : Rat) < 7 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
  let lam : Rat := (3 * (I.D : Rat)) / (E : Rat) - 1
  -- Show `1 / 10 < lam` and `lam ≤ 1 / 2`.
  have hlam_le : lam ≤ (1 : Rat) / 2 := by
    dsimp only [lam]
    have h1 : (3 * (I.D : Rat)) / (E : Rat) ≤ (3 * (I.D : Rat)) / ((2 * I.D : Nat) : Rat) :=
      rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
        (rat_natCast_pos (by omega)) (rat_natCast_le hE_ge_2D)
    have h32 : (3 * (I.D : Rat)) / ((2 * I.D : Nat) : Rat) = (3 : Rat) / 2 := by
      rw [Rat.natCast_mul]
      exact rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos (rat_natCast_pos hD_pos))
    rw [h32] at h1
    have hsub := rat_sub_le_sub_right h1 1
    have h32_1 : (3 : Rat) / 2 - 1 = (1 : Rat) / 2 := by
      have h1eq : (1 : Rat) = (2 : Rat) / 2 := (rat_div_eq_of_eq_mul (by decide) (by rw [Rat.one_mul])).symm
      calc (3 : Rat) / 2 - 1 = (3 : Rat) / 2 + -((2 : Rat) / 2) := by rw [Rat.sub_eq_add_neg, ← h1eq]
        _ = (3 : Rat) / 2 + (-2 : Rat) / 2 := by rw [rat_neg_div]
        _ = (3 + (-2 : Rat)) / 2 := (rat_add_div _ _ _).symm
        _ = (1 : Rat) / 2 := by
          congr 1
          have h3 : (3 : Rat) = 1 + 2 := by
            change ((3 : Nat) : Rat) = ((1 : Nat) : Rat) + ((2 : Nat) : Rat); rw [← Rat.natCast_add]
          rw [h3, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    rwa [h32_1] at hsub
  have hlam_gt : (1 : Rat) / 10 < lam := by
    -- `J ≤ m`, so `u + J ≤ u + m ≤ a`, and `q + a < q + t < 3r`, so `11 * E < 30 * D`.
    have hJ_le_m : I.J ≤ I.m := by
      unfold J f z z₀
      split <;> omega
    have htq_lt : I.t + I.q < 3 * I.r := I.t_add_q_lt_three_r ht
    have h11E : 11 * E < 30 * I.D := by
      have h2K : 2 * (I.K - 1) ≤ I.D + I.q + I.u + I.J := by unfold K; omega
      have hDr := I.hDr
      omega
    dsimp only [lam]
    have h1110 : (11 : Rat) / 10 < (3 * (I.D : Rat)) / (E : Rat) := by
      rw [rat_lt_div_iff (rat_natCast_pos hE_pos), Rat.mul_comm, rat_mul_div_assoc]
      -- Need `E * 11 / 10 < 3 * D`, i.e., `11 * E < 30 * D`.
      have hlt_rat : ((11 * E : Nat) : Rat) < ((30 * I.D : Nat) : Rat) := rat_natCast_lt h11E
      have h10_pos : (0 : Rat) < 10 := by decide
      have hdiv := rat_div_lt_div_of_lt_left h10_pos hlt_rat
      have hL : ((11 * E : Nat) : Rat) / 10 = (11 * (E : Rat)) / 10 := by rw [Rat.natCast_mul]; rfl
      have hR : ((30 * I.D : Nat) : Rat) / 10 = 3 * (I.D : Rat) := by
        apply rat_div_eq_of_eq_mul (by decide)
        rw [Rat.mul_assoc 3 (I.D : Rat) 10, Rat.mul_comm (I.D : Rat) 10, ← Rat.mul_assoc 3 10, Rat.natCast_mul]
        congr 1; change ((30 : Nat) : Rat) = ((3 : Nat) : Rat) * ((10 : Nat) : Rat); rw [← Rat.natCast_mul]
      rwa [hL, hR, Rat.mul_comm 11 (E : Rat)] at hdiv
    have h110 : (1 : Rat) / 10 = (11 : Rat) / 10 - 1 := by
      have h1eq : (1 : Rat) = (10 : Rat) / 10 := (rat_div_eq_of_eq_mul (by decide) (by rw [Rat.one_mul])).symm
      symm
      calc (11 : Rat) / 10 - 1 = (11 : Rat) / 10 + -((10 : Rat) / 10) := by rw [Rat.sub_eq_add_neg, ← h1eq]
        _ = (11 : Rat) / 10 + (-10 : Rat) / 10 := by rw [rat_neg_div]
        _ = (11 + (-10 : Rat)) / 10 := (rat_add_div _ _ _).symm
        _ = (1 : Rat) / 10 := by
          congr 1
          have h11 : (11 : Rat) = 1 + 10 := by
            change ((11 : Nat) : Rat) = ((1 : Nat) : Rat) + ((10 : Nat) : Rat); rw [← Rat.natCast_add]
          rw [h11, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    rw [h110]
    exact rat_sub_lt_sub_right h1110 1
  have hlam_nn : (0 : Rat) ≤ lam := Rat.le_trans (rat_div_nonneg (by decide) (by decide)) (Rat.le_of_lt hlam_gt)
  -- Lower bound from `weight_sum_lower_bound` with `k = a + j + 1`:
  have hLB : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + ((I.a + j.val + 1 : Nat) : Rat) * lam ≤ I.W := by
    apply I.weight_sum_lower_bound ht (by omega : I.a + j.val + 1 ≤ I.t) lam
    intro i
    have h1lam : 1 + lam = (3 * (I.D : Rat)) / (E : Rat) := by
      dsimp only [lam]; rw [Rat.sub_eq_add_neg, Rat.add_comm 1, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    rw [h1lam]
    have hEi_pos : 0 < I.E ⟨i.val, by have := I.t_le_n; omega⟩ := by
      have := I.hE_ge_2D ⟨i.val, by have := I.t_le_n; omega⟩; omega
    have hEi_le : I.E ⟨i.val, by have := I.t_le_n; omega⟩ ≤ E :=
      I.hE_sorted ⟨i.val, by have := I.t_le_n; omega⟩ ⟨I.a + j.val, by have := I.t_le_n; omega⟩
        (show i.val ≤ I.a + j.val by have := i.isLt; omega)
    exact rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      (rat_natCast_pos hEi_pos) (rat_natCast_le hEi_le)
  -- Split `W` at `d + u`:
  have hW_split : I.W =
      finSum (fun i : Fin (I.d + I.u) => weight I.D (I.s ⟨i.val, by omega⟩)) +
      finSum (fun i : Fin (I.r - (I.d + I.u)) => weight I.D (I.s ⟨I.d + I.u + i.val, by omega⟩)) :=
    finSum_split (by omega : I.d + I.u ≤ I.r) (fun i => weight I.D (I.s i))
  -- Prefix `0 .. d + u - 1` bounded by `2u/3 + 3q/7 + 3z₀/7`:
  have hpre_ub : finSum (fun i : Fin (I.d + I.u) => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
      (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 := by
    have hdu_le : (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) ≤ (3 * (I.q : Rat)) / 7 := by
      have hs := rat_div_le_div_of_le_left h7r_pos
        (Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_left (rat_natCast_le (by omega : I.d + I.u ≤ I.r)) (by decide : (0 : Rat) ≤ 3))
          (Rat.natCast_nonneg : (0 : Rat) ≤ (I.q : Rat)))
      have hc : (3 * (I.r : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) = (3 * (I.q : Rat)) / 7 := by
        rw [rat_mul_right_comm 3 (I.r : Rat) (I.q : Rat),
            rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos hr_pos)]
      rwa [hc] at hs
    have hd_le : (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) ≤ (3 * (I.z₀ : Rat)) / 7 := by
      have hs := rat_div_le_div_of_le_left h7r_pos
        (Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_left (rat_natCast_le (by omega : I.d ≤ I.r)) (by decide : (0 : Rat) ≤ 3))
          (Rat.natCast_nonneg : (0 : Rat) ≤ (I.z₀ : Rat)))
      have hc : (3 * (I.r : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) = (3 * (I.z₀ : Rat)) / 7 := by
        rw [rat_mul_right_comm 3 (I.r : Rat) (I.z₀ : Rat),
            rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos hr_pos)]
      rwa [hc] at hs
    exact Rat.le_trans (I.eq6 hl)
      (rat_add_le_add ((Rat.add_le_add_left (c := (2 * (I.u : Rat)) / 3)).mpr hdu_le) hd_le)
  -- Suffix `[d + u, r - 1]` (length `a - u`): split at `a - u - j.val` (since `j.val < h ≤ m ≤ a - u`).
  have hj_le_au : j.val ≤ I.a - I.u := by omega
  have hM_eq : I.r - (I.d + I.u) = I.a - I.u := by omega
  let B := j.val - I.L
  -- Bound for every `idx < r - j.val`: `weight D (s_idx) ≤ 1 + lam + 3 * X / (4 * D)`.
  have hmid_pt : ∀ (idx : Nat) (h1 : idx < I.r), idx < I.r - j.val →
      weight I.D (I.s ⟨idx, h1⟩) ≤ 1 + lam + (3 * (X : Rat)) / (4 * (I.D : Rat)) := by
    intro idx h1 hlt_rj
    have hs_le : I.s ⟨idx, h1⟩ ≤ Sj :=
      I.hs_sorted ⟨idx, h1⟩ ⟨I.r - 1 - j.val, by omega⟩ (show idx ≤ I.r - 1 - j.val by omega)
    have hw1 := weight_mono hD_pos hs_le
    rw [weight_eq_three_sub hD_pos Sj] at hw1
    have hcast : (I.D : Rat) + (Sj : Rat) = ((I.D + Sj : Nat) : Rat) := by rw [← Rat.natCast_add]
    rw [hcast] at hw1
    have hamhm := am_hm_3D hD_pos hE_pos (by omega : 0 < I.D + Sj)
    have hdiv1 := rat_div_le_div_of_le_right
      (Rat.mul_nonneg (by decide) Rat.natCast_nonneg : (0 : Rat) ≤ 12 * (I.D : Rat))
      (rat_natCast_pos (by omega : 0 < E + (I.D + Sj)))
      (rat_natCast_le (by omega : E + (I.D + Sj) ≤ 4 * I.D + X))
    have h3sub := three_sub_le_twelveD_div (D := I.D) (X := X) hD_pos
    have hcomb := Rat.le_trans (Rat.le_trans h3sub hdiv1) hamhm
    -- `3 - 3X/(4D) ≤ 3D/E + 3D/(D+Sj) = (1 + lam) + 3D/(D+Sj)`,
    -- so `3 - 3D/(D+Sj) ≤ 1 + lam + 3X/(4D)`.
    have h1lam : (3 * (I.D : Rat)) / (E : Rat) = 1 + lam := by
      dsimp only [lam]; rw [Rat.sub_eq_add_neg, Rat.add_comm 1, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    rw [h1lam] at hcomb
    have hstep := (Rat.add_le_add_right (c := (3 * (X : Rat)) / (4 * (I.D : Rat)) + -((3 * (I.D : Rat)) / ((I.D + Sj : Nat) : Rat)))).mpr hcomb
    have hL : 3 - (3 * (X : Rat)) / (4 * (I.D : Rat)) +
        ((3 * (X : Rat)) / (4 * (I.D : Rat)) + -((3 * (I.D : Rat)) / ((I.D + Sj : Nat) : Rat))) =
        3 - (3 * (I.D : Rat)) / ((I.D + Sj : Nat) : Rat) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_assoc 3,
          Rat.neg_add_cancel, Rat.add_zero]
    have hR : 1 + lam + (3 * (I.D : Rat)) / ((I.D + Sj : Nat) : Rat) +
        ((3 * (X : Rat)) / (4 * (I.D : Rat)) + -((3 * (I.D : Rat)) / ((I.D + Sj : Nat) : Rat))) =
        1 + lam + (3 * (X : Rat)) / (4 * (I.D : Rat)) := by
      rw [Rat.add_comm ((3 * (X : Rat)) / (4 * (I.D : Rat))), ← Rat.add_assoc,
          Rat.add_assoc (1 + lam), Rat.add_neg_cancel, Rat.add_zero]
    rw [hL, hR] at hstep
    exact Rat.le_trans hw1 hstep
  -- Bound for top `j.val` tasks (`r - j.val ≤ idx < r`):
  have htop_pt : ∀ (idx : Nat) (h1 : idx < I.r),
      weight I.D (I.s ⟨idx, h1⟩) ≤ 2 - lam := by
    intro idx h1
    rw [weight_eq_three_sub hD_pos (I.s ⟨idx, h1⟩)]
    have hcast : (I.D : Rat) + (I.s ⟨idx, h1⟩ : Rat) = ((I.D + I.s ⟨idx, h1⟩ : Nat) : Rat) := by rw [← Rat.natCast_add]
    rw [hcast]
    have hle_E : I.D + I.s ⟨idx, h1⟩ ≤ E :=
      I.hmid_le_E ⟨idx, h1⟩ ⟨I.a + j.val, by have := I.t_le_n; omega⟩
    have h1 := rat_div_le_div_of_le_right
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 3) (Rat.natCast_nonneg : (0 : Rat) ≤ (I.D : Rat)))
      (rat_natCast_pos (by omega : 0 < I.D + I.s ⟨idx, h1⟩)) (rat_natCast_le hle_E)
    have h2 := rat_sub_le_sub_left h1 3
    have h3 : 3 - (3 * (I.D : Rat)) / (E : Rat) = 2 - lam := by
      dsimp only [lam]
      have h321 : (3 : Rat) = 2 + 1 := by
        change ((3 : Nat) : Rat) = ((2 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, h321]
      ac_rfl
    rwa [h3] at h2
  -- Sum over `[d + u, r - 1]` by splitting into `a - u - j.val` middle tasks, `B` tasks with `s < D`, and `j.val - B` tasks.
  have hsuf_ub : finSum (fun i : Fin (I.r - (I.d + I.u)) => weight I.D (I.s ⟨I.d + I.u + i.val, by omega⟩)) ≤
      ((I.a - I.u - j.val : Nat) : Rat) * (1 + lam) + (3 * (X : Rat)) / 28 +
      (B : Rat) * ((3 : Rat) / 2) + ((j.val - B : Nat) : Rat) * (2 - lam) := by
    let M := I.r - (I.d + I.u)
    let k1 := M - j.val
    rw [finSum_split (by omega : k1 ≤ M)]
    -- Part 1: `0 .. k1 - 1` (`a - u - j.val` tasks)
    have hp1 : finSum (fun i : Fin k1 => weight I.D (I.s ⟨I.d + I.u + i.val, by omega⟩)) ≤
        ((I.a - I.u - j.val : Nat) : Rat) * (1 + lam) + (3 * (X : Rat)) / 28 := by
      have hsum := finSum_le (fun i : Fin k1 => hmid_pt (I.d + I.u + i.val) (by omega) (by have := i.isLt; omega))
      rw [finSum_const, Rat.mul_add] at hsum
      have hk1_eq : (k1 : Rat) = ((I.a - I.u - j.val : Nat) : Rat) := by congr 1; omega
      rw [hk1_eq] at hsum
      have herr : ((I.a - I.u - j.val : Nat) : Rat) * ((3 * (X : Rat)) / (4 * (I.D : Rat))) ≤
          (3 * (X : Rat)) / 28 := by
        have h4D_pos : (0 : Rat) < 4 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)
        have h28r_pos : (0 : Rat) < 28 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
        have h4D_ge : 28 * (I.r : Rat) ≤ 4 * (I.D : Rat) := by
          have hnat : 28 * I.r ≤ 4 * I.D := by have := I.hDr; omega
          have hrat : ((28 * I.r : Nat) : Rat) ≤ ((4 * I.D : Nat) : Rat) := rat_natCast_le hnat
          rw [Rat.natCast_mul, Rat.natCast_mul] at hrat; exact hrat
        have h3X_nn : (0 : Rat) ≤ 3 * (X : Rat) :=
          Rat.mul_nonneg (by decide : (0 : Rat) ≤ 3) (Rat.natCast_nonneg : (0 : Rat) ≤ (X : Rat))
        have hs1 := Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (by omega : I.a - I.u - j.val ≤ I.r))
          (rat_div_nonneg h3X_nn h4D_pos)
        have hs2 := Rat.mul_le_mul_of_nonneg_left
          (rat_div_le_div_of_le_right h3X_nn h28r_pos h4D_ge)
          (Rat.natCast_nonneg : (0 : Rat) ≤ (I.r : Rat))
        have hc : (I.r : Rat) * ((3 * (X : Rat)) / (28 * (I.r : Rat))) = (3 * (X : Rat)) / 28 := by
          rw [rat_mul_div_assoc, Rat.mul_comm (I.r : Rat), rat_div_mul_cancel_right (by decide) (rat_ne_zero_of_pos hr_pos)]
        exact Rat.le_trans hs1 (hc ▸ hs2)
      exact Rat.le_trans hsum ((Rat.add_le_add_left).mpr herr)
    -- Part 2: `k1 .. M - 1` (`j.val` tasks), split into `B` tasks with `s < D` and `j.val - B` tasks.
    have hp2 : finSum (fun i : Fin (M - k1) => weight I.D (I.s ⟨I.d + I.u + (k1 + i.val), by omega⟩)) ≤
        (B : Rat) * ((3 : Rat) / 2) + ((j.val - B : Nat) : Rat) * (2 - lam) := by
      have hB_le : B ≤ M - k1 := by omega
      rw [finSum_split hB_le]
      have h2a : finSum (fun i : Fin B => weight I.D (I.s ⟨I.d + I.u + (k1 + i.val), by omega⟩)) ≤
          (B : Rat) * ((3 : Rat) / 2) := by
        rw [← finSum_const]; apply finSum_le; intro i
        have hi := i.isLt
        have hltL : I.d + I.u + (k1 + i.val) < I.r - I.L := by omega
        have hltD : ¬(I.D ≤ I.s ⟨I.d + I.u + (k1 + i.val), by omega⟩) := fun h =>
          (by omega : ¬(I.r - I.L ≤ I.d + I.u + (k1 + i.val))) ((I.ge_D_iff_ge_r_sub_L _).mp h)
        exact I.weight_le_three_halves (by omega)
      have h2b : finSum (fun i : Fin (M - k1 - B) => weight I.D (I.s ⟨I.d + I.u + (k1 + (B + i.val)), by omega⟩)) ≤
          ((j.val - B : Nat) : Rat) * (2 - lam) := by
        have hsum := finSum_le (fun i : Fin (M - k1 - B) => htop_pt (I.d + I.u + (k1 + (B + i.val))) (by omega))
        rw [finSum_const] at hsum
        have heq : ((M - k1 - B : Nat) : Rat) = ((j.val - B : Nat) : Rat) := by congr 1; omega
        rwa [heq] at hsum
      exact rat_add_le_add h2a h2b
    have hsum := rat_add_le_add hp1 hp2
    rwa [← Rat.add_assoc] at hsum
  -- Combine `hLB` with `hpre_ub + hsuf_ub`, isolate `lam`, and use `1 / 10 < lam`!
  have hW_ineq : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + ((I.a + j.val + 1 : Nat) : Rat) * lam ≤
      (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
      (((I.a - I.u - j.val : Nat) : Rat) * (1 + lam) + (3 * (X : Rat)) / 28 +
        (B : Rat) * ((3 : Rat) / 2) + ((j.val - B : Nat) : Rat) * (2 - lam)) := by
    rw [hW_split] at hLB
    exact Rat.le_trans hLB (rat_add_le_add hpre_ub hsuf_ub)
  -- Move `-((j.val - B) * lam)` to LHS and `((a - u - j.val) * lam)` to LHS?
  -- Even simpler: move ALL `lam` terms to LHS by adding `((j.val - B) * lam)` to both sides,
  -- and bound `(a - u - j.val) * lam ≤ (a - j.val) * lam`? No, move `(a - u - j.val) * lam` to LHS as well!
  -- Actually: `LHS_lam = (a + j.val + 1) + (j.val - B) - (a - u - j.val) = 3*j.val + 1 + u - B ≥ 2*j.val + 1 > 0`!
  let cLam : Nat := 3 * j.val + 1 + I.u - B
  have hcLam_pos : 0 < cLam := by omega
  have hlam_eq : ((I.a + j.val + 1 : Nat) : Rat) * lam + ((j.val - B : Nat) : Rat) * lam =
      ((I.a - I.u - j.val : Nat) : Rat) * lam + (cLam : Rat) * lam := by
    rw [← Rat.add_mul, ← Rat.add_mul, ← Rat.natCast_add, ← Rat.natCast_add]
    congr 2; omega
  have hisolated : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (cLam : Rat) * lam ≤
      (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
      ((I.a - I.u - j.val : Nat) : Rat) + (3 * (X : Rat)) / 28 +
      (B : Rat) * ((3 : Rat) / 2) + ((j.val - B : Nat) : Rat) * 2 := by
    -- Add `((j.val - B) * lam)` to both sides of `hW_ineq`, cancel `((a - u - j.val) * lam)`.
    have h1 := (Rat.add_le_add_right (c := ((j.val - B : Nat) : Rat) * lam)).mpr hW_ineq
    have hL : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + ((I.a + j.val + 1 : Nat) : Rat) * lam +
        ((j.val - B : Nat) : Rat) * lam =
        ((I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (cLam : Rat) * lam) +
        ((I.a - I.u - j.val : Nat) : Rat) * lam := by
      rw [Rat.add_assoc ((I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat)), hlam_eq]; ac_rfl
    have hR : (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
        (((I.a - I.u - j.val : Nat) : Rat) * (1 + lam) + (3 * (X : Rat)) / 28 +
          (B : Rat) * ((3 : Rat) / 2) + ((j.val - B : Nat) : Rat) * (2 - lam)) +
        ((j.val - B : Nat) : Rat) * lam =
        ((2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
          ((I.a - I.u - j.val : Nat) : Rat) + (3 * (X : Rat)) / 28 +
          (B : Rat) * ((3 : Rat) / 2) + ((j.val - B : Nat) : Rat) * 2) +
        ((I.a - I.u - j.val : Nat) : Rat) * lam := by
      rw [Rat.mul_add ((I.a - I.u - j.val : Nat) : Rat) 1 lam, Rat.mul_one,
          rat_mul_sub ((j.val - B : Nat) : Rat) 2 lam, Rat.sub_eq_add_neg]
      have hcancel : -(((j.val - B : Nat) : Rat) * lam) + ((j.val - B : Nat) : Rat) * lam = 0 := Rat.neg_add_cancel _
      calc (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
            (((I.a - I.u - j.val : Nat) : Rat) + ((I.a - I.u - j.val : Nat) : Rat) * lam +
              (3 * (X : Rat)) / 28 + (B : Rat) * ((3 : Rat) / 2) +
              (((j.val - B : Nat) : Rat) * 2 + -(((j.val - B : Nat) : Rat) * lam))) +
            ((j.val - B : Nat) : Rat) * lam
          = ((2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
              ((I.a - I.u - j.val : Nat) : Rat) + (3 * (X : Rat)) / 28 +
              (B : Rat) * ((3 : Rat) / 2) + ((j.val - B : Nat) : Rat) * 2) +
            ((I.a - I.u - j.val : Nat) : Rat) * lam +
            (-(((j.val - B : Nat) : Rat) * lam) + ((j.val - B : Nat) : Rat) * lam) := by ac_rfl
        _ = _ := by rw [hcancel, Rat.add_zero]
    rw [hL, hR] at h1
    exact (Rat.add_le_add_right (c := ((I.a - I.u - j.val : Nat) : Rat) * lam)).mp h1
  -- Substitute `1 / 10 < lam`!
  have hstrict : (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (cLam : Rat) * ((1 : Rat) / 10) <
      (2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
      ((I.a - I.u - j.val : Nat) : Rat) + (3 * (X : Rat)) / 28 +
      (B : Rat) * ((3 : Rat) / 2) + ((j.val - B : Nat) : Rat) * 2 :=
    rat_lt_of_lt_of_le
      ((Rat.add_lt_add_left (c := (I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat))).mpr
        (Rat.mul_lt_mul_of_pos_left hlam_gt (rat_natCast_pos hcLam_pos)))
      hisolated
  -- Clear denominator `420` to `Nat` + `omega`!
  have hmul := Rat.mul_lt_mul_of_pos_right hstrict (by decide : (0 : Rat) < 420)
  have hL420 : ((I.t : Rat) + (3 : Rat) / 4 * (I.q : Rat) + (cLam : Rat) * ((1 : Rat) / 10)) * 420 =
      ((420 * I.t + 315 * I.q + 42 * cLam : Nat) : Rat) := by
    simp only [Rat.add_mul]
    have t1 : (I.t : Rat) * 420 = 420 * (I.t : Rat) := Rat.mul_comm _ _
    have t2 : (3 : Rat) / 4 * (I.q : Rat) * 420 = 315 * (I.q : Rat) := by
      rw [rat_mul_right_comm]
      have h : (3 : Rat) / 4 * 420 = 315 := rat_nat_div_mul (a := 3) (b := 4) (c := 420) (d := 315) (by omega) rfl
      rw [h]
    have t3 : (cLam : Rat) * ((1 : Rat) / 10) * 420 = 42 * (cLam : Rat) := by
      rw [Rat.mul_assoc]
      have h : (1 : Rat) / 10 * 420 = 42 := rat_nat_div_mul (a := 1) (b := 10) (c := 420) (d := 42) (by omega) rfl
      rw [h, Rat.mul_comm]
    rw [t1, t2, t3]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  have hR420 : ((2 * (I.u : Rat)) / 3 + (3 * (I.q : Rat)) / 7 + (3 * (I.z₀ : Rat)) / 7 +
      ((I.a - I.u - j.val : Nat) : Rat) + (3 * (X : Rat)) / 28 +
      (B : Rat) * ((3 : Rat) / 2) + ((j.val - B : Nat) : Rat) * 2) * 420 =
      ((280 * I.u + 180 * I.q + 180 * I.z₀ + 420 * (I.a - I.u - j.val) + 45 * X +
        630 * B + 840 * (j.val - B) : Nat) : Rat) := by
    simp only [Rat.add_mul]
    have t1 : (2 * (I.u : Rat)) / 3 * 420 = 280 * (I.u : Rat) :=
      rat_nat_mul_div_mul (a := 2) (b := 3) (c := 420) (d := 280) _ (by omega) rfl
    have t2 : (3 * (I.q : Rat)) / 7 * 420 = 180 * (I.q : Rat) :=
      rat_nat_mul_div_mul (a := 3) (b := 7) (c := 420) (d := 180) _ (by omega) rfl
    have t3 : (3 * (I.z₀ : Rat)) / 7 * 420 = 180 * (I.z₀ : Rat) :=
      rat_nat_mul_div_mul (a := 3) (b := 7) (c := 420) (d := 180) _ (by omega) rfl
    have t4 : ((I.a - I.u - j.val : Nat) : Rat) * 420 = 420 * ((I.a - I.u - j.val : Nat) : Rat) := Rat.mul_comm _ _
    have t5 : (3 * (X : Rat)) / 28 * 420 = 45 * (X : Rat) :=
      rat_nat_mul_div_mul (a := 3) (b := 28) (c := 420) (d := 45) _ (by omega) rfl
    have t6 : (B : Rat) * ((3 : Rat) / 2) * 420 = 630 * (B : Rat) := by
      rw [Rat.mul_assoc]
      have h : (3 : Rat) / 2 * 420 = 630 := rat_nat_div_mul (a := 3) (b := 2) (c := 420) (d := 630) (by omega) rfl
      rw [h, Rat.mul_comm]
    have t7 : ((j.val - B : Nat) : Rat) * 2 * 420 = 840 * ((j.val - B : Nat) : Rat) := by
      rw [Rat.mul_assoc]
      have h : (2 : Rat) * 420 = 840 := by
        change ((2 : Nat) : Rat) * ((420 : Nat) : Rat) = ((840 : Nat) : Rat); rw [← Rat.natCast_mul]
      rw [h, Rat.mul_comm]
    rw [t1, t2, t3, t4, t5, t6, t7]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  rw [hL420, hR420] at hmul
  have hnat : 420 * I.t + 315 * I.q + 42 * cLam <
      280 * I.u + 180 * I.q + 180 * I.z₀ + 420 * (I.a - I.u - j.val) + 45 * X +
      630 * B + 840 * (j.val - B) := by
    exact_mod_cast hmul
  have hZ_le : Z ≤ I.z₀ := by dsimp only [Z]; split <;> omega
  have hz₀_def : I.z₀ = I.h - I.L := rfl
  omega

end CoreInput

end Pinwheel.ThreeVisits.OuterPressure
