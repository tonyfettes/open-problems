import Pinwheel.ThreeVisits.OuterPressure.Bounds

namespace Pinwheel.ThreeVisits.OuterPressure

namespace CoreInput

variable (I : CoreInput)

/-!
# Section 2 adjustment, Section 4 capacity claim, and Section 5 crossing inequality
(`outer_pressure.md`, zero-search deterministic proofs)
-/

/-! ## Section 2: The `2a > 3t` adjustment loop -/

/-- Decrease `a` while `2a > 3t + 1` and `s_{r - a + 1} < a - t - ⌊t/2⌋`. -/
def adjustA (I : CoreInput) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if 2 * (k + 1) > 3 * I.t + 1 then
      if h : I.r - (k + 1) < I.r then
        if I.s ⟨I.r - (k + 1), h⟩ < (k + 1) - I.t - I.t / 2 then
          I.adjustA k
        else k + 1
      else k + 1
    else k + 1

/-- Final active middle count `a` after the Section 2 adjustment. -/
def a : Nat := I.adjustA I.a₀

/-- Inactive middle count `d = r - a`. -/
def d : Nat := I.r - I.a

/-- Deficit `h = (t - a)_+`. -/
def h : Nat := I.t - I.a

/-- Surplus `w = (a - t)_+`, `e = min(w, ⌊t/2⌋)`, `l = w - e`. -/
def w : Nat := I.a - I.t
def e : Nat := min I.w (I.t / 2)
def l : Nat := I.w - I.e

theorem adjustA_le (k : Nat) : I.adjustA k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold adjustA
    split
    · split
      · split
        · exact Nat.le_trans ih (Nat.le_succ k)
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · exact Nat.le_refl _

theorem a_le_a₀ : I.a ≤ I.a₀ := I.adjustA_le I.a₀
theorem a_le_r : I.a ≤ I.r := Nat.le_trans I.a_le_a₀ I.a₀_le_r

/-- If `a` is decreased by `adjustA`, then `3 * t ≤ 2 * a` and `a` satisfies the stopping test. -/
theorem adjustA_props : ∀ k ≤ I.a₀,
    (I.adjustA k = k ∨ (3 * I.t ≤ 2 * I.adjustA k ∧ I.adjustA k < k)) ∧
    (2 * I.adjustA k > 3 * I.t + 1 → ∀ hlt : I.r - I.adjustA k < I.r,
      I.adjustA k - I.t - I.t / 2 ≤ I.s ⟨I.r - I.adjustA k, hlt⟩) := by
  intro k
  induction k with
  | zero =>
    intro _; refine ⟨Or.inl rfl, fun h => by simp [adjustA] at h⟩
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    unfold adjustA
    by_cases h1 : 2 * (k + 1) > 3 * I.t + 1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : I.r - (k + 1) < I.r
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : I.s ⟨I.r - (k + 1), h2⟩ < (k + 1) - I.t - I.t / 2
        · simp only [h3, ↓reduceIte]
          refine ⟨Or.inr ⟨?_, ?_⟩, hih.2⟩
          · rcases hih.1 with heq | ⟨hge, _⟩
            · rw [heq]; omega
            · exact hge
          · have := I.adjustA_le k; omega
        · simp only [h3, ↓reduceIte]
          exact ⟨Or.inl trivial, fun _ _ => by omega⟩
      · simp only [h2, ↓reduceDIte]
        exact ⟨Or.inl trivial, fun _ hlt => hlt.elim⟩
    · simp only [h1, ↓reduceIte]
      exact ⟨Or.inl trivial, fun hgt => hgt.elim⟩

/-- If `l = 0` (the ordinary case), the adjustment loop did not decrease `a₀`, so `a = a₀`! -/
theorem a_eq_a₀_of_l_eq_zero (hl : I.l = 0) : I.a = I.a₀ := by
  by_cases heq : I.a = I.a₀
  · exact heq
  · -- Trace the last step where `adjustA` moved from `a + 1` to `a`:
    -- We have `a < a₀`, and `a` satisfies `3 * t ≤ 2 * a` and `l = 0` (`a - t ≤ t / 2`).
    -- That forces `t` even and `a = 3 * (t / 2)`, so at step `a + 1`, the tested slack was `< 1`,
    -- contradicting `(3)` at `a₀`!
    have hprops := (I.adjustA_props I.a₀ (Nat.le_refl _)).1
    have h3t : 3 * I.t ≤ 2 * I.a := by
      rcases hprops with h | ⟨hge, _⟩
      · exact absurd h heq
      · exact hge
    have hle_half : I.a - I.t ≤ I.t / 2 := by
      unfold l e w at hl; omega
    -- Together `3 * t ≤ 2 * a` and `a - t ≤ t / 2` force `2 * a = 3 * t` and `t % 2 = 0`!
    -- Even better: check the exact index `k` where `adjustA (k + 1) = adjustA k = a`!
    have ha_lt : I.a < I.a₀ := by have := I.a_le_a₀; omega
    have hlast : ∀ m ≤ I.a₀, I.adjustA m < m →
        ∃ hlt : I.r - (I.adjustA m + 1) < I.r,
          I.s ⟨I.r - (I.adjustA m + 1), hlt⟩ < (I.adjustA m + 1) - I.t - I.t / 2 := by
      intro m
      induction m with
      | zero => intro _ hlt; omega
      | succ m ih =>
        intro hm hlt
        unfold adjustA at hlt ⊢
        by_cases h1 : 2 * (m + 1) > 3 * I.t + 1
        · simp only [h1, ↓reduceIte] at hlt ⊢
          by_cases h2 : I.r - (m + 1) < I.r
          · simp only [h2, ↓reduceDIte] at hlt ⊢
            by_cases h3 : I.s ⟨I.r - (m + 1), h2⟩ < (m + 1) - I.t - I.t / 2
            · simp only [h3, ↓reduceIte] at hlt ⊢
              by_cases heq' : I.adjustA m = m
              · refine ⟨by rw [heq']; exact h2, ?_⟩
                have hidx' : (⟨I.r - (I.adjustA m + 1), by rw [heq']; exact h2⟩ : Fin I.r) =
                    ⟨I.r - (m + 1), h2⟩ := by apply Fin.ext; dsimp; rw [heq']
                rw [hidx', heq']; exact h3
              · exact ih (by omega) (by have := I.adjustA_le m; omega)
            · simp only [h3, ↓reduceIte] at hlt; omega
          · simp only [h2, ↓reduceDIte] at hlt; omega
        · simp only [h1, ↓reduceIte] at hlt; omega
    rcases hlast I.a₀ (Nat.le_refl _) ha_lt with ⟨hlt_a, hs_a⟩
    change I.s ⟨I.r - (I.a + 1), hlt_a⟩ < (I.a + 1) - I.t - I.t / 2 at hs_a
    have hzero : I.s ⟨I.r - (I.a + 1), hlt_a⟩ = 0 := by omega
    -- Contradiction with `(3)` at `a₀`, since `r - (a + 1) = r - a₀ + (a₀ - a - 1)` is active in `a₀`!
    have hqual := (I.suffixQualifies_iff I.a₀_le_r).mp I.a₀_qualifies ⟨I.a₀ - I.a - 1, by omega⟩
    have hidx : (⟨I.r - I.a₀ + (I.a₀ - I.a - 1), by have := I.a₀_le_r; omega⟩ : Fin I.r) =
        ⟨I.r - (I.a + 1), hlt_a⟩ := by
      apply Fin.ext; dsimp; have := I.a₀_le_r; omega
    rw [hidx, hzero] at hqual
    omega

/-- In the large surplus case (`l > 0`), `h = 0`, `e = t / 2`, `a = 3 * e + o + l`,
and every active slack is at least `max q l` (and at least its 1-based rank `i + 1`). -/
theorem large_surplus_slacks (hl : 0 < I.l) (i : Fin I.a) :
    max (i.val + 1) (max I.q I.l) ≤ I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ := by
  have hi := i.isLt
  have hqual := (I.suffixQualifies_iff I.a₀_le_r).mp I.a₀_qualifies
    ⟨I.a₀ - I.a + i.val, by have := I.a_le_a₀; omega⟩
  have hidx : (⟨I.r - I.a₀ + (I.a₀ - I.a + i.val), by have := I.a₀_le_r; have := I.a_le_a₀; omega⟩ : Fin I.r) =
      ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ := by
    apply Fin.ext; dsimp only [d]; have := I.a₀_le_r; have := I.a_le_a₀; omega
  rw [hidx] at hqual
  dsimp only at hqual
  have hge_iq : max (i.val + 1) I.q ≤ I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ := by
    have := I.a_le_a₀; omega
  have hge_l : I.l ≤ I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ := by
    by_cases hbig : 2 * I.a > 3 * I.t + 1
    · have hlt_r : I.r - I.adjustA I.a₀ < I.r := by
        change I.r - I.a < I.r; have := I.a_le_r; omega
      have hstop := (I.adjustA_props I.a₀ (Nat.le_refl _)).2 hbig hlt_r
      have hsort := I.hs_sorted ⟨I.r - I.a, by have := I.a_le_r; omega⟩
        ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩
        (show I.r - I.a ≤ I.d + i.val by unfold d; omega)
      have hl_eq : I.l = I.a - I.t - I.t / 2 := by unfold l e w at hl ⊢; omega
      change I.a - I.t - I.t / 2 ≤ I.s ⟨I.r - I.a, by have := I.a_le_r; omega⟩ at hstop
      omega
    · have hl1 : I.l = 1 := by unfold l e w at hl ⊢; omega
      omega
  omega

/-- Every active slack after adjustment still satisfies `max (i + 1) q ≤ s_{d + i}`. -/
theorem active_slack_ge (i : Fin I.a) :
    max (i.val + 1) (max I.q (I.q + I.h - I.L)) ≤
      I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ := by
  by_cases hl : I.l = 0
  · have ha : I.a = I.a₀ := I.a_eq_a₀_of_l_eq_zero hl
    have hqual := (I.suffixQualifies_iff I.a₀_le_r).mp I.a₀_qualifies ⟨i.val, by omega⟩
    have hidx : (⟨I.r - I.a₀ + i.val, by have := I.a₀_le_r; omega⟩ : Fin I.r) =
        ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ := by
      apply Fin.ext; dsimp only [d]; omega
    rw [hidx] at hqual
    have hheq : I.h = I.t - I.a₀ := by unfold h; rw [ha]
    rw [hheq]; exact hqual
  · have hls := I.large_surplus_slacks (by omega) i
    have hh0 : I.h = 0 := by unfold h; unfold l e w at hl; omega
    rw [hh0]; omega

/-! ## Section 4: Ordinary case (`l = 0`) definitions and elementary weight bounds -/

/-- Number of urgent active tasks: slacks strictly below `max(2a, q + a)`. -/
def u : Nat :=
  (List.finRange I.a).countP (fun i =>
    decide (I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ < max (2 * I.a) (I.q + I.a)))

/-- Additional paired columns `p = max(0, max_{1 ≤ j ≤ t} (j - 2e - (E_j - 2D - u)_+))`. -/
def p : Nat :=
  ((List.finRange I.t).map (fun j =>
    (j.val + 1) - 2 * I.e - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)))).foldl max 0

/-- Total number of high middle tasks `m = h + p`. -/
def m : Nat := I.h + I.p

/-- `C = ⌈(D + q) / 2⌉ = (D + q + 1) / 2`. -/
def C : Nat := (I.D + I.q + 1) / 2

/-- `G = #{i > d : s_i ≥ C + 2a}`. -/
def G : Nat :=
  (List.finRange I.a).countP (fun i =>
    decide (I.C + 2 * I.a ≤ I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩))

/-- `z₀ = (h - L)_+`. -/
def z₀ : Nat := I.h - I.L

/-- `f = min(G, h)` if `p > 0`, else `0`. -/
def f : Nat := if 0 < I.p then min I.G I.h else 0

/-- `z = (m - G)_+` if `p > 0`, else `z₀`. -/
def z : Nat := if 0 < I.p then I.m - I.G else I.z₀

/-- `J = f + z`. -/
def J : Nat := I.f + I.z

/-- `K = ⌈(D + q + u + J) / 2⌉ = (D + q + u + J + 1) / 2`. -/
def K : Nat := (I.D + I.q + I.u + I.J + 1) / 2

theorem u_le_a : I.u ≤ I.a := by
  unfold u
  have := List.countP_le_length
    (p := fun i : Fin I.a => decide (I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ < max (2 * I.a) (I.q + I.a)))
    (l := List.finRange I.a)
  simpa using this

theorem G_le_a : I.G ≤ I.a := by
  unfold G
  have := List.countP_le_length
    (p := fun i : Fin I.a => decide (I.C + 2 * I.a ≤ I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩))
    (l := List.finRange I.a)
  simpa using this

/-- Equation `(5)`: `E_{2e + p + i} ≥ 2D + u + i` for `1 ≤ i ≤ t - 2e - p`
(0-indexed: for `j : Fin t` with `2e + p ≤ j.val`, `2D + u + (j.val + 1 - 2e - p) ≤ E j`). -/
theorem eq5 (j : Fin I.t) (hj : 2 * I.e + I.p ≤ j.val) :
    2 * I.D + I.u + (j.val + 1 - 2 * I.e - I.p) ≤ I.E ⟨j.val, by have := I.t_le_n; omega⟩ := by
  have hmem : (j.val + 1) - 2 * I.e - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)) ∈
      (List.finRange I.t).map (fun j =>
        (j.val + 1) - 2 * I.e - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u))) :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hle : (j.val + 1) - 2 * I.e - (I.E ⟨j.val, by have := I.t_le_n; omega⟩ - (2 * I.D + I.u)) ≤ I.p :=
    foldl_max_ge_mem _ 0 hmem
  omega

/-- Sorted prefix characterisation for `u`: `s_{d + i} < max(2a, q + a) ↔ i < u`. -/
theorem urgent_iff (i : Fin I.a) :
    I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ < max (2 * I.a) (I.q + I.a) ↔
      i.val < I.u := by
  let B := max (2 * I.a) (I.q + I.a)
  let ls := (List.finRange I.a).map (fun k => I.s ⟨I.d + k.val, by have := I.a_le_r; unfold d; omega⟩)
  have hsort : ls.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    have hpw : (List.finRange I.a).Pairwise (fun x y => x.val < y.val) := by
      rw [List.pairwise_iff_getElem]; intro x y hx hy hxy; simp [hxy]
    exact hpw.imp (fun {x y} hxy => I.hs_sorted _ _ (show I.d + x.val ≤ I.d + y.val by omega))
  have haux : ∀ (l : List Nat), l.Pairwise (· ≤ ·) → ∀ (idx : Fin l.length),
      l[idx] < B ↔ idx.val < l.countP (fun x => decide (x < B)) := by
    intro l hs
    induction l with
    | nil => intro idx; exact Fin.elim0 idx
    | cons x xs ih =>
      have hpw := List.pairwise_cons.mp hs
      intro idx
      cases idx using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, List.countP_cons]
        by_cases hx : x < B
        · simp [hx]
        · have hz : xs.countP (fun y => decide (y < B)) = 0 := by
            rw [List.countP_eq_zero]; intro y hy; have := hpw.1 y hy; simp [show ¬(y < B) by omega]
          simp [hx, hz]
      | succ j =>
        simp only [Fin.val_succ, List.countP_cons]
        by_cases hx : x < B
        · simp only [hx, decide_true, ↓reduceIte]
          have hih := ih hpw.2 j
          exact ⟨fun h => by have := hih.mp h; omega, fun h => hih.mpr (by omega)⟩
        · have hz : xs.countP (fun y => decide (y < B)) = 0 := by
            rw [List.countP_eq_zero]; intro y hy; have := hpw.1 y hy; simp [show ¬(y < B) by omega]
          have hge : ¬(xs[j] < B) := by have := hpw.1 xs[j] (List.getElem_mem j.isLt); omega
          simpa [hx, hz] using hge
  have hcnt : I.u = ls.countP (fun x => decide (x < B)) := by
    unfold u; dsimp only [ls, B]; rw [List.countP_map]; rfl
  have := haux ls hsort ⟨i.val, by simp [ls]⟩
  rw [hcnt]
  simpa [ls, B] using this

/-- Sorted suffix characterisation for `G`: `C + 2a ≤ s_{d + i} ↔ a - G ≤ i`. -/
theorem large_G_iff (i : Fin I.a) :
    I.C + 2 * I.a ≤ I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ ↔
      I.a - I.G ≤ i.val := by
  let B := I.C + 2 * I.a
  let cntLt := (List.finRange I.a).countP (fun k => decide (I.s ⟨I.d + k.val, by have := I.a_le_r; unfold d; omega⟩ < B))
  have hsum : cntLt + I.G = I.a := by
    have hgen : ∀ (l : List (Fin I.a)),
        l.countP (fun k => decide (I.s ⟨I.d + k.val, by have := I.a_le_r; unfold d; omega⟩ < B)) +
        l.countP (fun k => decide (B ≤ I.s ⟨I.d + k.val, by have := I.a_le_r; unfold d; omega⟩)) = l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.countP_cons, List.length_cons]
        by_cases h : I.s ⟨I.d + x.val, by have := I.a_le_r; unfold d; omega⟩ < B
        · simp [h, show ¬(B ≤ I.s ⟨I.d + x.val, by have := I.a_le_r; unfold d; omega⟩) by omega]; omega
        · simp [h, show B ≤ I.s ⟨I.d + x.val, by have := I.a_le_r; unfold d; omega⟩ by omega]; omega
    have := hgen (List.finRange I.a)
    simpa [cntLt, G, B] using this
  let ls := (List.finRange I.a).map (fun k => I.s ⟨I.d + k.val, by have := I.a_le_r; unfold d; omega⟩)
  have hsort : ls.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    have hpw : (List.finRange I.a).Pairwise (fun x y => x.val < y.val) := by
      rw [List.pairwise_iff_getElem]; intro x y hx hy hxy; simp [hxy]
    exact hpw.imp (fun {x y} hxy => I.hs_sorted _ _ (show I.d + x.val ≤ I.d + y.val by omega))
  have haux : ∀ (l : List Nat), l.Pairwise (· ≤ ·) → ∀ (idx : Fin l.length),
      l[idx] < B ↔ idx.val < l.countP (fun x => decide (x < B)) := by
    intro l hs
    induction l with
    | nil => intro idx; exact Fin.elim0 idx
    | cons x xs ih =>
      have hpw := List.pairwise_cons.mp hs
      intro idx
      cases idx using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, List.countP_cons]
        by_cases hx : x < B
        · simp [hx]
        · have hz : xs.countP (fun y => decide (y < B)) = 0 := by
            rw [List.countP_eq_zero]; intro y hy; have := hpw.1 y hy; simp [show ¬(y < B) by omega]
          simp [hx, hz]
      | succ j =>
        simp only [Fin.val_succ, List.countP_cons]
        by_cases hx : x < B
        · simp only [hx, decide_true, ↓reduceIte]
          have hih := ih hpw.2 j
          exact ⟨fun h => by have := hih.mp h; omega, fun h => hih.mpr (by omega)⟩
        · have hz : xs.countP (fun y => decide (y < B)) = 0 := by
            rw [List.countP_eq_zero]; intro y hy; have := hpw.1 y hy; simp [show ¬(y < B) by omega]
          have hge : ¬(xs[j] < B) := by have := hpw.1 xs[j] (List.getElem_mem j.isLt); omega
          simpa [hx, hz] using hge
  have hcnt : cntLt = ls.countP (fun x => decide (x < B)) := by
    dsimp only [cntLt, ls, B]; rw [List.countP_map]; rfl
  have hlt := haux ls hsort ⟨i.val, by simp [ls]⟩
  rw [← hcnt] at hlt
  have hlt' : I.s ⟨I.d + i.val, by have := I.a_le_r; unfold d; omega⟩ < B ↔ i.val < cntLt := by
    simpa [ls, B] using hlt
  omega

/-- Elementary weight bound for urgent tasks: if `x ≤ 2a + q`, then
`weight D x ≤ 2 / 3 + 3 * q / (7 * r)`. -/
theorem weight_urgent_bound {x : Nat} (hx : x ≤ 2 * I.a + I.q) :
    weight I.D x ≤ (2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat)) := by
  have hD_pos := I.hD_pos
  have hr_pos : (0 : Rat) < (I.r : Rat) := rat_natCast_pos I.hr
  have h7r_pos : (0 : Rat) < 7 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
  have hD_ge_7a : 7 * I.a ≤ I.D := by have := I.a_le_r; have := I.hDr; omega
  have hmono : weight I.D x ≤ weight I.D (2 * I.a + I.q) := weight_mono hD_pos hx
  have h1 : weight I.D (2 * I.a + I.q) ≤ (2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat)) := by
    unfold weight
    have hpos : (0 : Rat) < (I.D : Rat) + ((2 * I.a + I.q : Nat) : Rat) :=
      rat_add_pos_of_pos_of_nonneg (rat_natCast_pos hD_pos) Rat.natCast_nonneg
    rw [rat_div_le_iff hpos]
    -- Clear denominator `21 * r > 0` to `Nat` + `omega`!
    have h21r_pos : (0 : Rat) < ((21 * I.r : Nat) : Rat) := rat_natCast_pos (by have := I.hr; omega)
    apply rat_le_of_mul_le_mul_right h21r_pos
    have hnat : 3 * (2 * I.a + I.q) * (21 * I.r) ≤
        (14 * I.r + 9 * I.q) * (I.D + (2 * I.a + I.q)) := by
      -- `126 a r + 63 q r ≤ 14 r D + 28 a r + 14 q r + 9 q D + 18 a q + 9 q^2`
      -- Check: `98 a r ≤ 14 r D` (since `7a ≤ D`) and `49 q r ≤ 7 q D ≤ 9 q D` (since `7r ≤ D`)!
      have h1 : 98 * I.a * I.r ≤ 14 * I.r * I.D := by
        have := Nat.mul_le_mul_left (14 * I.r) hD_ge_7a
        have hL : 14 * I.r * (7 * I.a) = 98 * I.a * I.r := by
          rw [Nat.mul_assoc 14 I.r, Nat.mul_left_comm I.r 7 I.a, ← Nat.mul_assoc 14 7,
              Nat.mul_comm I.r I.a, ← Nat.mul_assoc]
        exact hL ▸ this
      have h2 : 49 * I.q * I.r ≤ 9 * I.q * I.D := by
        have h7 := Nat.mul_le_mul_left (7 * I.q) I.hDr
        have hL : 7 * I.q * (7 * I.r) = 49 * I.q * I.r := by
          rw [Nat.mul_assoc 7 I.q, Nat.mul_left_comm I.q 7 I.r, ← Nat.mul_assoc 7 7, ← Nat.mul_assoc]
        have hR : 7 * I.q * I.D ≤ 9 * I.q * I.D := Nat.mul_le_mul_right I.D (Nat.mul_le_mul_right I.q (by omega))
        exact Nat.le_trans (hL ▸ h7) hR
      have hLHS : 3 * (2 * I.a + I.q) * (21 * I.r) = 126 * I.a * I.r + 63 * I.q * I.r := by
        simp only [Nat.mul_add, Nat.add_mul]
        have t1 : 3 * (2 * I.a) * (21 * I.r) = 126 * I.a * I.r := by
          rw [← Nat.mul_assoc 3 2, Nat.mul_assoc 6 I.a, Nat.mul_left_comm I.a 21 I.r,
              ← Nat.mul_assoc 6 21, ← Nat.mul_assoc]
        have t2 : 3 * I.q * (21 * I.r) = 63 * I.q * I.r := by
          rw [Nat.mul_assoc 3 I.q, Nat.mul_left_comm I.q 21 I.r, ← Nat.mul_assoc 3 21, ← Nat.mul_assoc]
        omega
      have hRHS_ge : 14 * I.r * I.D + 28 * I.a * I.r + 14 * I.q * I.r + 9 * I.q * I.D ≤
          (14 * I.r + 9 * I.q) * (I.D + (2 * I.a + I.q)) := by
        simp only [Nat.mul_add, Nat.add_mul]
        have t1 : 14 * I.r * (2 * I.a) = 28 * I.a * I.r := by
          rw [Nat.mul_assoc 14 I.r, Nat.mul_left_comm I.r 2 I.a, ← Nat.mul_assoc 14 2,
              Nat.mul_comm I.r I.a, ← Nat.mul_assoc]
        have t2 : 14 * I.r * I.q = 14 * I.q * I.r := by
          rw [Nat.mul_assoc 14 I.r I.q, Nat.mul_comm I.r I.q, ← Nat.mul_assoc]
        omega
      have hsum12 : 98 * I.a * I.r + 28 * I.a * I.r = 126 * I.a * I.r := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      have hsum34 : 49 * I.q * I.r + 14 * I.q * I.r = 63 * I.q * I.r := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    have hL : 3 * ((2 * I.a + I.q : Nat) : Rat) * ((21 * I.r : Nat) : Rat) =
        ((3 * (2 * I.a + I.q) * (21 * I.r) : Nat) : Rat) := by
      simp only [Rat.natCast_mul]; rfl
    have hR : ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) *
        ((I.D : Rat) + ((2 * I.a + I.q : Nat) : Rat)) * ((21 * I.r : Nat) : Rat) =
        (((14 * I.r + 9 * I.q) * (I.D + (2 * I.a + I.q)) : Nat) : Rat) := by
      rw [rat_mul_right_comm, Rat.add_mul]
      have t1 : (2 : Rat) / 3 * ((21 * I.r : Nat) : Rat) = ((14 * I.r : Nat) : Rat) := by
        rw [Rat.natCast_mul, ← Rat.mul_assoc]
        have h14 : (2 : Rat) / 3 * ((21 : Nat) : Rat) = ((14 : Nat) : Rat) :=
          rat_nat_div_mul (a := 2) (b := 3) (c := 21) (d := 14) (by omega) rfl
        rw [h14]; simp only [Rat.natCast_mul]
      have t2 : (3 * (I.q : Rat)) / (7 * (I.r : Rat)) * ((21 * I.r : Nat) : Rat) = ((9 * I.q : Nat) : Rat) := by
        have h21r : ((21 * I.r : Nat) : Rat) = 3 * (7 * (I.r : Rat)) := by
          have : 21 * I.r = 3 * (7 * I.r) := by omega
          rw [this]; simp only [Rat.natCast_mul]; rfl
        rw [h21r, Rat.mul_comm 3 (7 * (I.r : Rat)), ← Rat.mul_assoc,
            rat_div_mul_cancel (rat_ne_zero_of_pos h7r_pos), Rat.mul_comm _ (3 : Rat), ← Rat.mul_assoc]
        have h9 : (3 : Rat) * 3 = 9 := by
          change ((3 : Nat) : Rat) * ((3 : Nat) : Rat) = ((9 : Nat) : Rat); rw [← Rat.natCast_mul]
        rw [h9]; simp only [Rat.natCast_mul]; rfl
      rw [t1, t2]
      simp only [Rat.natCast_add, Rat.natCast_mul]
    rw [hL, hR]
    exact rat_natCast_le hnat
  exact Rat.le_trans hmono h1

/-- Equation `(6)` in the ordinary case (`l = 0`, so `a = a₀`):
`∑_{i < d + u} weight D (s i) ≤ 2u/3 + 3(d + u)q/(7r) + 3d z₀/(7r)`. -/
theorem eq6 (hl : I.l = 0) :
    finSum (fun i : Fin (I.d + I.u) =>
      weight I.D (I.s ⟨i.val, by have := I.u_le_a; have := I.a_le_r; unfold d; omega⟩)) ≤
    (2 * (I.u : Rat)) / 3 +
    (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
    (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) := by
  have ha_eq : I.a = I.a₀ := I.a_eq_a₀_of_l_eq_zero hl
  have hD_pos := I.hD_pos
  have hr_pos : (0 : Rat) < (I.r : Rat) := rat_natCast_pos I.hr
  have h7r_pos : (0 : Rat) < 7 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
  have hdu_le_r : I.d + I.u ≤ I.r := by have := I.u_le_a; have := I.a_le_r; unfold d; omega
  -- Helper: any `k` urgent tasks in `d .. d + u - 1` have weight sum `≤ k * (2/3 + 3q/(7r))`.
  have hurgent_pt : ∀ (idx : Nat) (h1 : I.d ≤ idx) (h2 : idx < I.d + I.u),
      weight I.D (I.s ⟨idx, by omega⟩) ≤ (2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat)) := by
    intro idx h1 h2
    have hlt : I.s ⟨I.d + (idx - I.d), by omega⟩ < max (2 * I.a) (I.q + I.a) :=
      (I.urgent_iff ⟨idx - I.d, by have := I.u_le_a; omega⟩).mpr (show idx - I.d < I.u by omega)
    have heq : (⟨I.d + (idx - I.d), by omega⟩ : Fin I.r) = ⟨idx, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [heq] at hlt
    exact I.weight_urgent_bound (by omega)
  -- Helper: `m * (3 * x / D) ≤ 3 * m * x / (7 * r)`.
  have hlin : ∀ (m x : Nat), (m : Rat) * ((3 * (x : Rat)) / (I.D : Rat)) ≤
      (3 * (m : Rat) * (x : Rat)) / (7 * (I.r : Rat)) := by
    intro m x
    rw [rat_mul_div_assoc, rat_mul_left_comm (m : Rat) 3 (x : Rat), ← Rat.mul_assoc 3]
    have hDr_r : 7 * (I.r : Rat) ≤ (I.D : Rat) := by
      have : ((7 * I.r : Nat) : Rat) ≤ (I.D : Rat) := rat_natCast_le I.hDr
      simpa [Rat.natCast_mul] using this
    exact rat_div_le_div_of_le_right
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 3) (Rat.natCast_nonneg (a := m))) (Rat.natCast_nonneg (a := x)))
      h7r_pos hDr_r
  by_cases hd0 : I.d = 0
  · -- `d = 0`: all `u` tasks are urgent!
    have hsum : finSum (fun i : Fin (I.d + I.u) => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
        ((I.d + I.u : Nat) : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) := by
      rw [← finSum_const]
      exact finSum_le (fun i => hurgent_pt i.val (by omega) i.isLt)
    have h0cast : ((0 : Nat) : Rat) = 0 := rfl
    have hrew : ((I.d + I.u : Nat) : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) =
        (2 * (I.u : Rat)) / 3 + (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
        (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) := by
      rw [Rat.mul_add, rat_mul_div_assoc, rat_mul_div_assoc, rat_mul_left_comm _ 3 (I.q : Rat),
          ← Rat.mul_assoc 3, hd0, Nat.zero_add, h0cast, Rat.mul_zero, Rat.zero_mul,
          Rat.div_def (0 : Rat), Rat.zero_mul, Rat.add_zero, Rat.mul_comm (I.u : Rat) 2]
    rwa [hrew] at hsum
  · -- `d > 0`: `a₀ < r`, so witness `i₀ ≤ a₀` from `(4)` applies!
    have ha₀_lt : I.a₀ < I.r := by unfold d at hd0; omega
    rcases I.a₀_witness ha₀_lt with ⟨i₀, hi₀_le, hsi₀⟩
    let Q₀ := I.q + I.z₀
    have hQ₀_eq : I.q + (I.t - I.a₀ - I.L) = Q₀ := by unfold Q₀ z₀ h; rw [ha_eq]
    rw [hQ₀_eq] at hsi₀
    by_cases hcase : i₀ ≥ Q₀ - 1
    · -- Witness `i₀ ≥ Q₀ - 1`, so `s_{d + i₀ - 1} ≤ i₀ ≤ a₀`.
      by_cases hi₀0 : i₀ = 0
      · -- `s_{d - 1} = 0`, so first `d` tasks have weight `0`!
        rw [finSum_split (by omega : I.d ≤ I.d + I.u)]
        have hleft : finSum (fun i : Fin I.d => weight I.D (I.s ⟨i.val, by omega⟩)) = 0 := by
          have h0 : (fun i : Fin I.d => weight I.D (I.s ⟨i.val, by omega⟩)) = fun _ => 0 := by
            funext i
            have hi := i.isLt
            have hle : I.s ⟨i.val, by omega⟩ ≤ 0 := by
              have hs := I.hs_sorted ⟨i.val, by omega⟩ ⟨I.r - (I.a₀ + 1) + i₀, by omega⟩
                (show i.val ≤ I.r - (I.a₀ + 1) + i₀ by unfold d at hi; omega)
              omega
            have hzero : I.s ⟨i.val, by omega⟩ = 0 := by omega
            rw [hzero]; unfold weight; simp [Rat.div_def, Rat.zero_mul]
          rw [h0, finSum_const, Rat.mul_zero]
        have hright : finSum (fun i : Fin (I.d + I.u - I.d) =>
            weight I.D (I.s ⟨I.d + i.val, by omega⟩)) ≤
            (I.u : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) := by
          have hlen : I.d + I.u - I.d = I.u := by omega
          have h1 : finSum (fun i : Fin (I.d + I.u - I.d) => weight I.D (I.s ⟨I.d + i.val, by omega⟩)) ≤
              ((I.d + I.u - I.d : Nat) : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) := by
            rw [← finSum_const]
            exact finSum_le (fun i => hurgent_pt (I.d + i.val) (by omega) (by have := i.isLt; omega))
          have hrew : ((I.d + I.u - I.d : Nat) : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) =
              (I.u : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) := by rw [hlen]
          rwa [hrew] at h1
        rw [hleft, Rat.zero_add]
        have hstep : (I.u : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) ≤
            (2 * (I.u : Rat)) / 3 +
            (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
            (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) := by
          rw [Rat.mul_add, rat_mul_div_assoc, rat_mul_div_assoc, Rat.mul_comm (I.u : Rat) 2,
              rat_mul_left_comm (I.u : Rat) 3 (I.q : Rat), ← Rat.mul_assoc 3]
          have hu_le_du : (3 * (I.u : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) ≤
              (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) :=
            rat_div_le_div_of_le_left h7r_pos
              (Rat.mul_le_mul_of_nonneg_right
                (Rat.mul_le_mul_of_nonneg_left (rat_natCast_le (by omega)) (by decide))
                Rat.natCast_nonneg)
          have h1 := (Rat.add_le_add_left (c := (2 * (I.u : Rat)) / 3)).mpr hu_le_du
          have hz_nn : (0 : Rat) ≤ (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) :=
            rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg) h7r_pos
          have h2 := (Rat.add_le_add_left (c := (2 * (I.u : Rat)) / 3 +
              (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)))).mpr hz_nn
          rw [Rat.add_zero] at h2
          exact Rat.le_trans h1 h2
        exact Rat.le_trans hright hstep
      · -- `i₀ ≥ 1`, so `i₀ ≤ a₀ < 2 * a₀`, hence `i₀ ≤ u`!
        have hi₀_le_u : i₀ ≤ I.u := by
          have hlt_u : I.s ⟨I.d + (i₀ - 1), by have := I.a_le_r; unfold d; omega⟩ < max (2 * I.a) (I.q + I.a) := by
            have heq : (⟨I.d + (i₀ - 1), by have := I.a_le_r; unfold d; omega⟩ : Fin I.r) =
                ⟨I.r - (I.a₀ + 1) + i₀, by omega⟩ := by
              apply Fin.ext; dsimp only [d]; omega
            rw [heq]; omega
          have h1 : i₀ - 1 < I.u := (I.urgent_iff ⟨i₀ - 1, by omega⟩).mp hlt_u
          omega
        rw [finSum_split (by omega : I.d + i₀ ≤ I.d + I.u)]
        have hleft : finSum (fun i : Fin (I.d + i₀) => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
            (2 * (i₀ : Rat)) / 3 := by
          have h1 : finSum (fun i : Fin (I.d + i₀) => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
              ((I.d + i₀ : Nat) : Rat) * ((3 * (i₀ : Rat)) / (I.D : Rat)) := by
            rw [← finSum_const]
            apply finSum_le; intro i
            have hi := i.isLt
            have hle : I.s ⟨i.val, by omega⟩ ≤ i₀ := by
              have hs := I.hs_sorted ⟨i.val, by omega⟩ ⟨I.r - (I.a₀ + 1) + i₀, by omega⟩
                (show i.val ≤ I.r - (I.a₀ + 1) + i₀ by unfold d at hi; omega)
              omega
            exact Rat.le_trans (weight_mono hD_pos hle) (weight_le_linear hD_pos i₀)
          have h2 := Rat.le_trans h1 (I.k_mul_3x_div_D_le (by omega : I.d + i₀ ≤ I.r) i₀)
          have h37_23 : (3 : Rat) / 7 ≤ (2 : Rat) / 3 := by
            rw [rat_div_le_iff (by decide : (0 : Rat) < 7)]
            apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 3)
            have hL : (3 : Rat) * 3 = ((9 : Nat) : Rat) := by
              change ((3 : Nat) : Rat) * ((3 : Nat) : Rat) = ((9 : Nat) : Rat); rw [← Rat.natCast_mul]
            have hR : (2 : Rat) / 3 * 7 * 3 = ((14 : Nat) : Rat) := by
              rw [rat_mul_right_comm, rat_div_mul_cancel (by decide : (3 : Rat) ≠ 0)]
              change ((2 : Nat) : Rat) * ((7 : Nat) : Rat) = ((14 : Nat) : Rat); rw [← Rat.natCast_mul]
            rw [hL, hR]; exact rat_natCast_le (by omega)
          have h3 := Rat.mul_le_mul_of_nonneg_right h37_23 (Rat.natCast_nonneg (a := i₀))
          rw [Rat.mul_comm ((2 : Rat) / 3), rat_mul_div_assoc, Rat.mul_comm (i₀ : Rat) 2] at h3
          exact Rat.le_trans h2 h3
        have hright : finSum (fun i : Fin (I.d + I.u - (I.d + i₀)) =>
            weight I.D (I.s ⟨I.d + i₀ + i.val, by omega⟩)) ≤
            ((I.u - i₀ : Nat) : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) := by
          have h1 : finSum (fun i : Fin (I.d + I.u - (I.d + i₀)) =>
              weight I.D (I.s ⟨I.d + i₀ + i.val, by omega⟩)) ≤
              ((I.d + I.u - (I.d + i₀) : Nat) : Rat) *
                ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) := by
            rw [← finSum_const]
            exact finSum_le (fun i => hurgent_pt (I.d + i₀ + i.val) (by omega) (by have := i.isLt; omega))
          have hlen : I.d + I.u - (I.d + i₀) = I.u - i₀ := by omega
          have hrew : ((I.d + I.u - (I.d + i₀) : Nat) : Rat) *
              ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) =
              ((I.u - i₀ : Nat) : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) := by
            rw [hlen]
          rwa [hrew] at h1
        have hsum := rat_add_le_add hleft hright
        rw [Rat.mul_add, rat_mul_div_assoc, rat_mul_div_assoc,
            Rat.mul_comm ((I.u - i₀ : Nat) : Rat) 2,
            rat_mul_left_comm ((I.u - i₀ : Nat) : Rat) 3 (I.q : Rat), ← Rat.mul_assoc 3,
            ← Rat.add_assoc, ← rat_add_div, ← Rat.mul_add, ← Rat.natCast_add,
            show i₀ + (I.u - i₀) = I.u by omega] at hsum
        have hq_le : (3 * ((I.u - i₀ : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) ≤
            (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) :=
          rat_div_le_div_of_le_left h7r_pos
            (Rat.mul_le_mul_of_nonneg_right
              (Rat.mul_le_mul_of_nonneg_left (rat_natCast_le (by omega)) (by decide))
              Rat.natCast_nonneg)
        have h1 := Rat.le_trans hsum ((Rat.add_le_add_left (c := (2 * (I.u : Rat)) / 3)).mpr hq_le)
        have hz_nn : (0 : Rat) ≤ (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) :=
          rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg) h7r_pos
        have h2 := (Rat.add_le_add_left (c := (2 * (I.u : Rat)) / 3 +
            (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)))).mpr hz_nn
        rw [Rat.add_zero] at h2
        exact Rat.le_trans h1 h2
    · -- Witness `i₀ < Q₀ - 1`: first `d` slacks are `≤ Q₀ = q + z₀`, next `u` are urgent!
      rw [finSum_split (by omega : I.d ≤ I.d + I.u)]
      have hleft : finSum (fun i : Fin I.d => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
          (3 * (I.d : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
          (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) := by
        have h1 : finSum (fun i : Fin I.d => weight I.D (I.s ⟨i.val, by omega⟩)) ≤
            (I.d : Rat) * ((3 * (Q₀ : Rat)) / (I.D : Rat)) := by
          rw [← finSum_const]
          apply finSum_le; intro i
          have hi := i.isLt
          have hle : I.s ⟨i.val, by omega⟩ ≤ Q₀ := by
            have hs := I.hs_sorted ⟨i.val, by omega⟩ ⟨I.r - (I.a₀ + 1) + i₀, by omega⟩
              (show i.val ≤ I.r - (I.a₀ + 1) + i₀ by unfold d at hi; omega)
            omega
          exact Rat.le_trans (weight_mono hD_pos hle) (weight_le_linear hD_pos Q₀)
        have h2 := Rat.le_trans h1 (hlin I.d Q₀)
        have hQ : (Q₀ : Rat) = (I.q : Rat) + (I.z₀ : Rat) := by dsimp only [Q₀]; rw [Rat.natCast_add]
        rwa [hQ, Rat.mul_add, rat_add_div] at h2
      have hright : finSum (fun i : Fin (I.d + I.u - I.d) =>
          weight I.D (I.s ⟨I.d + i.val, by omega⟩)) ≤
          (2 * (I.u : Rat)) / 3 + (3 * (I.u : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) := by
        have h1 : finSum (fun i : Fin (I.d + I.u - I.d) => weight I.D (I.s ⟨I.d + i.val, by omega⟩)) ≤
            ((I.d + I.u - I.d : Nat) : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) := by
          rw [← finSum_const]
          exact finSum_le (fun i => hurgent_pt (I.d + i.val) (by omega) (by have := i.isLt; omega))
        have hlen : I.d + I.u - I.d = I.u := by omega
        have hrew : ((I.d + I.u - I.d : Nat) : Rat) * ((2 : Rat) / 3 + (3 * (I.q : Rat)) / (7 * (I.r : Rat))) =
            (2 * (I.u : Rat)) / 3 + (3 * (I.u : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) := by
          rw [hlen, Rat.mul_add, rat_mul_div_assoc, rat_mul_div_assoc, Rat.mul_comm (I.u : Rat) 2,
              rat_mul_left_comm (I.u : Rat) 3 (I.q : Rat), Rat.mul_assoc]
        rwa [hrew] at h1
      have hsum := rat_add_le_add hleft hright
      have hrearr :
          (3 * (I.d : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
          (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) +
          ((2 * (I.u : Rat)) / 3 + (3 * (I.u : Rat) * (I.q : Rat)) / (7 * (I.r : Rat))) =
          (2 * (I.u : Rat)) / 3 +
          (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
          (3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat)) := by
        have hdu : (3 * (I.d : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) +
            (3 * (I.u : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) =
            (3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) := by
          rw [← rat_add_div, ← Rat.add_mul, ← Rat.mul_add, ← Rat.natCast_add]
        rw [Rat.add_comm ((2 * (I.u : Rat)) / 3), ← Rat.add_assoc,
            Rat.add_assoc ((3 * (I.d : Rat) * (I.q : Rat)) / (7 * (I.r : Rat))),
            Rat.add_comm ((3 * (I.d : Rat) * (I.z₀ : Rat)) / (7 * (I.r : Rat))),
            ← Rat.add_assoc, hdu,
            Rat.add_comm ((3 * ((I.d + I.u : Nat) : Rat) * (I.q : Rat)) / (7 * (I.r : Rat)) + _),
            ← Rat.add_assoc]
      rwa [hrearr] at hsum

/-- Shared bound: if `2 * x ≤ D + y`, then `weight D x ≤ 1 + 2y / (3D + y)`. -/
theorem weight_le_one_add_two_div {x y : Nat} (hxy : 2 * x ≤ I.D + y) :
    weight I.D x ≤ 1 + (2 * (y : Rat)) / (3 * (I.D : Rat) + (y : Rat)) := by
  have hD_pos := I.hD_pos
  have hpos : (0 : Rat) < (I.D : Rat) + (x : Rat) :=
    rat_add_pos_of_pos_of_nonneg (rat_natCast_pos hD_pos) Rat.natCast_nonneg
  have h3Dy_pos : (0 : Rat) < 3 * (I.D : Rat) + (y : Rat) :=
    rat_add_pos_of_pos_of_nonneg (Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)) Rat.natCast_nonneg
  unfold weight
  rw [rat_div_le_iff hpos]
  apply rat_le_of_mul_le_mul_right h3Dy_pos
  have hnat : 3 * x * (3 * I.D + y) ≤ (3 * I.D + 3 * y) * (I.D + x) := by
    have hmul : 3 * I.D * (2 * x) ≤ 3 * I.D * (I.D + y) := Nat.mul_le_mul_left (3 * I.D) hxy
    have hL : 3 * x * (3 * I.D + y) = 3 * I.D * (2 * x) + 3 * I.D * x + 3 * y * x := by
      rw [Nat.mul_add]
      have t1 : 3 * x * (3 * I.D) = 3 * I.D * (2 * x) + 3 * I.D * x := by
        have h33 : 3 * x * (3 * I.D) = 3 * I.D * (3 * x) := Nat.mul_comm (3 * x) (3 * I.D)
        have h21 : 3 * x = 2 * x + x := by omega
        rw [h33, h21, Nat.mul_add]
      have t2 : 3 * x * y = 3 * y * x := by
        rw [Nat.mul_assoc 3 x y, Nat.mul_comm x y, ← Nat.mul_assoc]
      omega
    have hR : (3 * I.D + 3 * y) * (I.D + x) = 3 * I.D * (I.D + y) + 3 * I.D * x + 3 * y * x := by
      rw [Nat.add_mul, Nat.mul_add (3 * I.D), Nat.mul_add (3 * y), Nat.mul_add (3 * I.D)]
      have t3 : 3 * y * I.D = 3 * I.D * y := by
        rw [Nat.mul_assoc 3 y I.D, Nat.mul_comm y I.D, ← Nat.mul_assoc]
      omega
    omega
  have hL : 3 * (x : Rat) * (3 * (I.D : Rat) + (y : Rat)) = ((3 * x * (3 * I.D + y) : Nat) : Rat) := by
    simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  have hR : (1 + (2 * (y : Rat)) / (3 * (I.D : Rat) + (y : Rat))) *
      ((I.D : Rat) + (x : Rat)) * (3 * (I.D : Rat) + (y : Rat)) =
      (((3 * I.D + 3 * y) * (I.D + x) : Nat) : Rat) := by
    rw [rat_mul_right_comm, Rat.add_mul, Rat.one_mul, rat_div_mul_cancel (rat_ne_zero_of_pos h3Dy_pos),
        Rat.add_assoc (3 * (I.D : Rat))]
    have h3y : (y : Rat) + 2 * (y : Rat) = 3 * (y : Rat) := by
      have : y + 2 * y = 3 * y := by omega
      have h' : ((y + 2 * y : Nat) : Rat) = ((3 * y : Nat) : Rat) := congrArg Nat.cast this
      simpa [Rat.natCast_add, Rat.natCast_mul] using h'
    rw [h3y]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  rw [hL, hR]; exact rat_natCast_le hnat

/-- Elementary weight bound `(7)`: if `2 * x ≤ D + y`, then `weight D x ≤ 1 + 2 * y / (21 * r)`. -/
theorem weight_lt_half_add_bound {x y : Nat} (hxy : 2 * x ≤ I.D + y) :
    weight I.D x ≤ 1 + (2 * (y : Rat)) / (21 * (I.r : Rat)) := by
  have hr_pos : (0 : Rat) < (I.r : Rat) := rat_natCast_pos I.hr
  have h21r_pos : (0 : Rat) < 21 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
  have hstep1 := I.weight_le_one_add_two_div hxy
  have hstep2 : (2 * (y : Rat)) / (3 * (I.D : Rat) + (y : Rat)) ≤ (2 * (y : Rat)) / (21 * (I.r : Rat)) := by
    have hle : 21 * (I.r : Rat) ≤ 3 * (I.D : Rat) + (y : Rat) := by
      have : 21 * I.r ≤ 3 * I.D + y := by have := I.hDr; omega
      have h' : ((21 * I.r : Nat) : Rat) ≤ ((3 * I.D + y : Nat) : Rat) := rat_natCast_le this
      simpa [Rat.natCast_add, Rat.natCast_mul] using h'
    exact rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) h21r_pos hle
  exact Rat.le_trans hstep1 ((Rat.add_le_add_left (c := 1)).mpr hstep2)

/-- Smaller cap for slacks `< C + 2a` (Section 4):
`weight D x ≤ 1 + 8 / 25 + 2 * q / (21 * r)`. -/
theorem weight_lt_C_add_2a_bound {x : Nat} (hx : x < I.C + 2 * I.a) :
    weight I.D x ≤ 1 + (8 : Rat) / 25 + (2 * (I.q : Rat)) / (21 * (I.r : Rat)) := by
  have hD_pos := I.hD_pos
  have hr_pos : (0 : Rat) < (I.r : Rat) := rat_natCast_pos I.hr
  have h21r_pos : (0 : Rat) < 21 * (I.r : Rat) := Rat.mul_pos (by decide) hr_pos
  have h2x : 2 * x ≤ I.D + (I.q + 4 * I.a) := by unfold C at hx; omega
  have hden_pos : (0 : Rat) < 3 * (I.D : Rat) + ((I.q + 4 * I.a : Nat) : Rat) :=
    rat_add_pos_of_pos_of_nonneg (Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)) Rat.natCast_nonneg
  have h1 := I.weight_le_one_add_two_div h2x
  have hsplit : (2 * ((I.q + 4 * I.a : Nat) : Rat)) / (3 * (I.D : Rat) + ((I.q + 4 * I.a : Nat) : Rat)) =
      (8 * (I.a : Rat)) / (3 * (I.D : Rat) + ((I.q + 4 * I.a : Nat) : Rat)) +
      (2 * (I.q : Rat)) / (3 * (I.D : Rat) + ((I.q + 4 * I.a : Nat) : Rat)) := by
    rw [← rat_add_div]
    congr 1
    have : 2 * (I.q + 4 * I.a) = 8 * I.a + 2 * I.q := by omega
    have h' : ((2 * (I.q + 4 * I.a) : Nat) : Rat) = ((8 * I.a + 2 * I.q : Nat) : Rat) := congrArg Nat.cast this
    simpa [Rat.natCast_add, Rat.natCast_mul] using h'
  have hq_part : (2 * (I.q : Rat)) / (3 * (I.D : Rat) + ((I.q + 4 * I.a : Nat) : Rat)) ≤
      (2 * (I.q : Rat)) / (21 * (I.r : Rat)) := by
    have hle : 21 * (I.r : Rat) ≤ 3 * (I.D : Rat) + ((I.q + 4 * I.a : Nat) : Rat) := by
      have : 21 * I.r ≤ 3 * I.D + (I.q + 4 * I.a) := by have := I.hDr; omega
      have h' : ((21 * I.r : Nat) : Rat) ≤ ((3 * I.D + (I.q + 4 * I.a) : Nat) : Rat) := rat_natCast_le this
      simpa [Rat.natCast_add, Rat.natCast_mul] using h'
    exact rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) h21r_pos hle
  have ha_part : (8 * (I.a : Rat)) / (3 * (I.D : Rat) + ((I.q + 4 * I.a : Nat) : Rat)) ≤ (8 : Rat) / 25 := by
    rw [rat_div_le_iff hden_pos]
    apply rat_le_of_mul_le_mul_right (by decide : (0 : Rat) < 25)
    have hnat : 8 * I.a * 25 ≤ 8 * (3 * I.D + (I.q + 4 * I.a)) := by
      have := I.a_le_r; have := I.hDr; omega
    have hL : 8 * (I.a : Rat) * 25 = ((8 * I.a * 25 : Nat) : Rat) := by
      simp only [Rat.natCast_mul]; rfl
    have hR : (8 : Rat) / 25 * (3 * (I.D : Rat) + ((I.q + 4 * I.a : Nat) : Rat)) * 25 =
        ((8 * (3 * I.D + (I.q + 4 * I.a)) : Nat) : Rat) := by
      rw [rat_mul_right_comm, rat_div_mul_cancel (by decide : (25 : Rat) ≠ 0)]
      simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
    rw [hL, hR]; exact rat_natCast_le hnat
  rw [hsplit] at h1
  have h2 := rat_add_le_add ha_part hq_part
  have h3 := Rat.le_trans h1 ((Rat.add_le_add_left (c := 1)).mpr h2)
  rwa [← Rat.add_assoc] at h3

/-- Elementary bound `3D / (2D + x) ≥ 3/2 - 3x / (4D)` (Section 4). -/
theorem threeD_div_twoD_add_ge (x : Nat) :
    (3 : Rat) / 2 - (3 * (x : Rat)) / (4 * (I.D : Rat)) ≤
      (3 * (I.D : Rat)) / ((2 * I.D + x : Nat) : Rat) := by
  have hD_pos := I.hD_pos
  have h4D_pos : (0 : Rat) < 4 * (I.D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD_pos)
  have hden_pos : (0 : Rat) < ((2 * I.D + x : Nat) : Rat) := rat_natCast_pos (by omega)
  rw [rat_le_div_iff hden_pos]
  apply rat_le_of_mul_le_mul_right h4D_pos
  -- Clear `4D`: `(6D - 3x)(2D + x) ≤ 12 D^2`, i.e., `12 D^2 ≤ 12 D^2 + 3 x^2`!
  have hL : ((3 : Rat) / 2 - (3 * (x : Rat)) / (4 * (I.D : Rat))) * ((2 * I.D + x : Nat) : Rat) *
      (4 * (I.D : Rat)) =
      (6 * (I.D : Rat) - 3 * (x : Rat)) * (2 * (I.D : Rat) + (x : Rat)) := by
    rw [rat_mul_right_comm, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul,
        rat_div_mul_cancel (rat_ne_zero_of_pos h4D_pos), ← Rat.sub_eq_add_neg]
    have h6D : (3 : Rat) / 2 * (4 * (I.D : Rat)) = 6 * (I.D : Rat) := by
      rw [← Rat.mul_assoc]
      have h6 : (3 : Rat) / 2 * 4 = 6 := rat_nat_div_mul (a := 3) (b := 2) (c := 4) (d := 6) (by omega) rfl
      rw [h6]
    rw [h6D]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  have hR : 3 * (I.D : Rat) * (4 * (I.D : Rat)) = 12 * ((I.D : Rat) * (I.D : Rat)) := by
    rw [Rat.mul_assoc 3 (I.D : Rat), rat_mul_left_comm (I.D : Rat) 4 (I.D : Rat), ← Rat.mul_assoc 3 4]
    have h12 : (3 : Rat) * 4 = 12 := by
      change ((3 : Nat) : Rat) * ((4 : Nat) : Rat) = ((12 : Nat) : Rat); rw [← Rat.natCast_mul]
    rw [h12]
  have hdiff : (6 * (I.D : Rat) - 3 * (x : Rat)) * (2 * (I.D : Rat) + (x : Rat)) +
      3 * ((x : Rat) * (x : Rat)) = 12 * ((I.D : Rat) * (I.D : Rat)) := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.neg_mul, Rat.neg_mul]
    have t1 : 6 * (I.D : Rat) * (2 * (I.D : Rat)) = 12 * ((I.D : Rat) * (I.D : Rat)) := by
      rw [Rat.mul_assoc 6 (I.D : Rat), rat_mul_left_comm (I.D : Rat) 2 (I.D : Rat), ← Rat.mul_assoc 6 2]
      have h12 : (6 : Rat) * 2 = 12 := by
        change ((6 : Nat) : Rat) * ((2 : Nat) : Rat) = ((12 : Nat) : Rat); rw [← Rat.natCast_mul]
      rw [h12]
    have t2 : 3 * (x : Rat) * (2 * (I.D : Rat)) = 6 * (I.D : Rat) * (x : Rat) := by
      rw [Rat.mul_assoc 3 (x : Rat), rat_mul_left_comm (x : Rat) 2 (I.D : Rat), ← Rat.mul_assoc 3 2,
          Rat.mul_comm (x : Rat) (I.D : Rat), ← Rat.mul_assoc]
      have h6 : (3 : Rat) * 2 = 6 := by
        change ((3 : Nat) : Rat) * ((2 : Nat) : Rat) = ((6 : Nat) : Rat); rw [← Rat.natCast_mul]
      rw [h6]
    have t3 : 3 * (x : Rat) * (x : Rat) = 3 * ((x : Rat) * (x : Rat)) := Rat.mul_assoc _ _ _
    rw [t1, t2, t3, Rat.add_assoc (12 * ((I.D : Rat) * (I.D : Rat))),
        ← Rat.add_assoc (6 * (I.D : Rat) * (x : Rat)),
        Rat.add_neg_cancel, Rat.zero_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  rw [hL, hR, ← hdiff]
  have h3x2 : 0 ≤ 3 * ((x : Rat) * (x : Rat)) :=
    Rat.mul_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
  have h := (Rat.add_le_add_left (c := (6 * (I.D : Rat) - 3 * (x : Rat)) * (2 * (I.D : Rat) + (x : Rat)))).mpr h3x2
  rwa [Rat.add_zero] at h

/-- Corollary: `weight D x ≤ 3/2 + 3y / (4D)` whenever `x ≤ D + y`. -/
theorem weight_le_three_halves_add {x y : Nat} (hxy : x ≤ I.D + y) :
    weight I.D x ≤ (3 : Rat) / 2 + (3 * (y : Rat)) / (4 * (I.D : Rat)) := by
  have hD_pos := I.hD_pos
  have h1 := weight_mono hD_pos hxy
  rw [weight_eq_three_sub hD_pos (I.D + y)] at h1
  have hcast : (I.D : Rat) + ((I.D + y : Nat) : Rat) = ((2 * I.D + y : Nat) : Rat) := by
    rw [← Rat.natCast_add]; congr 1; omega
  rw [hcast] at h1
  have h2 := I.threeD_div_twoD_add_ge y
  have h3 := rat_sub_le_sub_left h2 3
  have h4 : 3 - ((3 : Rat) / 2 - (3 * (y : Rat)) / (4 * (I.D : Rat))) =
      (3 : Rat) / 2 + (3 * (y : Rat)) / (4 * (I.D : Rat)) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc]
    have h32 : 3 + -((3 : Rat) / 2) = (3 : Rat) / 2 := by
      have hsum : (3 : Rat) / 2 + (3 : Rat) / 2 = 3 := by
        rw [← rat_add_div]; apply rat_div_eq_of_eq_mul (by decide)
        change ((3 : Nat) : Rat) + ((3 : Nat) : Rat) = ((3 : Nat) : Rat) * ((2 : Nat) : Rat)
        rw [← Rat.natCast_add, ← Rat.natCast_mul]
      calc (3 : Rat) + -((3 : Rat) / 2)
          = ((3 : Rat) / 2 + (3 : Rat) / 2) + -((3 : Rat) / 2) := by rw [hsum]
        _ = (3 : Rat) / 2 := by rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    rw [h32]
  rw [h4] at h3
  exact Rat.le_trans h1 h3

end CoreInput

end Pinwheel.ThreeVisits.OuterPressure
