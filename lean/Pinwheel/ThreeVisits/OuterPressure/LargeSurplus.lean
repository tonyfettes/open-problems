import Pinwheel.ThreeVisits.OuterPressure.Calendar

namespace Pinwheel.ThreeVisits.OuterPressure

namespace CoreInput

/-!
# Large-surplus schedule construction (`outer_pressure.md`, Section 3 & Section 8)

When `t > 0` and `l > 0`, we build an explicit `CoreCalendar I` (hence `Feasible 3 I.deadlines`).
-/

section LargeSurplus

variable (I : CoreInput)

private theorem ls_counts (hl : 0 < I.l) :
    I.e = I.t / 2 ∧ I.a = 3 * I.e + I.t % 2 + I.l := by
  unfold l e w at hl ⊢
  omega

/-- Common-style triple `k` (`0 ≤ k < D - a`) in the large-surplus case (`l > 0`). -/
private def lsCommonTriple (k : Nat) : Nat × Nat × Nat :=
  let o := I.t % 2
  if k < I.e then
    (k + 1, I.e + k + 1, 2 * I.e + k + 1)
  else if o = 1 ∧ k = I.e then
    (3 * I.e + 1, 3 * I.e + 2, I.D - I.e)
  else if k < I.e + I.l then
    let i := k - (I.e + o) + 1
    (3 * I.e + 2 * o + i, I.a + i, I.D + I.a + i)
  else
    let x := (I.a + I.l - o) + 1 + (k - (I.e + I.l))
    (x, I.D + x, 2 * I.D + x)

/-- Common-style task corresponding to triple index `k < D - a`:
first `d` go to inactive middle tasks, remaining `D - r` go to common tasks. -/
private def lsCommonTask (k : Nat) (hk : k < I.D - I.a) : CoreTask I.D I.r I.n :=
  if hkd : k < I.d then
    .mid ⟨k, by unfold d at hkd; have := I.a_le_r; omega⟩
  else
    .common ⟨k - I.d, by unfold d at hkd ⊢; have := I.a_le_r; have := I.hDr; omega⟩

/-- Day-owner map for the large-surplus calendar (`t > 0`, `l > 0`). -/
private def lsOwner (ht : 0 < I.t) (hl : 0 < I.l) (day : Nat) : CoreTask I.D I.r I.n :=
  let o := I.t % 2
  let q' := max I.q I.l
  have hDr : 7 * I.r ≤ I.D := I.hDr
  have ha_le_r : I.a ≤ I.r := I.a_le_r
  have hcnt := I.ls_counts hl
  have htn : I.t + q' ≤ I.n := by
    have h1 := I.t_add_q_le_nReal ht; have h2 := I.hnReal; have h3 := I.hn_lo; omega
  if h1 : day ≤ I.D then
    if hc1 : day ≤ I.e then
      I.lsCommonTask (day - 1) (by omega)
    else if hc2 : day ≤ 2 * I.e then
      I.lsCommonTask (day - I.e - 1) (by omega)
    else if hc3 : day ≤ 3 * I.e then
      I.lsCommonTask (day - 2 * I.e - 1) (by omega)
    else if ho1 : o = 1 ∧ day ≤ 3 * I.e + 2 then
      I.lsCommonTask I.e (by omega)
    else if hc4 : day ≤ I.a then
      I.lsCommonTask (I.e + o + (day - (3 * I.e + 2 * o) - 1)) (by omega)
    else if hc5 : day ≤ I.a + I.l - o then
      I.lsCommonTask (I.e + o + (day - I.a - 1)) (by omega)
    else if hc6 : day ≤ I.D - I.e - o then
      I.lsCommonTask (I.e + I.l + (day - (I.a + I.l - o) - 1)) (by omega)
    else if ho2 : o = 1 ∧ day = I.D - I.e then
      I.lsCommonTask I.e (by omega)
    else
      .outer ⟨day - (I.D - I.e) - 1, by have := I.t_le_n; omega⟩
  else if h2 : day ≤ 2 * I.D then
    let x := day - I.D
    if hm : x ≤ I.a then
      .mid ⟨I.d + (x - 1), by unfold d; omega⟩
    else if hc : x ≤ I.a + I.l - o then
      I.lsCommonTask (I.e + o + (x - I.a - 1)) (by omega)
    else if hf : x ≤ I.D - I.e - o then
      I.lsCommonTask (I.e + I.l + (x - (I.a + I.l - o) - 1)) (by omega)
    else if ho : o = 1 ∧ x = I.D - I.e then
      .outer ⟨2 * I.e, by have := I.t_le_n; omega⟩
    else
      .outer ⟨I.e + (x - (I.D - I.e) - 1), by have := I.t_le_n; omega⟩
  else if h3 : day ≤ 3 * I.D then
    let x := day - 2 * I.D
    if hm : x ≤ I.a then
      .mid ⟨I.d + (x - 1), by unfold d; omega⟩
    else if ho3 : x ≤ I.a + I.l - o then
      .outer ⟨I.t + o + (x - I.a - 1), by omega⟩
    else if hf : x ≤ I.D - I.e - o then
      I.lsCommonTask (I.e + I.l + (x - (I.a + I.l - o) - 1)) (by omega)
    else if ho : o = 1 ∧ x = I.D - I.e then
      .outer ⟨I.t, by omega⟩
    else
      .outer ⟨x - (I.D - I.e) - 1, by have := I.t_le_n; omega⟩
  else
    let pos := day - 3 * I.D
    if hl1 : pos ≤ q' then
      .outer ⟨I.t + (pos - 1), by omega⟩
    else if hl2 : pos ≤ q' + I.a then
      .mid ⟨I.d + (pos - q' - 1), by unfold d; omega⟩
    else if hl3 : pos ≤ I.a + I.n - I.t then
      .outer ⟨I.t + q' + (pos - (q' + I.a) - 1), by omega⟩
    else if hl4a : pos ≤ I.a + I.n - I.t + (I.t - I.e) then
      .outer ⟨I.e + (pos - (I.a + I.n - I.t) - 1), by have := I.t_le_n; omega⟩
    else if hl4b : pos ≤ 2 * I.n then
      .outer ⟨I.t + I.l + (pos - (I.a + I.n - I.t + (I.t - I.e)) - 1), by omega⟩
    else if hl5 : pos ≤ 3 * I.n then
      .outer ⟨pos - 2 * I.n - 1, by omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩

/-- Helper: `lsCommonTriple` gives valid common-style visits (all gaps `≤ D`, first `> 0`, `≤ D`). -/
private theorem lsCommonTriple_valid (hl : 0 < I.l) (k : Nat) (hk : k < I.D - I.a) :
    let (a1, a2, a3) := I.lsCommonTriple k
    0 < a1 ∧ a1 ≤ I.D ∧ a1 < a2 ∧ a2 ≤ a1 + I.D ∧ a2 < a3 ∧ a3 ≤ a2 + I.D := by
  have hDr : 7 * I.r ≤ I.D := I.hDr
  have ha_le_r : I.a ≤ I.r := I.a_le_r
  have hcnt := I.ls_counts hl
  unfold lsCommonTriple; dsimp only
  by_cases h1 : k < I.e
  · simp only [h1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : I.t % 2 = 1 ∧ k = I.e
    · simp only [h2, and_self, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k < I.e + I.l
      · simp only [h3, ↓reduceIte]; omega
      · simp only [h3, ↓reduceIte]; omega

private theorem lsCommonTask_congr {k1 k2 : Nat} (h1 : k1 < I.D - I.a) (h2 : k2 < I.D - I.a)
    (heq : k1 = k2) : I.lsCommonTask k1 h1 = I.lsCommonTask k2 h2 := by
  subst heq; rfl

/-- Helper: `lsOwner` recovers `lsCommonTask k` on all three visits of `lsCommonTriple k`. -/
private theorem lsOwner_commonTriple (ht : 0 < I.t) (hl : 0 < I.l) (k : Nat) (hk : k < I.D - I.a) :
    let (a1, a2, a3) := I.lsCommonTriple k
    I.lsOwner ht hl a1 = I.lsCommonTask k hk ∧
    I.lsOwner ht hl a2 = I.lsCommonTask k hk ∧
    I.lsOwner ht hl a3 = I.lsCommonTask k hk := by
  have hDr : 7 * I.r ≤ I.D := I.hDr
  have ha_le_r : I.a ≤ I.r := I.a_le_r
  have hcnt := I.ls_counts hl
  unfold lsCommonTriple; dsimp only
  by_cases h1 : k < I.e
  · simp only [h1, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · unfold lsOwner; dsimp only
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact I.lsCommonTask_congr _ _ (by omega)
    · unfold lsOwner; dsimp only
      rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact I.lsCommonTask_congr _ _ (by omega)
    · unfold lsOwner; dsimp only
      rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact I.lsCommonTask_congr _ _ (by omega)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : I.t % 2 = 1 ∧ k = I.e
    · simp only [h2, and_self, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · unfold lsOwner; dsimp only
        rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega)]
      · unfold lsOwner; dsimp only
        rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega)]
      · unfold lsOwner; dsimp only
        rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega)]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k < I.e + I.l
      · simp only [h3, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · unfold lsOwner; dsimp only
          rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega)]
          exact I.lsCommonTask_congr _ _ (by omega)
        · unfold lsOwner; dsimp only
          rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact I.lsCommonTask_congr _ _ (by omega)
        · unfold lsOwner; dsimp only
          rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact I.lsCommonTask_congr _ _ (by omega)
      · simp only [h3, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · unfold lsOwner; dsimp only
          rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact I.lsCommonTask_congr _ _ (by omega)
        · unfold lsOwner; dsimp only
          rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left (by omega)]
          exact I.lsCommonTask_congr _ _ (by omega)
        · unfold lsOwner; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega)]
          exact I.lsCommonTask_congr _ _ (by omega)

private theorem lsCommonTask_mid (i : Fin I.r) (hi : i.val < I.d) :
    I.lsCommonTask i.val (by unfold d at hi; have := I.a_le_r; have := I.hDr; omega) = .mid i := by
  unfold lsCommonTask
  simp only [hi, ↓reduceDIte]

private theorem lsCommonTask_common (i : Fin (I.D - I.r)) :
    I.lsCommonTask (I.d + i.val) (by unfold d; have := I.a_le_r; have := i.isLt; omega) = .common i := by
  unfold lsCommonTask
  have hnot : ¬(I.d + i.val < I.d) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Explicit 3-visit triple `(v1, v2, v3)` for any task in the large-surplus case (`t > 0`, `l > 0`). -/
private def lsVisits (τ : CoreTask I.D I.r I.n) : Nat × Nat × Nat :=
  let o := I.t % 2
  let q' := max I.q I.l
  match τ with
  | .common i => I.lsCommonTriple (I.d + i.val)
  | .mid i =>
    if i.val < I.d then
      I.lsCommonTriple i.val
    else
      let idx := i.val - I.d + 1
      (I.D + idx, 2 * I.D + idx, 3 * I.D + q' + idx)
  | .outer j =>
    let v3 := 3 * I.D + 2 * I.n + (j.val + 1)
    if j.val < I.e then
      let x := I.D - I.e + (j.val + 1)
      (x, 2 * I.D + x, v3)
    else if j.val < 2 * I.e then
      let i := j.val - I.e + 1
      (2 * I.D - I.e + i, 3 * I.D + (I.a + I.n - I.t) + i, v3)
    else if o = 1 ∧ j.val = 2 * I.e then
      (2 * I.D - I.e, 3 * I.D + (I.a + I.n - I.t) + (I.e + 1), v3)
    else if j.val < I.t + I.l then
      let i := j.val - I.t
      let v1 := if o = 1 ∧ i = 0 then 3 * I.D - I.e else 2 * I.D + I.a + (i + 1 - o)
      (v1, 3 * I.D + (i + 1), v3)
    else if j.val < I.t + q' then
      let i := j.val - I.t + 1
      let v2 := 3 * I.D + (I.a + I.n - I.t) + (I.t - I.e) + (j.val - I.t - I.l + 1)
      (3 * I.D + i, v2, v3)
    else
      let v1 := 3 * I.D + I.a + (j.val - I.t + 1)
      let v2 := 3 * I.D + (I.a + I.n - I.t) + (I.t - I.e) + (j.val - I.t - I.l + 1)
      (v1, v2, v3)

/-- Helper: `lsOwner` recovers `.outer j` on its third visit `3D + 2n + j + 1`. -/
private theorem lsOwner_outer_v3 (ht : 0 < I.t) (hl : 0 < I.l) (j : Fin I.n) :
    I.lsOwner ht hl (3 * I.D + 2 * I.n + (j.val + 1)) = .outer j := by
  have hDr : 7 * I.r ≤ I.D := I.hDr
  have ha_le_r : I.a ≤ I.r := I.a_le_r
  have hcnt := I.ls_counts hl
  have hj := j.isLt
  have htn : I.t + max I.q I.l ≤ I.n := by
    have h1 := I.t_add_q_le_nReal ht; have h2 := I.hnReal; have h3 := I.hn_lo; omega
  unfold lsOwner; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Helper: `lsOwner` recovers `τ` on all 3 visits of `lsVisits τ`. -/
private theorem lsOwner_lsVisits (ht : 0 < I.t) (hl : 0 < I.l) (τ : CoreTask I.D I.r I.n) :
    let (a1, a2, a3) := I.lsVisits τ
    I.lsOwner ht hl a1 = τ ∧ I.lsOwner ht hl a2 = τ ∧ I.lsOwner ht hl a3 = τ := by
  have hDr : 7 * I.r ≤ I.D := I.hDr
  have ha_le_r : I.a ≤ I.r := I.a_le_r
  have hd_add_a : I.d + I.a = I.r := by unfold d; omega
  have hcnt := I.ls_counts hl
  have htn : I.t + max I.q I.l ≤ I.n := by
    have h1 := I.t_add_q_le_nReal ht; have h2 := I.hnReal; have h3 := I.hn_lo; omega
  cases τ with
  | common i =>
    have h := I.lsOwner_commonTriple ht hl (I.d + i.val) (by have := i.isLt; omega)
    rw [I.lsCommonTask_common i] at h
    exact h
  | mid i =>
    unfold lsVisits; dsimp only
    by_cases hid : i.val < I.d
    · simp only [hid, ↓reduceIte]
      have h := I.lsOwner_commonTriple ht hl i.val (by omega)
      rw [I.lsCommonTask_mid i hid] at h
      exact h
    · simp only [hid, ↓reduceIte]
      have hi_lt := i.isLt
      refine ⟨?_, ?_, ?_⟩
      · unfold lsOwner; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      · unfold lsOwner; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      · unfold lsOwner; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
  | outer j =>
    have hj_lt := j.isLt
    have hv3 := I.lsOwner_outer_v3 ht hl j
    unfold lsVisits; dsimp only
    by_cases h1 : j.val < I.e
    · simp only [h1, ↓reduceIte]
      refine ⟨?_, ?_, hv3⟩
      · unfold lsOwner; dsimp only
        rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      · unfold lsOwner; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.val < 2 * I.e
      · simp only [h2, ↓reduceIte]
        refine ⟨?_, ?_, hv3⟩
        · unfold lsOwner; dsimp only
          rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
        · unfold lsOwner; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : I.t % 2 = 1 ∧ j.val = 2 * I.e
        · simp only [h3, and_self, ↓reduceIte]
          refine ⟨?_, ?_, h3.2 ▸ hv3⟩
          · unfold lsOwner; dsimp only
            rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          · unfold lsOwner; dsimp only
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
        · simp only [h3, ↓reduceIte]
          by_cases h4 : j.val < I.t + I.l
          · simp only [h4, ↓reduceIte]
            refine ⟨?_, ?_, hv3⟩
            · by_cases h4o : I.t % 2 = 1 ∧ j.val - I.t = 0
              · simp only [h4o, and_self, ↓reduceIte]
                unfold lsOwner; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega
              · simp only [h4o, ↓reduceIte]
                unfold lsOwner; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
                    dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega
            · unfold lsOwner; dsimp only
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
              congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h4, ↓reduceIte]
            by_cases h5 : j.val < I.t + max I.q I.l
            · simp only [h5, ↓reduceIte]
              refine ⟨?_, ?_, hv3⟩
              · unfold lsOwner; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega
              · unfold lsOwner; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega
            · simp only [h5, ↓reduceIte]
              refine ⟨?_, ?_, hv3⟩
              · unfold lsOwner; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega
              · unfold lsOwner; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega

/-- Helper: `lsVisits τ` satisfies all 3 deadline bounds for `τ`. -/
private theorem lsVisits_valid (ht : 0 < I.t) (hl : 0 < I.l) (τ : CoreTask I.D I.r I.n) :
    let (a1, a2, a3) := I.lsVisits τ
    0 < a1 ∧ a1 ≤ I.taskDeadline τ ∧
    a1 < a2 ∧ a2 ≤ a1 + I.taskDeadline τ ∧
    a2 < a3 ∧ a3 ≤ a2 + I.taskDeadline τ := by
  have hDr : 7 * I.r ≤ I.D := I.hDr
  have ha_le_r : I.a ≤ I.r := I.a_le_r
  have hd_add_a : I.d + I.a = I.r := by unfold d; omega
  have hcnt := I.ls_counts hl
  have hn_lo : I.r < I.n := I.hn_lo
  have hn_hi : 2 * I.n < 7 * I.r := I.hn_hi
  have htn : I.t + max I.q I.l ≤ I.n := by
    have h1 := I.t_add_q_le_nReal ht; have h2 := I.hnReal; have h3 := I.hn_lo; omega
  cases τ with
  | common i =>
    exact I.lsCommonTriple_valid hl (I.d + i.val) (by have := i.isLt; omega)
  | mid i =>
    unfold lsVisits taskDeadline; dsimp only
    by_cases hid : i.val < I.d
    · simp only [hid, ↓reduceIte]
      have h := I.lsCommonTriple_valid hl i.val (by omega)
      omega
    · simp only [hid, ↓reduceIte]
      have hi_lt := i.isLt
      have hact := I.active_slack_ge ⟨i.val - I.d, by omega⟩
      have hls := I.large_surplus_slacks hl ⟨i.val - I.d, by omega⟩
      have hfin : (⟨I.d + (i.val - I.d), by omega⟩ : Fin I.r) = i := by
        apply Fin.ext; dsimp only; omega
      rw [hfin] at hact hls
      dsimp only at hact hls
      omega
  | outer j =>
    have hj_lt := j.isLt
    have hEj_2D : 2 * I.D ≤ I.E j := I.hE_ge_2D j
    unfold lsVisits taskDeadline; dsimp only
    by_cases h1 : j.val < I.e
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.val < 2 * I.e
      · simp only [h2, ↓reduceIte]; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : I.t % 2 = 1 ∧ j.val = 2 * I.e
        · simp only [h3, and_self, ↓reduceIte]; omega
        · simp only [h3, ↓reduceIte]
          by_cases h4 : j.val < I.t + I.l
          · simp only [h4, ↓reduceIte]
            have he1 := I.eq1_first j (by omega)
            by_cases h4o : I.t % 2 = 1 ∧ j.val - I.t = 0
            · simp only [h4o, and_self, ↓reduceIte]; omega
            · simp only [h4o, ↓reduceIte]; omega
          · simp only [h4, ↓reduceIte]
            by_cases h5 : j.val < I.t + max I.q I.l
            · simp only [h5, ↓reduceIte]
              have he1 := I.eq1_first j (by omega)
              omega
            · simp only [h5, ↓reduceIte]
              have he2 := I.eq1_second j (by omega)
              omega

/-- **Large-surplus feasibility (Section 3 + Section 8)**:
When `t > 0` and `l > 0`, `I.deadlines` admits a valid 3-visit schedule. -/
theorem core_feasible_large_surplus (ht : 0 < I.t) (hl : 0 < I.l) :
    Feasible 3 I.deadlines := by
  let cal : CoreCalendar I := {
    v1 := fun τ => (I.lsVisits τ).1
    v2 := fun τ => (I.lsVisits τ).2.1
    v3 := fun τ => (I.lsVisits τ).2.2
    owner := I.lsOwner ht hl
    owner_v1 := fun τ => (I.lsOwner_lsVisits ht hl τ).1
    owner_v2 := fun τ => (I.lsOwner_lsVisits ht hl τ).2.1
    owner_v3 := fun τ => (I.lsOwner_lsVisits ht hl τ).2.2
    valid_v1 := fun τ => ⟨(I.lsVisits_valid ht hl τ).1, (I.lsVisits_valid ht hl τ).2.1⟩
    valid_v2 := fun τ => ⟨(I.lsVisits_valid ht hl τ).2.2.1, (I.lsVisits_valid ht hl τ).2.2.2.1⟩
    valid_v3 := fun τ => ⟨(I.lsVisits_valid ht hl τ).2.2.2.2.1, (I.lsVisits_valid ht hl τ).2.2.2.2.2⟩
  }
  exact ⟨cal.toSchedule⟩

end LargeSurplus

end CoreInput

end Pinwheel.ThreeVisits.OuterPressure
