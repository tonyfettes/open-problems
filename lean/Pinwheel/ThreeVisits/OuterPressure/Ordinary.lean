import Pinwheel.ThreeVisits.OuterPressure.OrdinaryLists

namespace Pinwheel.ThreeVisits.OuterPressure

namespace CoreInput

/-!
# Ordinary-case schedule construction (`outer_pressure.md`, Sections 6, 7, 8)

When `t > 0` and `l = 0`, we construct an explicit `CoreCalendar I` (hence `Feasible 3 I.deadlines`).
-/

section Ordinary

variable (I : CoreInput)

/-- Common-style task corresponding to triple index `k < D - a`. -/
private def ordCommonTask (k : Nat) (hk : k < I.D - I.a) : CoreTask I.D I.r I.n :=
  if hkd : k < I.d then
    .mid ⟨k, by unfold d at hkd; have := I.a_le_r; omega⟩
  else
    .common ⟨k - I.d, by unfold d at hkd ⊢; have := I.a_le_r; have := I.hDr; omega⟩

private theorem ordCommonTask_congr {k1 k2 : Nat} (h1 : k1 < I.D - I.a) (h2 : k2 < I.D - I.a)
    (heq : k1 = k2) : I.ordCommonTask k1 h1 = I.ordCommonTask k2 h2 := by
  subst heq; rfl

private theorem ordCommonTask_mid (i : Fin I.r) (hi : i.val < I.d) :
    I.ordCommonTask i.val (by unfold d at hi; have := I.a_le_r; have := I.hDr; omega) = .mid i := by
  unfold ordCommonTask; simp only [hi, ↓reduceDIte]

private theorem ordCommonTask_common (i : Fin (I.D - I.r)) :
    I.ordCommonTask (I.d + i.val) (by unfold d; have := I.a_le_r; have := i.isLt; omega) = .common i := by
  unfold ordCommonTask
  have hnot : ¬(I.d + i.val < I.d) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Common-style triple `k` (`0 ≤ k < D - a`) in the ordinary case (`t > 0`, `l = 0`). -/
private def ordCommonTriple (ht : 0 < I.t) (hl : I.l = 0) (k : Nat) (hk : k < I.D - I.a) :
    Nat × Nat × Nat :=
  if h1 : k < I.e then
    (k + 1, I.e + k + 1, 2 * I.e + k + 1)
  else if h2 : k < I.e + I.g then
    let i := k - I.e + 1
    (3 * I.e + i, 3 * I.e + I.g + i, I.D + I.u + i)
  else
    let idx := k - (I.e + I.g)
    have hidx : idx < I.D - I.a - (I.e + I.g) := by omega
    let x := I.ordUnused1[idx]'(by rw [I.ordUnused1_length ht hl]; exact hidx)
    let y := I.ordUnused2[idx]'(by rw [I.ordUnused2_length ht hl]; exact hidx)
    (x, I.D + y, 2 * I.D + y)

/-- Tail position (1-indexed, `3D + pos`) of nonurgent low middle task `idx` (`0 ≤ idx < lowCnt - u`). -/
private def ordNonUrgentTail (idx : Nat) : Nat :=
  if 0 < I.p then
    I.q + I.u + I.J + (idx + 1)
  else
    I.q + I.u + I.m + (idx + 1)

/-- Explicit 3-visit triple `(v1, v2, v3)` for any task in the ordinary case (`t > 0`, `l = 0`). -/
private def ordVisits (ht : 0 < I.t) (hl : I.l = 0) (τ : CoreTask I.D I.r I.n) : Nat × Nat × Nat :=
  have hcap := (I.capacity_claim ht hl).1
  have hord := I.ordinary_counts hl
  have hg := I.g_props ht hl
  have ha_le := I.a_le_r
  have hd_add : I.d + I.a = I.r := by unfold d; omega
  match τ with
  | .common i => I.ordCommonTriple ht hl (I.d + i.val) (by have := i.isLt; omega)
  | .mid i =>
    if hid : i.val < I.d then
      I.ordCommonTriple ht hl i.val (by have := I.hDr; omega)
    else if hlow : i.val < I.d + I.lowCnt then
      let k := i.val - I.d
      if hurg : k < I.u then
        (I.D + (k + 1), 2 * I.D + (k + 1), 3 * I.D + I.q + (k + 1))
      else
        let idx := k - I.u
        have hidx : idx < I.lowCnt - I.u := by omega
        let x := I.ordLowOffsets[idx]'(by rw [I.ordLowOffsets_length ht hl]; exact hidx)
        (I.D + x, 2 * I.D + x, 3 * I.D + I.ordNonUrgentTail idx)
    else
      -- High middle task: `j = r - 1 - i ∈ [0, m - 1]`.
      let j := I.r - 1 - i.val
      let v2 := 3 * I.D + I.highTau j
      let v3 := 3 * I.D + 2 * I.n - I.m + (j + 1)
      if j < I.h then
        (I.D + I.crossX (j + 1), v2, v3)
      else
        (I.D + I.pairX (j - I.h), v2, v3)
  | .outer j =>
    let v3 := 3 * I.D + 2 * I.n + (j.val + 1)
    if j.val < I.e then
      let x := I.D - I.e + (j.val + 1)
      (x, 2 * I.D + x, v3)
    else if j.val < 2 * I.e then
      let i := j.val - I.e + 1
      (2 * I.D - I.e + i, 3 * I.D + (I.a + I.n - I.t) + i, v3)
    else if j.val < 2 * I.e + I.p then
      let x := I.pairX (j.val - 2 * I.e)
      (x, 2 * I.D + x, v3)
    else if j.val < 2 * I.e + I.p + I.g then
      let i := j.val - (2 * I.e + I.p) + 1
      (2 * I.D + I.u + i, 3 * I.D + (I.a + I.n - I.t) + I.e + i, v3)
    else if j.val < I.t then
      let idx := j.val - (2 * I.e + I.p + I.g)
      (2 * I.D + I.crossX (idx + 1), 3 * I.D + (I.a + I.n - I.t) + I.e + I.g + (idx + 1), v3)
    else if j.val < I.t + I.q then
      let i := j.val - I.t + 1
      let v2 := 3 * I.D + (I.a + I.n - I.t) + (I.t - I.e - I.p) + i
      (3 * I.D + i, v2, v3)
    else
      let i := j.val - I.t + 1
      let v2 := 3 * I.D + (I.a + I.n - I.t) + (I.t - I.e - I.p) + i
      (3 * I.D + I.a + i, v2, v3)

/-- Row-1 owner (`1 ≤ x ≤ D`) in the ordinary case. -/
private def ordOwnerRow1 (ht : 0 < I.t) (hl : I.l = 0) (x : Nat) : CoreTask I.D I.r I.n :=
  have hord := I.ordinary_counts hl
  have hg := I.g_props ht hl
  have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
  have hr := I.hr
  have hDr := I.hDr
  have ha_le := I.a_le_r
  if hc1 : x ≤ I.e then
    I.ordCommonTask (x - 1) (by omega)
  else if hc2 : x ≤ 2 * I.e then
    I.ordCommonTask (x - I.e - 1) (by omega)
  else if hc3 : x ≤ 3 * I.e then
    I.ordCommonTask (x - 2 * I.e - 1) (by omega)
  else if hc4 : x ≤ 3 * I.e + I.g then
    I.ordCommonTask (I.e + (x - 3 * I.e - 1)) (by omega)
  else if hc5 : x ≤ 3 * I.e + 2 * I.g then
    I.ordCommonTask (I.e + (x - (3 * I.e + I.g) - 1)) (by omega)
  else if hp : I.ordIsPair x then
    let idx := I.pairList.idxOf x
    if hidx : idx < I.p then
      .outer ⟨2 * I.e + idx, by have := I.t_le_n; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else if he : I.D - I.e < x then
    if hxD : x ≤ I.D then
      .outer ⟨x - (I.D - I.e) - 1, by have := I.t_le_n; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else
    let idx := I.ordUnused1.idxOf x
    if hidx : idx < I.D - I.a - (I.e + I.g) then
      I.ordCommonTask (I.e + I.g + idx) (by omega)
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩

/-- Row-2 owner (`1 ≤ x ≤ D`, representing day `D + x`) in the ordinary case. -/
private def ordOwnerRow2 (ht : 0 < I.t) (hl : I.l = 0) (x : Nat) : CoreTask I.D I.r I.n :=
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
  have hr := I.hr
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hd_add : I.d + I.a = I.r := by unfold d; omega
  if hu : 0 < x ∧ x ≤ I.u then
    .mid ⟨I.d + (x - 1), by omega⟩
  else if hug : x ≤ I.u + I.g then
    I.ordCommonTask (I.e + (x - I.u - 1)) (by omega)
  else if hlow : I.ordLowOffsets.contains x then
    let idx := I.ordLowOffsets.idxOf x
    if hidx : idx < I.lowCnt - I.u then
      .mid ⟨I.d + I.u + idx, by unfold lowCnt at hidx; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else if hc : I.ordIsCross x then
    let idx := I.crossList.idxOf x
    if hidx : idx < I.h then
      .mid ⟨I.r - 1 - idx, by have := I.hr; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else if hp : I.ordIsPair x then
    let idx := I.pairList.idxOf x
    if hidx : idx < I.p then
      .mid ⟨I.r - 1 - (I.h + idx), by have := I.hr; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else if he : I.D - I.e < x then
    if hxD : x ≤ I.D then
      .outer ⟨I.e + (x - (I.D - I.e) - 1), by have := I.t_le_n; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else
    let idx := I.ordUnused2.idxOf x
    if hidx : idx < I.D - I.a - (I.e + I.g) then
      I.ordCommonTask (I.e + I.g + idx) (by omega)
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩

/-- Row-3 owner (`1 ≤ x ≤ D`, representing day `2D + x`) in the ordinary case. -/
private def ordOwnerRow3 (ht : 0 < I.t) (hl : I.l = 0) (x : Nat) : CoreTask I.D I.r I.n :=
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
  have hr := I.hr
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hd_add : I.d + I.a = I.r := by unfold d; omega
  if hu : 0 < x ∧ x ≤ I.u then
    .mid ⟨I.d + (x - 1), by omega⟩
  else if hug : 0 < x ∧ x ≤ I.u + I.g then
    .outer ⟨2 * I.e + I.p + (x - I.u - 1), by have := I.t_le_n; omega⟩
  else if hlow : I.ordLowOffsets.contains x then
    let idx := I.ordLowOffsets.idxOf x
    if hidx : idx < I.lowCnt - I.u then
      .mid ⟨I.d + I.u + idx, by unfold lowCnt at hidx; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else if hc : I.ordIsCross x then
    let idx := I.crossList.idxOf x
    if hidx : idx < I.h then
      .outer ⟨2 * I.e + I.p + I.g + idx, by have := I.t_le_n; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else if hp : I.ordIsPair x then
    let idx := I.pairList.idxOf x
    if hidx : idx < I.p then
      .outer ⟨2 * I.e + idx, by have := I.t_le_n; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else if he : I.D - I.e < x then
    if hxD : x ≤ I.D then
      .outer ⟨x - (I.D - I.e) - 1, by have := I.t_le_n; omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  else
    let idx := I.ordUnused2.idxOf x
    if hidx : idx < I.D - I.a - (I.e + I.g) then
      I.ordCommonTask (I.e + I.g + idx) (by omega)
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩

/-- Tail owner (`pos ≥ 1`, representing day `3D + pos`) in the ordinary case. -/
private def ordOwnerTail (ht : 0 < I.t) (hl : I.l = 0) (pos : Nat) : CoreTask I.D I.r I.n :=
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have ha_le := I.a_le_r
  have hd_add : I.d + I.a = I.r := by unfold d; omega
  have htq_n : I.t + I.q ≤ I.n := Nat.le_trans (I.t_add_q_le_nReal ht) I.hnReal
  have ht_n : I.t ≤ I.n := I.t_le_n
  have hm_def : I.m = I.h + I.p := rfl
  if hl1 : 0 < pos ∧ pos ≤ I.q then
    .outer ⟨I.t + (pos - 1), by omega⟩
  else if hl2u : pos ≤ I.q + I.u then
    .mid ⟨I.d + (pos - I.q - 1), by omega⟩
  else if hl2 : pos ≤ I.q + I.a then
    if hp : 0 < I.p then
      if hf : pos ≤ I.q + I.u + I.f then
        .mid ⟨I.r - 1 - (pos - (I.q + I.u) - 1), by have := I.hr; omega⟩
      else if hJ : pos ≤ I.q + I.u + I.J then
        .mid ⟨I.r - 1 - (I.G + (pos - (I.q + I.u + I.f) - 1)), by have := I.hr; omega⟩
      else if hlow : pos ≤ I.q + I.J + I.lowCnt then
        .mid ⟨I.d + I.u + (pos - (I.q + I.u + I.J) - 1), by unfold lowCnt at hlow; omega⟩
      else
        .mid ⟨I.r - 1 - (I.h + (pos - (I.q + I.J + I.lowCnt) - 1)), by have := I.hr; omega⟩
    else
      if hz0 : pos ≤ I.q + I.u + I.z₀ then
        .mid ⟨I.r - 1 - (I.L + (pos - (I.q + I.u) - 1)), by have := I.hr; omega⟩
      else if hm : pos ≤ I.q + I.u + I.m then
        .mid ⟨I.r - 1 - (pos - (I.q + I.u + I.z₀) - 1), by have := I.hr; omega⟩
      else
        .mid ⟨I.d + I.u + (pos - (I.q + I.u + I.m) - 1), by omega⟩
  else if hl3 : pos ≤ I.a + I.n - I.t then
    .outer ⟨I.t + I.q + (pos - (I.q + I.a) - 1), by omega⟩
  else if hl4a : pos ≤ I.a + I.n - I.t + I.e then
    .outer ⟨I.e + (pos - (I.a + I.n - I.t) - 1), by have := I.t_le_n; omega⟩
  else if hl4b : pos ≤ I.a + I.n - I.t + I.e + I.g then
    .outer ⟨2 * I.e + I.p + (pos - (I.a + I.n - I.t + I.e) - 1), by have := I.t_le_n; omega⟩
  else if hl4c : pos ≤ I.a + I.n - I.t + (I.t - I.e - I.p) then
    .outer ⟨2 * I.e + I.p + I.g + (pos - (I.a + I.n - I.t + I.e + I.g) - 1), by have := I.t_le_n; omega⟩
  else if hl4d : pos ≤ 2 * I.n - I.m then
    .outer ⟨I.t + (pos - (I.a + I.n - I.t + (I.t - I.e - I.p)) - 1), by omega⟩
  else if hl5a : pos ≤ 2 * I.n then
    .mid ⟨I.r - 1 - (pos - (2 * I.n - I.m) - 1), by have := I.hr; omega⟩
  else if hl5b : pos ≤ 3 * I.n then
    .outer ⟨pos - 2 * I.n - 1, by omega⟩
  else
    .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩

/-- Full day-owner map for the ordinary calendar (`t > 0`, `l = 0`). -/
private def ordOwner (ht : 0 < I.t) (hl : I.l = 0) (day : Nat) : CoreTask I.D I.r I.n :=
  if _ : day ≤ I.D then I.ordOwnerRow1 ht hl day
  else if _ : day ≤ 2 * I.D then I.ordOwnerRow2 ht hl (day - I.D)
  else if _ : day ≤ 3 * I.D then I.ordOwnerRow3 ht hl (day - 2 * I.D)
  else I.ordOwnerTail ht hl (day - 3 * I.D)

/-! ### `Nodup` and `idxOf` helpers for `crossList`, `pairList`, `ordLowOffsets`, `ordUnused1/2` -/

private theorem crossList_idxOf {j : Nat} (hj : j < I.h) :
    I.crossList.idxOf (I.crossX (j + 1)) = j := by
  have hnd : I.crossList.Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange I.h).imp (fun h hab => h (Fin.ext (by have := I.crossX_inj hab; omega))))
  have hget : I.crossList[j]'(by unfold crossList; simp [hj]) = I.crossX (j + 1) := by
    unfold crossList; simp
  rw [← hget]
  exact getElem_indexOf_eq hnd _

private theorem pairList_idxOf (ht : 0 < I.t) (hl : I.l = 0) {i : Nat} (hi : i < I.p) :
    I.pairList.idxOf (I.pairX i) = i := by
  have hnd : I.pairList.Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange I.p).imp
      (fun {a b} h hab => h (Fin.ext (I.pairX_inj ht hl a.isLt b.isLt hab))))
  have hget : I.pairList[i]'(by unfold pairList; simp [hi]) = I.pairX i := by
    unfold pairList; simp
  rw [← hget]
  exact getElem_indexOf_eq hnd _

private theorem ordLowOffsets_idxOf (ht : 0 < I.t) (hl : I.l = 0) {idx : Nat} (hidx : idx < I.lowCnt - I.u) :
    I.ordLowOffsets.idxOf (I.ordLowOffsets[idx]'(by rw [I.ordLowOffsets_length ht hl]; exact hidx)) = idx :=
  getElem_indexOf_eq (I.ordLowOffsets_pairwise_lt.imp Nat.ne_of_lt) _

private theorem ordUnused1_idxOf (ht : 0 < I.t) (hl : I.l = 0) {idx : Nat} (hidx : idx < I.D - I.a - (I.e + I.g)) :
    I.ordUnused1.idxOf (I.ordUnused1[idx]'(by rw [I.ordUnused1_length ht hl]; exact hidx)) = idx :=
  getElem_indexOf_eq (I.ordUnused1_pairwise_lt.imp Nat.ne_of_lt) _

private theorem ordUnused2_idxOf (ht : 0 < I.t) (hl : I.l = 0) {idx : Nat} (hidx : idx < I.D - I.a - (I.e + I.g)) :
    I.ordUnused2.idxOf (I.ordUnused2[idx]'(by rw [I.ordUnused2_length ht hl]; exact hidx)) = idx :=
  getElem_indexOf_eq (I.ordUnused2_pairwise_lt.imp Nat.ne_of_lt) _

/-! ### Owner verification helpers -/

private theorem ordOwner_commonTriple (ht : 0 < I.t) (hl : I.l = 0) (k : Nat) (hk : k < I.D - I.a) :
    let (a1, a2, a3) := I.ordCommonTriple ht hl k hk
    I.ordOwner ht hl a1 = I.ordCommonTask k hk ∧
    I.ordOwner ht hl a2 = I.ordCommonTask k hk ∧
    I.ordOwner ht hl a3 = I.ordCommonTask k hk := by
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
  have hr := I.hr
  have hDr := I.hDr
  have ha_le := I.a_le_r
  unfold ordCommonTriple; dsimp only
  by_cases h1 : k < I.e
  · simp only [h1, ↓reduceDIte]
    refine ⟨?_, ?_, ?_⟩
    · unfold ordOwner ordOwnerRow1; dsimp only
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact I.ordCommonTask_congr _ _ (by omega)
    · unfold ordOwner ordOwnerRow1; dsimp only
      rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact I.ordCommonTask_congr _ _ (by omega)
    · unfold ordOwner ordOwnerRow1; dsimp only
      rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact I.ordCommonTask_congr _ _ (by omega)
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : k < I.e + I.g
    · simp only [h2, ↓reduceDIte]
      refine ⟨?_, ?_, ?_⟩
      · unfold ordOwner ordOwnerRow1; dsimp only
        rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_left (by omega)]
        exact I.ordCommonTask_congr _ _ (by omega)
      · unfold ordOwner ordOwnerRow1; dsimp only
        rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        exact I.ordCommonTask_congr _ _ (by omega)
      · unfold ordOwner ordOwnerRow2; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        exact I.ordCommonTask_congr _ _ (by omega)
    · simp only [h2, ↓reduceDIte]
      let idx := k - (I.e + I.g)
      have hidx : idx < I.D - I.a - (I.e + I.g) := by omega
      let x := I.ordUnused1[idx]'(by rw [I.ordUnused1_length ht hl]; exact hidx)
      let y := I.ordUnused2[idx]'(by rw [I.ordUnused2_length ht hl]; exact hidx)
      have hx_mem : x ∈ I.ordUnused1 := List.getElem_mem _
      have hy_mem : y ∈ I.ordUnused2 := List.getElem_mem _
      have hx_rng : 1 ≤ x ∧ x ≤ I.D := by
        unfold ordUnused1 at hx_mem; rw [List.mem_filter, mem_rangeClosed] at hx_mem; exact hx_mem.1
      have hy_rng : 1 ≤ y ∧ y ≤ I.D := by
        unfold ordUnused2 at hy_mem; rw [List.mem_filter, mem_rangeClosed] at hy_mem; exact hy_mem.1
      have hu1 : I.ordUsed1 x = false := by
        unfold ordUnused1 at hx_mem; rw [List.mem_filter] at hx_mem; cases h : I.ordUsed1 x <;> simp_all
      have hu2 : I.ordUsed2 y = false := by
        unfold ordUnused2 at hy_mem; rw [List.mem_filter] at hy_mem; cases h : I.ordUsed2 y <;> simp_all
      unfold ordUsed1 at hu1
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu1
      unfold ordUsed2 at hu2
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu2
      have hidx1 : I.ordUnused1.idxOf x = idx := I.ordUnused1_idxOf ht hl hidx
      have hidx2 : I.ordUnused2.idxOf y = idx := I.ordUnused2_idxOf ht hl hidx
      refine ⟨?_, ?_, ?_⟩
      · unfold ordOwner ordOwnerRow1; dsimp only
        dsimp only [x, idx] at hx_rng hu1 hidx1 hidx
        rw [dite_eq_left hx_rng.2, dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by rw [hu1.1.2]; simp), dite_eq_right hu1.2,
            dite_eq_left (by rw [hidx1]; exact hidx)]
        exact I.ordCommonTask_congr _ _ (by rw [hidx1]; omega)
      · unfold ordOwner ordOwnerRow2; dsimp only
        dsimp only [y, idx] at hy_rng hu2 hidx2 hidx
        have hsub : I.D + I.ordUnused2[k - (I.e + I.g)]'(by rw [I.ordUnused2_length ht hl]; exact hidx) - I.D =
            I.ordUnused2[k - (I.e + I.g)]'(by rw [I.ordUnused2_length ht hl]; exact hidx) := by omega
        rw [dite_eq_right (by omega), dite_eq_left (by omega), hsub,
            dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by rw [hu2.1.1.1.2]; simp), dite_eq_right (by rw [hu2.1.1.2]; simp),
            dite_eq_right (by rw [hu2.1.2]; simp), dite_eq_right hu2.2,
            dite_eq_left (by rw [hidx2]; exact hidx)]
        exact I.ordCommonTask_congr _ _ (by rw [hidx2]; omega)
      · unfold ordOwner ordOwnerRow3; dsimp only
        dsimp only [y, idx] at hy_rng hu2 hidx2 hidx
        have hsub : 2 * I.D + I.ordUnused2[k - (I.e + I.g)]'(by rw [I.ordUnused2_length ht hl]; exact hidx) - 2 * I.D =
            I.ordUnused2[k - (I.e + I.g)]'(by rw [I.ordUnused2_length ht hl]; exact hidx) := by omega
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega), hsub,
            dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by rw [hu2.1.1.1.2]; simp), dite_eq_right (by rw [hu2.1.1.2]; simp),
            dite_eq_right (by rw [hu2.1.2]; simp), dite_eq_right hu2.2,
            dite_eq_left (by rw [hidx2]; exact hidx)]
        exact I.ordCommonTask_congr _ _ (by rw [hidx2]; omega)

private theorem ordOwner_mid (ht : 0 < I.t) (hl : I.l = 0) (i : Fin I.r) :
    let (a1, a2, a3) := I.ordVisits ht hl (.mid i)
    I.ordOwner ht hl a1 = .mid i ∧ I.ordOwner ht hl a2 = .mid i ∧ I.ordOwner ht hl a3 = .mid i := by
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
  have hr := I.hr
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hd_add : I.d + I.a = I.r := by unfold d; omega
  have htq_n : I.t + I.q ≤ I.n := Nat.le_trans (I.t_add_q_le_nReal ht) I.hnReal
  have ht_n : I.t ≤ I.n := I.t_le_n
  have hm_def : I.m = I.h + I.p := rfl
  have hi_lt := i.isLt
  unfold ordVisits; dsimp only
  by_cases hid : i.val < I.d
  · simp only [hid, ↓reduceDIte]
    have h := I.ordOwner_commonTriple ht hl i.val (by omega)
    rw [I.ordCommonTask_mid i hid] at h; exact h
  · simp only [hid, ↓reduceDIte]
    by_cases hlow : i.val < I.d + I.lowCnt
    · simp only [hlow, ↓reduceDIte]
      by_cases hurg : i.val - I.d < I.u
      · simp only [hurg, ↓reduceDIte]
        refine ⟨?_, ?_, ?_⟩
        · unfold ordOwner ordOwnerRow2; dsimp only
          rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
        · unfold ordOwner ordOwnerRow3; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
        · unfold ordOwner ordOwnerTail; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
      · simp only [hurg, ↓reduceDIte]
        let idx := i.val - I.d - I.u
        have hidx : idx < I.lowCnt - I.u := by omega
        have hp_low := I.ordLowOffsets_props ht hl hidx
        let x := I.ordLowOffsets[idx]'(by rw [I.ordLowOffsets_length ht hl]; exact hidx)
        have hcont : I.ordLowOffsets.contains x = true :=
          List.contains_iff_mem.mpr (List.getElem_mem _)
        have hidx_eq : I.ordLowOffsets.idxOf x = idx := I.ordLowOffsets_idxOf ht hl hidx
        refine ⟨?_, ?_, ?_⟩
        · unfold ordOwner ordOwnerRow2; dsimp only
          dsimp only [x, idx] at hp_low hcont hidx_eq hidx
          have hsub : I.D + I.ordLowOffsets[i.val - I.d - I.u]'(by rw [I.ordLowOffsets_length ht hl]; exact hidx) - I.D =
              I.ordLowOffsets[i.val - I.d - I.u]'(by rw [I.ordLowOffsets_length ht hl]; exact hidx) := by omega
          rw [dite_eq_right (by omega), dite_eq_left (by omega), hsub,
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hcont,
              dite_eq_left (by rw [hidx_eq]; exact hidx)]
          congr 1; apply Fin.ext; dsimp only; omega
        · unfold ordOwner ordOwnerRow3; dsimp only
          dsimp only [x, idx] at hp_low hcont hidx_eq hidx
          have hsub : 2 * I.D + I.ordLowOffsets[i.val - I.d - I.u]'(by rw [I.ordLowOffsets_length ht hl]; exact hidx) - 2 * I.D =
              I.ordLowOffsets[i.val - I.d - I.u]'(by rw [I.ordLowOffsets_length ht hl]; exact hidx) := by omega
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left (by omega), hsub,
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hcont,
              dite_eq_left (by rw [hidx_eq]; exact hidx)]
          congr 1; apply Fin.ext; dsimp only; omega
        · unfold ordOwner ordOwnerTail ordNonUrgentTail; dsimp only
          by_cases hp0 : 0 < I.p
          · simp only [hp0, ↓reduceIte, ↓reduceDIte]
            have hf_eq : I.f = min I.G I.h := by unfold f; simp [hp0]
            have hz_eq : I.z = I.m - I.G := by unfold z; simp [hp0]
            have hJ_eq : I.J = I.f + I.z := rfl
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left (by unfold lowCnt at *; omega),
                dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left (by unfold lowCnt at *; omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [hp0, ↓reduceIte, ↓reduceDIte]
            have hz₀_def : I.z₀ = I.h - I.L := rfl
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left (by unfold lowCnt at *; omega),
                dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
    · simp only [hlow, ↓reduceDIte]
      let j := I.r - 1 - i.val
      have hj_lt : j < I.m := by unfold lowCnt at hlow; omega
      -- v2 owner (tail):
      have hv2 : I.ordOwner ht hl (3 * I.D + I.highTau j) = .mid i := by
        have htau_le := I.highTau_le_q_add_a ht hl hj_lt
        unfold ordOwner ordOwnerTail highTau; dsimp only
        by_cases hp0 : 0 < I.p
        · have hf_eq : I.f = min I.G I.h := by unfold f; simp [hp0]
          have hz_eq : I.z = I.m - I.G := by unfold z; simp [hp0]
          have hJ_eq : I.J = I.f + I.z := rfl
          simp only [hp0, ↓reduceIte, ↓reduceDIte]
          by_cases h1 : j < I.f
          · simp only [h1, ↓reduceIte]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h1, ↓reduceIte]
            by_cases h2 : I.G ≤ j
            · simp only [h2, ↓reduceIte]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_left (by omega),
                  dite_eq_right (by omega), dite_eq_left (by omega)]
              congr 1; apply Fin.ext; dsimp only; omega
            · simp only [h2, ↓reduceIte]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_right (by omega), dite_eq_right (by unfold lowCnt at *; omega),
                  dite_eq_left (by unfold lowCnt at *; omega),
                  dite_eq_right (by unfold lowCnt at *; omega),
                  dite_eq_right (by unfold lowCnt at *; omega),
                  dite_eq_right (by unfold lowCnt at *; omega)]
              congr 1; apply Fin.ext; dsimp only; omega
        · simp only [hp0, ↓reduceIte, ↓reduceDIte]
          have hz₀_def : I.z₀ = I.h - I.L := rfl
          by_cases h1 : I.L ≤ j
          · simp only [h1, ↓reduceIte]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h1, ↓reduceIte]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left (by omega),
                dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
      -- v3 owner (tail List 5a):
      have hv3 : I.ordOwner ht hl (3 * I.D + 2 * I.n - I.m + (j + 1)) = .mid i := by
        have hhn_lo := I.hn_lo
        unfold ordOwner ordOwnerTail; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      by_cases hjh : I.r - 1 - i.val < I.h
      · simp only [hjh, ↓reduceIte]
        refine ⟨?_, hv2, hv3⟩
        have hx_lo := I.crossX_ge_base (j + 1)
        have hx_hi := I.crossX_le_K ht hl (j := j + 1) (by omega)
        have hK_le : I.K ≤ I.D - I.e := by
          have htq := I.t_add_q_lt_three_r ht
          have hJ : I.J ≤ I.m := by
            unfold J f z z₀; by_cases hp : 0 < I.p <;> simp only [hp, ↓reduceIte] <;> omega
          unfold K; omega
        have hisc : I.ordIsCross (I.crossX (j + 1)) = true :=
          I.ordIsCross_eq_true.mpr ⟨⟨j, hjh⟩, rfl⟩
        have hnotlow : I.ordLowOffsets.contains (I.crossX (j + 1)) = false := by
          cases h : I.ordLowOffsets.contains (I.crossX (j + 1))
          · rfl
          · rcases List.mem_iff_getElem.mp (List.contains_iff_mem.mp h) with ⟨k, hk, heq⟩
            have hlen := I.ordLowOffsets_length ht hl
            have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
            rw [heq] at hp; rw [hp.2.2] at hisc; cases hisc
        have hidx_eq : I.crossList.idxOf (I.crossX (j + 1)) = j := I.crossList_idxOf hjh
        unfold ordOwner ordOwnerRow2; dsimp only
        dsimp only [j] at hx_lo hx_hi hisc hnotlow hidx_eq
        have hsub : I.D + I.crossX (I.r - 1 - i.val + 1) - I.D = I.crossX (I.r - 1 - i.val + 1) := by omega
        rw [dite_eq_right (by omega), dite_eq_left (by omega), hsub,
            dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by rw [hnotlow]; simp), dite_eq_left hisc,
            dite_eq_left (by rw [hidx_eq]; exact hjh)]
        congr 1; apply Fin.ext; dsimp only; omega
      · simp only [hjh, ↓reduceIte]
        refine ⟨?_, hv2, hv3⟩
        have hidx : j - I.h < I.p := by omega
        have hb := I.pairX_bounds ht hl hidx
        have hisp : I.ordIsPair (I.pairX (j - I.h)) = true :=
          I.ordIsPair_eq_true.mpr ⟨⟨j - I.h, hidx⟩, rfl⟩
        have hnotlow : I.ordLowOffsets.contains (I.pairX (j - I.h)) = false := by
          cases h : I.ordLowOffsets.contains (I.pairX (j - I.h))
          · rfl
          · rcases List.mem_iff_getElem.mp (List.contains_iff_mem.mp h) with ⟨k, hk, heq⟩
            have hlen := I.ordLowOffsets_length ht hl
            have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
            omega
        have hnotc : I.ordIsCross (I.pairX (j - I.h)) = false := by
          cases h : I.ordIsCross (I.pairX (j - I.h))
          · rfl
          · rcases I.ordIsCross_eq_true.mp h with ⟨j', heq⟩
            have h1 : I.crossX (j'.val + 1) ≤ I.crossX I.h := by
              by_cases he : j'.val + 1 = I.h
              · rw [he]; exact Nat.le_refl _
              · exact Nat.le_of_lt (I.crossX_strict_mono (by have := j'.isLt; omega))
            have h2 : I.pairX 0 ≤ I.pairX (j - I.h) := by
              by_cases hi0 : j - I.h = 0
              · rw [hi0]; exact Nat.le_refl _
              · exact Nat.le_of_lt (I.pairX_strict_mono ht hl (by omega) hidx)
            have h3 := I.crossX_lt_pairX ht hl (by omega)
            omega
        have hidx_eq : I.pairList.idxOf (I.pairX (j - I.h)) = j - I.h := I.pairList_idxOf ht hl hidx
        unfold ordOwner ordOwnerRow2; dsimp only
        dsimp only [j] at hb hisp hnotlow hnotc hidx_eq hidx
        have hsub : I.D + I.pairX (I.r - 1 - i.val - I.h) - I.D = I.pairX (I.r - 1 - i.val - I.h) := by omega
        rw [dite_eq_right (by omega), dite_eq_left (by omega), hsub,
            dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by rw [hnotlow]; simp), dite_eq_right (by rw [hnotc]; simp),
            dite_eq_left hisp, dite_eq_left (by rw [hidx_eq]; exact hidx)]
        congr 1; apply Fin.ext; dsimp only; omega

private theorem ordOwner_outer (ht : 0 < I.t) (hl : I.l = 0) (j : Fin I.n) :
    let (a1, a2, a3) := I.ordVisits ht hl (.outer j)
    I.ordOwner ht hl a1 = .outer j ∧ I.ordOwner ht hl a2 = .outer j ∧ I.ordOwner ht hl a3 = .outer j := by
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
  have hr := I.hr
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hn_lo := I.hn_lo
  have htq_n : I.t + I.q ≤ I.n := Nat.le_trans (I.t_add_q_le_nReal ht) I.hnReal
  have ht_n : I.t ≤ I.n := I.t_le_n
  have hm_def : I.m = I.h + I.p := rfl
  have hj_lt := j.isLt
  have hv3 : I.ordOwner ht hl (3 * I.D + 2 * I.n + (j.val + 1)) = .outer j := by
    unfold ordOwner ordOwnerTail; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  unfold ordVisits; dsimp only
  by_cases h1 : j.val < I.e
  · simp only [h1, ↓reduceIte]
    have hnotp : I.ordIsPair (I.D - I.e + (j.val + 1)) = false := by
      cases h : I.ordIsPair (I.D - I.e + (j.val + 1))
      · rfl
      · rcases I.ordIsPair_eq_true.mp h with ⟨i, heq⟩
        have hb := I.pairX_bounds ht hl i.isLt; omega
    have hnotc : I.ordIsCross (I.D - I.e + (j.val + 1)) = false := by
      cases h : I.ordIsCross (I.D - I.e + (j.val + 1))
      · rfl
      · rcases I.ordIsCross_eq_true.mp h with ⟨i, heq⟩
        have hK := I.crossX_le_K ht hl (j := i.val + 1) (by have := i.isLt; omega)
        have htq := I.t_add_q_lt_three_r ht
        have hJ : I.J ≤ I.m := by
          unfold J f z z₀; by_cases hp : 0 < I.p <;> simp only [hp, ↓reduceIte] <;> omega
        unfold K at hK; omega
    have hnotlow : I.ordLowOffsets.contains (I.D - I.e + (j.val + 1)) = false := by
      cases h : I.ordLowOffsets.contains (I.D - I.e + (j.val + 1))
      · rfl
      · rcases List.mem_iff_getElem.mp (List.contains_iff_mem.mp h) with ⟨k, hk, heq⟩
        have hlen := I.ordLowOffsets_length ht hl
        have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u); omega
    refine ⟨?_, ?_, hv3⟩
    · unfold ordOwner ordOwnerRow1; dsimp only
      rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by rw [hnotp]; simp), dite_eq_left (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · unfold ordOwner ordOwnerRow3; dsimp only
      have hsub : 2 * I.D + (I.D - I.e + (j.val + 1)) - 2 * I.D = I.D - I.e + (j.val + 1) := by omega
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), hsub,
          dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by rw [hnotlow]; simp), dite_eq_right (by rw [hnotc]; simp),
          dite_eq_right (by rw [hnotp]; simp), dite_eq_left (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j.val < 2 * I.e
    · simp only [h2, ↓reduceIte]
      have hnotp : I.ordIsPair (I.D - I.e + (j.val - I.e + 1)) = false := by
        cases h : I.ordIsPair (I.D - I.e + (j.val - I.e + 1))
        · rfl
        · rcases I.ordIsPair_eq_true.mp h with ⟨i, heq⟩
          have hb := I.pairX_bounds ht hl i.isLt; omega
      have hnotc : I.ordIsCross (I.D - I.e + (j.val - I.e + 1)) = false := by
        cases h : I.ordIsCross (I.D - I.e + (j.val - I.e + 1))
        · rfl
        · rcases I.ordIsCross_eq_true.mp h with ⟨i, heq⟩
          have hK := I.crossX_le_K ht hl (j := i.val + 1) (by have := i.isLt; omega)
          have htq := I.t_add_q_lt_three_r ht
          have hJ : I.J ≤ I.m := by
            unfold J f z z₀; by_cases hp : 0 < I.p <;> simp only [hp, ↓reduceIte] <;> omega
          unfold K at hK; omega
      have hnotlow : I.ordLowOffsets.contains (I.D - I.e + (j.val - I.e + 1)) = false := by
        cases h : I.ordLowOffsets.contains (I.D - I.e + (j.val - I.e + 1))
        · rfl
        · rcases List.mem_iff_getElem.mp (List.contains_iff_mem.mp h) with ⟨k, hk, heq⟩
          have hlen := I.ordLowOffsets_length ht hl
          have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u); omega
      refine ⟨?_, ?_, hv3⟩
      · unfold ordOwner ordOwnerRow2; dsimp only
        have hsub : 2 * I.D - I.e + (j.val - I.e + 1) - I.D = I.D - I.e + (j.val - I.e + 1) := by omega
        rw [dite_eq_right (by omega), dite_eq_left (by omega), hsub,
            dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by rw [hnotlow]; simp), dite_eq_right (by rw [hnotc]; simp),
            dite_eq_right (by rw [hnotp]; simp), dite_eq_left (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      · unfold ordOwner ordOwnerTail; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : j.val < 2 * I.e + I.p
      · simp only [h3, ↓reduceIte]
        have hidx : j.val - 2 * I.e < I.p := by omega
        have hb := I.pairX_bounds ht hl hidx
        have hisp : I.ordIsPair (I.pairX (j.val - 2 * I.e)) = true :=
          I.ordIsPair_eq_true.mpr ⟨⟨j.val - 2 * I.e, hidx⟩, rfl⟩
        have hnotlow : I.ordLowOffsets.contains (I.pairX (j.val - 2 * I.e)) = false := by
          cases h : I.ordLowOffsets.contains (I.pairX (j.val - 2 * I.e))
          · rfl
          · rcases List.mem_iff_getElem.mp (List.contains_iff_mem.mp h) with ⟨k, hk, heq⟩
            have hlen := I.ordLowOffsets_length ht hl
            have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u); omega
        have hnotc : I.ordIsCross (I.pairX (j.val - 2 * I.e)) = false := by
          cases h : I.ordIsCross (I.pairX (j.val - 2 * I.e))
          · rfl
          · rcases I.ordIsCross_eq_true.mp h with ⟨j', heq⟩
            have h1' : I.crossX (j'.val + 1) ≤ I.crossX I.h := by
              by_cases he : j'.val + 1 = I.h
              · rw [he]; exact Nat.le_refl _
              · exact Nat.le_of_lt (I.crossX_strict_mono (by have := j'.isLt; omega))
            have h2' : I.pairX 0 ≤ I.pairX (j.val - 2 * I.e) := by
              by_cases hi0 : j.val - 2 * I.e = 0
              · rw [hi0]; exact Nat.le_refl _
              · exact Nat.le_of_lt (I.pairX_strict_mono ht hl (by omega) hidx)
            have h3' := I.crossX_lt_pairX ht hl (by omega)
            omega
        have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
        have hidx_eq : I.pairList.idxOf (I.pairX (j.val - 2 * I.e)) = j.val - 2 * I.e :=
          I.pairList_idxOf ht hl hidx
        refine ⟨?_, ?_, hv3⟩
        · unfold ordOwner ordOwnerRow1; dsimp only
          rw [dite_eq_left (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left hisp, dite_eq_left (by rw [hidx_eq]; exact hidx)]
          congr 1; apply Fin.ext; dsimp only; omega
        · unfold ordOwner ordOwnerRow3; dsimp only
          have hsub : 2 * I.D + I.pairX (j.val - 2 * I.e) - 2 * I.D = I.pairX (j.val - 2 * I.e) := by omega
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left (by omega), hsub,
              dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by rw [hnotlow]; simp), dite_eq_right (by rw [hnotc]; simp),
              dite_eq_left hisp, dite_eq_left (by rw [hidx_eq]; exact hidx)]
          congr 1; apply Fin.ext; dsimp only; omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : j.val < 2 * I.e + I.p + I.g
        · simp only [h4, ↓reduceIte]
          refine ⟨?_, ?_, hv3⟩
          · unfold ordOwner ordOwnerRow3; dsimp only
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
                dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          · unfold ordOwner ordOwnerTail; dsimp only
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
        · simp only [h4, ↓reduceIte]
          by_cases h5 : j.val < I.t
          · simp only [h5, ↓reduceIte]
            let idx := j.val - (2 * I.e + I.p + I.g)
            have hidx : idx < I.h := by omega
            have hx_lo := I.crossX_ge_base (idx + 1)
            have hx_hi := I.crossX_le_K ht hl (j := idx + 1) (by omega)
            have hK_le : I.K ≤ I.D - I.e := by
              have htq := I.t_add_q_lt_three_r ht
              have hJ : I.J ≤ I.m := by
                unfold J f z z₀; by_cases hp : 0 < I.p <;> simp only [hp, ↓reduceIte] <;> omega
              unfold K; omega
            have hisc : I.ordIsCross (I.crossX (idx + 1)) = true :=
              I.ordIsCross_eq_true.mpr ⟨⟨idx, hidx⟩, rfl⟩
            have hnotlow : I.ordLowOffsets.contains (I.crossX (idx + 1)) = false := by
              cases h : I.ordLowOffsets.contains (I.crossX (idx + 1))
              · rfl
              · rcases List.mem_iff_getElem.mp (List.contains_iff_mem.mp h) with ⟨k, hk, heq⟩
                have hlen := I.ordLowOffsets_length ht hl
                have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
                rw [heq] at hp; rw [hp.2.2] at hisc; cases hisc
            have hidx_eq : I.crossList.idxOf (I.crossX (idx + 1)) = idx := I.crossList_idxOf hidx
            refine ⟨?_, ?_, hv3⟩
            · unfold ordOwner ordOwnerRow3; dsimp only
              dsimp only [idx] at hx_lo hx_hi hisc hnotlow hidx_eq hidx
              have hsub : 2 * I.D + I.crossX (j.val - (2 * I.e + I.p + I.g) + 1) - 2 * I.D =
                  I.crossX (j.val - (2 * I.e + I.p + I.g) + 1) := by omega
              rw [dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_left (by omega), hsub,
                  dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_right (by rw [hnotlow]; simp), dite_eq_left hisc,
                  dite_eq_left (by rw [hidx_eq]; exact hidx)]
              congr 1; apply Fin.ext; dsimp only; omega
            · unfold ordOwner ordOwnerTail; dsimp only
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_left (by omega)]
              congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h5, ↓reduceIte]
            by_cases h6 : j.val < I.t + I.q
            · simp only [h6, ↓reduceIte]
              refine ⟨?_, ?_, hv3⟩
              · unfold ordOwner ordOwnerTail; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega
              · unfold ordOwner ordOwnerTail; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega
            · simp only [h6, ↓reduceIte]
              refine ⟨?_, ?_, hv3⟩
              · unfold ordOwner ordOwnerTail; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega
              · unfold ordOwner ordOwnerTail; dsimp only
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_left (by omega)]
                congr 1; apply Fin.ext; dsimp only; omega

/-! ### Validity verification helpers -/

private theorem ordCommonTriple_valid (ht : 0 < I.t) (hl : I.l = 0) (k : Nat) (hk : k < I.D - I.a) :
    let (a1, a2, a3) := I.ordCommonTriple ht hl k hk
    0 < a1 ∧ a1 ≤ I.D ∧ a1 < a2 ∧ a2 ≤ a1 + I.D ∧ a2 < a3 ∧ a3 ≤ a2 + I.D := by
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
  have hr := I.hr
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hm_def : I.m = I.h + I.p := rfl
  unfold ordCommonTriple; dsimp only
  by_cases h1 : k < I.e
  · simp only [h1, ↓reduceDIte]; omega
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : k < I.e + I.g
    · simp only [h2, ↓reduceDIte]; omega
    · simp only [h2, ↓reduceDIte]
      let idx := k - (I.e + I.g)
      have hidx : idx < I.D - I.a - (I.e + I.g) := by omega
      let x := I.ordUnused1[idx]'(by rw [I.ordUnused1_length ht hl]; exact hidx)
      let y := I.ordUnused2[idx]'(by rw [I.ordUnused2_length ht hl]; exact hidx)
      have hx_rng : 1 ≤ x ∧ x ≤ I.D := by
        have hm : x ∈ I.ordUnused1 := List.getElem_mem _
        unfold ordUnused1 at hm; rw [List.mem_filter, mem_rangeClosed] at hm; exact hm.1
      have hy_rng : 1 ≤ y ∧ y ≤ I.D := by
        have hm : y ∈ I.ordUnused2 := List.getElem_mem _
        unfold ordUnused2 at hm; rw [List.mem_filter, mem_rangeClosed] at hm; exact hm.1
      have hdom : y ≤ x := I.ordUnused2_le_ordUnused1 ht hl hidx
      change 0 < x ∧ x ≤ I.D ∧ x < I.D + y ∧ I.D + y ≤ x + I.D ∧ I.D + y < 2 * I.D + y ∧ 2 * I.D + y ≤ I.D + y + I.D
      omega

private theorem ordVisits_valid (ht : 0 < I.t) (hl : I.l = 0) (τ : CoreTask I.D I.r I.n) :
    let (a1, a2, a3) := I.ordVisits ht hl τ
    0 < a1 ∧ a1 ≤ I.taskDeadline τ ∧
    a1 < a2 ∧ a2 ≤ a1 + I.taskDeadline τ ∧
    a2 < a3 ∧ a3 ≤ a2 + I.taskDeadline τ := by
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
  have hr := I.hr
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hd_add : I.d + I.a = I.r := by unfold d; omega
  have hn_lo := I.hn_lo
  have hn_hi := I.hn_hi
  have htq_n : I.t + I.q ≤ I.n := Nat.le_trans (I.t_add_q_le_nReal ht) I.hnReal
  have ht_n : I.t ≤ I.n := I.t_le_n
  have hm_def : I.m = I.h + I.p := rfl
  cases τ with
  | common i =>
    exact I.ordCommonTriple_valid ht hl (I.d + i.val) (by have := i.isLt; omega)
  | mid i =>
    have hi_lt := i.isLt
    unfold ordVisits taskDeadline; dsimp only
    by_cases hid : i.val < I.d
    · simp only [hid, ↓reduceDIte]
      have h := I.ordCommonTriple_valid ht hl i.val (by omega)
      omega
    · simp only [hid, ↓reduceDIte]
      by_cases hlow : i.val < I.d + I.lowCnt
      · simp only [hlow, ↓reduceDIte]
        by_cases hurg : i.val - I.d < I.u
        · simp only [hurg, ↓reduceDIte]
          have hact := I.active_slack_ge ⟨i.val - I.d, by omega⟩
          have hfin : (⟨I.d + (i.val - I.d), by unfold d; omega⟩ : Fin I.r) = i := by
            apply Fin.ext; dsimp only; omega
          rw [hfin] at hact; dsimp only at hact; omega
        · simp only [hurg, ↓reduceDIte]
          have hidx : i.val - I.d - I.u < I.lowCnt - I.u := by omega
          have hp_low := I.ordLowOffsets_props ht hl hidx
          have hnotu : ¬(I.s ⟨I.d + (i.val - I.d), by unfold d; omega⟩ < max (2 * I.a) (I.q + I.a)) :=
            fun hlt => hurg ((I.urgent_iff ⟨i.val - I.d, by omega⟩).mp hlt)
          have hfin : (⟨I.d + (i.val - I.d), by unfold d; omega⟩ : Fin I.r) = i := by
            apply Fin.ext; dsimp only; omega
          rw [hfin] at hnotu
          unfold ordNonUrgentTail
          by_cases hp0 : 0 < I.p
          · simp only [hp0, ↓reduceIte]
            have hf_eq : I.f = min I.G I.h := by unfold f; simp [hp0]
            have hz_eq : I.z = I.m - I.G := by unfold z; simp [hp0]
            have hJ_eq : I.J = I.f + I.z := rfl
            unfold lowCnt at *; omega
          · simp only [hp0, ↓reduceIte]
            unfold lowCnt at *; omega
      · simp only [hlow, ↓reduceDIte]
        let j := I.r - 1 - i.val
        have hj_lt : j < I.m := by unfold lowCnt at hlow; omega
        have hS_eq : I.highSlack j = I.s i := by
          unfold highSlack
          congr 1; apply Fin.ext; dsimp only; omega
        have hS_K : I.K ≤ I.s i := hS_eq ▸ I.highSlack_ge_K ht hl hj_lt
        have htau_le := I.highTau_le_q_add_a ht hl hj_lt
        by_cases hjh : I.r - 1 - i.val < I.h
        · simp only [hjh, ↓reduceIte]
          have hx_lo := I.crossX_ge_base (j + 1)
          have hx_hi := I.crossX_le_K ht hl (j := j + 1) (by omega)
          have hK_le : I.K ≤ I.D := by
            have htq := I.t_add_q_lt_three_r ht
            have hJ : I.J ≤ I.m := by
              unfold J f z z₀; by_cases hp : 0 < I.p <;> simp only [hp, ↓reduceIte] <;> omega
            unfold K; omega
          have hstep : I.D + I.highTau j - I.highSlack j ≤ I.crossX (j + 1) := by
            simp only [crossX]; omega
          rw [hS_eq] at hstep
          dsimp only [j] at hx_lo hx_hi hstep htau_le hj_lt
          omega
        · simp only [hjh, ↓reduceIte]
          have hb := I.pairX_bounds ht hl (by omega : j - I.h < I.p)
          have hj_eq : I.h + (j - I.h) = j := by omega
          rw [hj_eq, hS_eq] at hb
          dsimp only [j] at hb htau_le hj_lt
          omega
  | outer j =>
    have hj_lt := j.isLt
    have hEj_2D : 2 * I.D ≤ I.E j := I.hE_ge_2D j
    unfold ordVisits taskDeadline; dsimp only
    by_cases h1 : j.val < I.e
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.val < 2 * I.e
      · simp only [h2, ↓reduceIte]; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.val < 2 * I.e + I.p
        · simp only [h3, ↓reduceIte]
          have hb := I.pairX_bounds ht hl (by omega : j.val - 2 * I.e < I.p)
          omega
        · simp only [h3, ↓reduceIte]
          by_cases h4 : j.val < 2 * I.e + I.p + I.g
          · simp only [h4, ↓reduceIte]
            have h5 := I.eq5 ⟨j.val, by omega⟩ (by dsimp only; omega)
            dsimp only at h5
            have hfin : (⟨j.val, by have := I.t_le_n; omega⟩ : Fin I.n) = j := Fin.ext rfl
            rw [hfin] at h5
            omega
          · simp only [h4, ↓reduceIte]
            by_cases h5 : j.val < I.t
            · simp only [h5, ↓reduceIte]
              have hh_pos : 0 < I.h := by omega
              have he0 : I.e = 0 := by rcases hord.2.2 with h0 | e0 <;> omega
              have hidx : j.val - (2 * I.e + I.p + I.g) < I.h := by omega
              have hcr := I.crossX_outer_deadline ht hl hh_pos ⟨j.val - (2 * I.e + I.p + I.g), hidx⟩
              dsimp only at hcr
              have hfin : (⟨I.a + (j.val - (2 * I.e + I.p + I.g)), by have := I.t_le_n; omega⟩ : Fin I.n) = j := by
                apply Fin.ext; dsimp only; omega
              rw [hfin] at hcr
              have hx_lo := I.crossX_ge_base (j.val - (2 * I.e + I.p + I.g) + 1)
              have hx_hi := I.crossX_le_K ht hl (j := j.val - (2 * I.e + I.p + I.g) + 1) (by omega)
              have hK_le : I.K ≤ I.D := by
                have htq := I.t_add_q_lt_three_r ht
                have hJ : I.J ≤ I.m := by
                  unfold J f z z₀; by_cases hp : 0 < I.p <;> simp only [hp, ↓reduceIte] <;> omega
                unfold K; omega
              omega
            · simp only [h5, ↓reduceIte]
              by_cases h6 : j.val < I.t + I.q
              · simp only [h6, ↓reduceIte]
                have he1 := I.eq1_first j (by omega)
                omega
              · simp only [h6, ↓reduceIte]
                have he2 := I.eq1_second j (by omega)
                omega

/-- **Ordinary-case feasibility (Sections 6, 7, 8)**:
When `t > 0` and `l = 0`, `I.deadlines` admits a valid 3-visit schedule. -/
theorem core_feasible_ordinary (ht : 0 < I.t) (hl : I.l = 0) :
    Feasible 3 I.deadlines := by
  let cal : CoreCalendar I := {
    v1 := fun τ => (I.ordVisits ht hl τ).1
    v2 := fun τ => (I.ordVisits ht hl τ).2.1
    v3 := fun τ => (I.ordVisits ht hl τ).2.2
    owner := I.ordOwner ht hl
    owner_v1 := fun τ => by
      cases τ with
      | common i =>
        have h := I.ordOwner_commonTriple ht hl (I.d + i.val) (by unfold d; have := I.a_le_r; have := i.isLt; omega)
        rw [I.ordCommonTask_common i] at h; exact h.1
      | mid i => exact (I.ordOwner_mid ht hl i).1
      | outer j => exact (I.ordOwner_outer ht hl j).1
    owner_v2 := fun τ => by
      cases τ with
      | common i =>
        have h := I.ordOwner_commonTriple ht hl (I.d + i.val) (by unfold d; have := I.a_le_r; have := i.isLt; omega)
        rw [I.ordCommonTask_common i] at h; exact h.2.1
      | mid i => exact (I.ordOwner_mid ht hl i).2.1
      | outer j => exact (I.ordOwner_outer ht hl j).2.1
    owner_v3 := fun τ => by
      cases τ with
      | common i =>
        have h := I.ordOwner_commonTriple ht hl (I.d + i.val) (by unfold d; have := I.a_le_r; have := i.isLt; omega)
        rw [I.ordCommonTask_common i] at h; exact h.2.2
      | mid i => exact (I.ordOwner_mid ht hl i).2.2
      | outer j => exact (I.ordOwner_outer ht hl j).2.2
    valid_v1 := fun τ => ⟨(I.ordVisits_valid ht hl τ).1, (I.ordVisits_valid ht hl τ).2.1⟩
    valid_v2 := fun τ => ⟨(I.ordVisits_valid ht hl τ).2.2.1, (I.ordVisits_valid ht hl τ).2.2.2.1⟩
    valid_v3 := fun τ => ⟨(I.ordVisits_valid ht hl τ).2.2.2.2.1, (I.ordVisits_valid ht hl τ).2.2.2.2.2⟩
  }
  exact ⟨cal.toSchedule⟩

end Ordinary

end CoreInput

end Pinwheel.ThreeVisits.OuterPressure
