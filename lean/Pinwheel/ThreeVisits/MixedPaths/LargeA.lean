import Pinwheel.ThreeVisits.MixedPaths.Suffix

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Large-`a` schedule (`mixed_paths.md`, end of Section 2: `a ≥ 2t`)

When `2 * t ≤ a`, all but the last `3t` of the first `r + t` exceptions are treated as common
tasks (`t` consecutive triples on `1..3t` and `D - 3t` fixed columns on `3t+1..D`),
the last `3t` receive `(D + k, 2D + k, 3D + q + k)`, and the remaining `n - t` outer tasks
take their first visits around them in the tail followed by two full rounds.
-/

namespace MixedInput

/-- Complete 3-visit schedule when `2 * t ≤ a` (Section 2). -/
theorem feasible_large_a (I : MixedInput) (ha : 2 * I.t ≤ I.a) : Feasible 3 I.deadlines := by
  have hD := I.hD_pos
  have hr := I.hr
  have hDr := I.hDr
  have ht_pos := I.t_pos
  have ht_le_n := I.t_le_n
  have htq := I.t_add_q_le_n
  have hda := I.dOff_add_a
  have hn_hi := I.hn_hi
  -- Basic inequalities: `2t ≤ a ≤ r`, `3t ≤ D`, `n - t` outer tail tasks.
  have h2t_le_r : 2 * I.t ≤ I.r := by omega
  have h3t_le_D : 3 * I.t ≤ I.D := by omega
  let D := I.D
  let r := I.r
  let n := I.n
  let t := I.t
  let q := I.q
  let tail := n - t
  -- Common-style index `c ∈ [0, D - 2t)` for common tasks (`0..D-r-1`) and early exceptions (`0..r-2t-1`).
  let commV1 (c : Nat) : Nat := if c < t then 3 * c + 1 else 2 * t + c + 1
  let commV2 (c : Nat) : Nat := if c < t then 3 * c + 2 else D + (2 * t + c + 1)
  let commV3 (c : Nat) : Nat := if c < t then 3 * c + 3 else 2 * D + (2 * t + c + 1)
  let commTask (c : Nat) (hc : c < D - 2 * t) : MixedTask D r n :=
    if h : c < D - r then .common ⟨c, h⟩
    else .exc ⟨c - (D - r), by omega⟩
  let v1 : MixedTask D r n → Nat
    | .common i => commV1 i.val
    | .exc i =>
      if i.val < r - 2 * t then commV1 ((D - r) + i.val)
      else if i.val < r + t then D + (i.val - (r - 2 * t) + 1)
      else
        let m := i.val - (r + t)
        if m < q then 3 * D + (m + 1)
        else 3 * D + 3 * t + (m + 1)
  let v2 : MixedTask D r n → Nat
    | .common i => commV2 i.val
    | .exc i =>
      if i.val < r - 2 * t then commV2 ((D - r) + i.val)
      else if i.val < r + t then 2 * D + (i.val - (r - 2 * t) + 1)
      else
        let m := i.val - (r + t)
        3 * D + 3 * t + tail + (m + 1)
  let v3 : MixedTask D r n → Nat
    | .common i => commV3 i.val
    | .exc i =>
      if i.val < r - 2 * t then commV3 ((D - r) + i.val)
      else if i.val < r + t then 3 * D + q + (i.val - (r - 2 * t) + 1)
      else
        let m := i.val - (r + t)
        3 * D + 3 * t + 2 * tail + (m + 1)
  let dummy : MixedTask D r n := .common ⟨0, by omega⟩
  let owner (day : Nat) : MixedTask D r n :=
    if h1 : 1 ≤ day ∧ day ≤ 3 * t then
      commTask ((day - 1) / 3) (by omega)
    else if h2 : 3 * t < day ∧ day ≤ D then
      commTask (day - 2 * t - 1) (by omega)
    else if h3 : D < day ∧ day ≤ D + 3 * t then
      .exc ⟨(r - 2 * t) + (day - D - 1), by omega⟩
    else if h4 : D + 3 * t < day ∧ day ≤ 2 * D then
      commTask (day - D - 2 * t - 1) (by omega)
    else if h5 : 2 * D < day ∧ day ≤ 2 * D + 3 * t then
      .exc ⟨(r - 2 * t) + (day - 2 * D - 1), by omega⟩
    else if h6 : 2 * D + 3 * t < day ∧ day ≤ 3 * D then
      commTask (day - 2 * D - 2 * t - 1) (by omega)
    else if h7 : 3 * D < day ∧ day ≤ 3 * D + q then
      .exc ⟨r + t + (day - 3 * D - 1), by omega⟩
    else if h8 : 3 * D + q < day ∧ day ≤ 3 * D + q + 3 * t then
      .exc ⟨(r - 2 * t) + (day - 3 * D - q - 1), by omega⟩
    else if h9 : 3 * D + q + 3 * t < day ∧ day ≤ 3 * D + 3 * t + tail then
      .exc ⟨r + t + (day - 3 * D - 3 * t - 1), by omega⟩
    else if h10 : 3 * D + 3 * t + tail < day ∧ day ≤ 3 * D + 3 * t + 2 * tail then
      .exc ⟨r + t + (day - 3 * D - 3 * t - tail - 1), by omega⟩
    else if h11 : 3 * D + 3 * t + 2 * tail < day ∧ day ≤ 3 * D + 3 * t + 3 * tail then
      .exc ⟨r + t + (day - 3 * D - 3 * t - 2 * tail - 1), by omega⟩
    else dummy
  -- Helper lemmas for `owner` on common-style tasks.
  have hown_comm1 : ∀ c (hc : c < D - 2 * t), owner (commV1 c) = commTask c hc := by
    intro c hc
    dsimp only [commV1, owner]
    by_cases hct : c < t
    · simp only [hct, ↓reduceIte]
      rw [dite_eq_left (by omega)]
      have hdiv : (3 * c + 1 - 1) / 3 = c := by omega
      simp only [hdiv]
    · simp only [hct, ↓reduceIte]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      have hsub : 2 * t + c + 1 - 2 * t - 1 = c := by omega
      simp only [hsub]
  have hown_comm2 : ∀ c (hc : c < D - 2 * t), owner (commV2 c) = commTask c hc := by
    intro c hc
    dsimp only [commV2, owner]
    by_cases hct : c < t
    · simp only [hct, ↓reduceIte]
      rw [dite_eq_left (by omega)]
      have hdiv : (3 * c + 2 - 1) / 3 = c := by omega
      simp only [hdiv]
    · simp only [hct, ↓reduceIte]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left (by omega)]
      have hsub : D + (2 * t + c + 1) - D - 2 * t - 1 = c := by omega
      simp only [hsub]
  have hown_comm3 : ∀ c (hc : c < D - 2 * t), owner (commV3 c) = commTask c hc := by
    intro c hc
    dsimp only [commV3, owner]
    by_cases hct : c < t
    · simp only [hct, ↓reduceIte]
      rw [dite_eq_left (by omega)]
      have hdiv : (3 * c + 3 - 1) / 3 = c := by omega
      simp only [hdiv]
    · simp only [hct, ↓reduceIte]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left (by omega)]
      have hsub : 2 * D + (2 * t + c + 1) - 2 * D - 2 * t - 1 = c := by omega
      simp only [hsub]
  have hcomm_common : ∀ (i : Fin (D - r)), commTask i.val (by have := i.isLt; omega) = .common i := by
    intro i; dsimp only [commTask]; rw [dite_eq_left i.isLt]
  have hcomm_exc : ∀ (i : Fin (r + n)) (hi : i.val < r - 2 * t),
      commTask ((D - r) + i.val) (by omega) = .exc i := by
    intro i hi; dsimp only [commTask]; rw [dite_eq_right (by omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  let cal : MixedCalendar I := {
    v1 := v1
    v2 := v2
    v3 := v3
    owner := owner
    owner_v1 := fun τ => by
      cases τ with
      | common i =>
        change owner (commV1 i.val) = .common i
        rw [hown_comm1 i.val (by have := i.isLt; omega), hcomm_common i]
      | exc i =>
        have hi_lt := i.isLt
        dsimp only [v1]
        by_cases h1 : i.val < r - 2 * t
        · simp only [h1, ↓reduceIte]
          rw [hown_comm1 ((D - r) + i.val) (by omega), hcomm_exc i h1]
        · by_cases h2 : i.val < r + t
          · simp only [h1, h2, ↓reduceIte]
            dsimp only [owner]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h1, h2, ↓reduceIte]
            by_cases hq : i.val - (r + t) < q
            · simp only [hq, ↓reduceIte]
              dsimp only [owner]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_left (by omega)]
              congr 1; apply Fin.ext; dsimp only; omega
            · simp only [hq, ↓reduceIte]
              dsimp only [owner]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by dsimp only [tail]; omega)]
              congr 1; apply Fin.ext; dsimp only; omega
    owner_v2 := fun τ => by
      cases τ with
      | common i =>
        change owner (commV2 i.val) = .common i
        rw [hown_comm2 i.val (by have := i.isLt; omega), hcomm_common i]
      | exc i =>
        have hi_lt := i.isLt
        dsimp only [v2]
        by_cases h1 : i.val < r - 2 * t
        · simp only [h1, ↓reduceIte]
          rw [hown_comm2 ((D - r) + i.val) (by omega), hcomm_exc i h1]
        · by_cases h2 : i.val < r + t
          · simp only [h1, h2, ↓reduceIte]
            dsimp only [owner]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h1, h2, ↓reduceIte]
            dsimp only [owner]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by dsimp only [tail]; omega),
                dite_eq_left (by dsimp only [tail]; omega)]
            congr 1; apply Fin.ext; dsimp only [tail]; omega
    owner_v3 := fun τ => by
      cases τ with
      | common i =>
        change owner (commV3 i.val) = .common i
        rw [hown_comm3 i.val (by have := i.isLt; omega), hcomm_common i]
      | exc i =>
        have hi_lt := i.isLt
        dsimp only [v3]
        by_cases h1 : i.val < r - 2 * t
        · simp only [h1, ↓reduceIte]
          rw [hown_comm3 ((D - r) + i.val) (by omega), hcomm_exc i h1]
        · by_cases h2 : i.val < r + t
          · simp only [h1, h2, ↓reduceIte]
            dsimp only [owner]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h1, h2, ↓reduceIte]
            dsimp only [owner]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by dsimp only [tail]; omega),
                dite_eq_right (by dsimp only [tail]; omega), dite_eq_left (by dsimp only [tail]; omega)]
            congr 1; apply Fin.ext; dsimp only [tail]; omega
    valid_v1 := fun τ => by
      cases τ with
      | common i =>
        have := i.isLt; dsimp only [v1, commV1, taskDeadline]
        by_cases hct : i.val < t <;> simp only [hct, ↓reduceIte] <;> omega
      | exc i =>
        have hi_lt := i.isLt
        have hgtD := I.hd_gt_D i
        dsimp only [v1, commV1, taskDeadline]
        by_cases h1 : i.val < r - 2 * t
        · simp only [h1, ↓reduceIte]
          by_cases hct : D - r + i.val < t <;> simp only [hct, ↓reduceIte] <;> omega
        · by_cases h2 : i.val < r + t
          · simp only [h1, h2, ↓reduceIte]
            have hsuf := I.dOff_suffixOk (i.val - I.dOff) (by omega)
            have hseq : I.dOff + (i.val - I.dOff) = i.val := by omega
            unfold s at hsuf; dsimp only at hsuf
            have hd_eq : I.dVal ⟨I.dOff + (i.val - I.dOff), by omega⟩ = I.dVal i := by
              congr 1; exact Fin.ext hseq
            rw [hd_eq] at hsuf; omega
          · simp only [h1, h2, ↓reduceIte]
            by_cases hq : i.val - (r + t) < q
            · simp only [hq, ↓reduceIte]
              have he1 := I.eq1_first ⟨i.val - r, by omega⟩ (by dsimp only; omega)
              have hd_eq : I.E ⟨i.val - r, by omega⟩ = I.dVal i := by
                unfold E; congr 1; exact Fin.ext (by dsimp only; omega)
              rw [hd_eq] at he1; dsimp only at he1; omega
            · simp only [hq, ↓reduceIte]
              have he2 := I.eq1_second ⟨i.val - r, by omega⟩ (by dsimp only; omega)
              have hd_eq : I.E ⟨i.val - r, by omega⟩ = I.dVal i := by
                unfold E; congr 1; exact Fin.ext (by dsimp only; omega)
              rw [hd_eq] at he2; dsimp only at he2; omega
    valid_v2 := fun τ => by
      cases τ with
      | common i =>
        have := i.isLt; dsimp only [v1, v2, commV1, commV2, taskDeadline]
        by_cases hct : i.val < t <;> simp only [hct, ↓reduceIte] <;> omega
      | exc i =>
        have hi_lt := i.isLt
        have hgtD := I.hd_gt_D i
        dsimp only [v1, v2, commV1, commV2, taskDeadline]
        by_cases h1 : i.val < r - 2 * t
        · simp only [h1, ↓reduceIte]
          by_cases hct : D - r + i.val < t <;> simp only [hct, ↓reduceIte] <;> omega
        · by_cases h2 : i.val < r + t
          · simp only [h1, h2, ↓reduceIte]; omega
          · simp only [h1, h2, ↓reduceIte]
            have he1 := I.eq1_first ⟨i.val - r, by omega⟩ (by dsimp only; omega)
            have hd_eq : I.E ⟨i.val - r, by omega⟩ = I.dVal i := by
              unfold E; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hd_eq] at he1
            by_cases hq : i.val - (r + t) < q <;> simp only [hq, ↓reduceIte] <;> dsimp only [tail] <;> omega
    valid_v3 := fun τ => by
      cases τ with
      | common i =>
        have := i.isLt; dsimp only [v2, v3, commV2, commV3, taskDeadline]
        by_cases hct : i.val < t <;> simp only [hct, ↓reduceIte] <;> omega
      | exc i =>
        have hi_lt := i.isLt
        have hgtD := I.hd_gt_D i
        dsimp only [v2, v3, commV2, commV3, taskDeadline]
        by_cases h1 : i.val < r - 2 * t
        · simp only [h1, ↓reduceIte]
          by_cases hct : D - r + i.val < t <;> simp only [hct, ↓reduceIte] <;> omega
        · by_cases h2 : i.val < r + t
          · simp only [h1, h2, ↓reduceIte]
            have hsuf := I.dOff_suffixOk (i.val - I.dOff) (by omega)
            have hseq : I.dOff + (i.val - I.dOff) = i.val := by omega
            unfold s at hsuf; dsimp only at hsuf
            have hd_eq : I.dVal ⟨I.dOff + (i.val - I.dOff), by omega⟩ = I.dVal i := by
              congr 1; exact Fin.ext hseq
            rw [hd_eq] at hsuf; omega
          · simp only [h1, h2, ↓reduceIte]
            dsimp only [tail]; omega
  }
  exact ⟨cal.toSchedule⟩

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
