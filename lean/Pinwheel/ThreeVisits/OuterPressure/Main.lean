import Pinwheel.ThreeVisits.OuterPressure.LargeSurplus
import Pinwheel.ThreeVisits.OuterPressure.Ordinary

namespace Pinwheel.ThreeVisits.OuterPressure

/-!
# Top-level Outer-Pressure Theorem (`outer_pressure.md`, Theorem 1)

Assembles:
- `core_feasible_t_zero`: `t = 0` case (3 rounds of common+middle, then 3 rounds of outers).
- `core_feasible`: full core feasibility (`t = 0`, `l > 0`, `l = 0`).
- `outer_pressure_reduced`: `r < excs.length` and `2 * excs.length < 9 * r` via dummy padding + `feasible_drop_suffix`.
- `outer_pressure_pos_r`: peeling induction (`2 * k ≥ 9 * r` via `peel_bound` + `feasible_append_three_consecutive`).
- `outer_pressure`: full Theorem 1 for all `D ≥ 7 * r` with at most `r` exceptions strictly below `2 * D`.
-/

/-- When `I.t = 0`, every outer deadline satisfies `E_j ≥ 3D + (j + 1)`, so 3 rounds of
common+middle tasks on `[1, 3D]` followed by 3 rounds of outer tasks on `[3D + 1, 3D + 3n]`
is a valid 3-visit schedule. -/
theorem CoreInput.core_feasible_t_zero (I : CoreInput) (ht0 : I.t = 0) :
    Feasible 3 I.deadlines := by
  have hDr := I.hDr
  have hn_hi := I.hn_hi
  have hr_le_D : I.r ≤ I.D := by omega
  let v1 : CoreTask I.D I.r I.n → Nat
    | .common i => i.val + 1
    | .mid i => (I.D - I.r) + i.val + 1
    | .outer j => 3 * I.D + j.val + 1
  let v2 : CoreTask I.D I.r I.n → Nat
    | .common i => I.D + i.val + 1
    | .mid i => I.D + (I.D - I.r) + i.val + 1
    | .outer j => 3 * I.D + I.n + j.val + 1
  let v3 : CoreTask I.D I.r I.n → Nat
    | .common i => 2 * I.D + i.val + 1
    | .mid i => 2 * I.D + (I.D - I.r) + i.val + 1
    | .outer j => 3 * I.D + 2 * I.n + j.val + 1
  let rowOwner (x : Nat) : CoreTask I.D I.r I.n :=
    if h1 : x ≤ I.D - I.r then
      .common ⟨x - 1, by have := I.hr; omega⟩
    else if h2 : x ≤ I.D then
      .mid ⟨x - (I.D - I.r) - 1, by omega⟩
    else
      .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  let owner (day : Nat) : CoreTask I.D I.r I.n :=
    if _ : day ≤ I.D then rowOwner day
    else if _ : day ≤ 2 * I.D then rowOwner (day - I.D)
    else if _ : day ≤ 3 * I.D then rowOwner (day - 2 * I.D)
    else
      let pos := day - 3 * I.D
      if _ : pos ≤ I.n then .outer ⟨pos - 1, by have := I.hr; have := I.hn_lo; omega⟩
      else if _ : pos ≤ 2 * I.n then .outer ⟨pos - I.n - 1, by omega⟩
      else if _ : pos ≤ 3 * I.n then .outer ⟨pos - 2 * I.n - 1, by omega⟩
      else .outer ⟨0, by have := I.hr; have := I.hn_lo; omega⟩
  let cal : CoreCalendar I := {
    v1 := v1
    v2 := v2
    v3 := v3
    owner := owner
    owner_v1 := fun τ => by
      cases τ with
      | common i =>
        have hi := i.isLt
        dsimp only [v1, owner, rowOwner]
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        congr 1
      | mid i =>
        have hi := i.isLt
        dsimp only [v1, owner, rowOwner]
        rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      | outer j =>
        have hj := j.isLt
        dsimp only [v1, owner]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
    owner_v2 := fun τ => by
      cases τ with
      | common i =>
        have hi := i.isLt
        dsimp only [v2, owner, rowOwner]
        rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      | mid i =>
        have hi := i.isLt
        dsimp only [v2, owner, rowOwner]
        rw [dite_eq_right (by omega), dite_eq_left (by omega),
            dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      | outer j =>
        have hj := j.isLt
        dsimp only [v2, owner]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
    owner_v3 := fun τ => by
      cases τ with
      | common i =>
        have hi := i.isLt
        dsimp only [v3, owner, rowOwner]
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      | mid i =>
        have hi := i.isLt
        dsimp only [v3, owner, rowOwner]
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      | outer j =>
        have hj := j.isLt
        dsimp only [v3, owner]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
    valid_v1 := fun τ => by
      cases τ with
      | common i => have := i.isLt; dsimp only [v1, CoreInput.taskDeadline]; omega
      | mid i => have := i.isLt; dsimp only [v1, CoreInput.taskDeadline]; omega
      | outer j =>
        have h1 := I.eq1_first j (by omega)
        dsimp only [v1, CoreInput.taskDeadline]; omega
    valid_v2 := fun τ => by
      cases τ with
      | common i => dsimp only [v1, v2, CoreInput.taskDeadline]; omega
      | mid i => dsimp only [v1, v2, CoreInput.taskDeadline]; omega
      | outer j =>
        have h2D := I.hE_ge_2D j
        dsimp only [v1, v2, CoreInput.taskDeadline]; omega
    valid_v3 := fun τ => by
      cases τ with
      | common i => dsimp only [v2, v3, CoreInput.taskDeadline]; omega
      | mid i => dsimp only [v2, v3, CoreInput.taskDeadline]; omega
      | outer j =>
        have h2D := I.hE_ge_2D j
        dsimp only [v2, v3, CoreInput.taskDeadline]; omega
  }
  exact ⟨cal.toSchedule⟩

/-- Every `CoreInput` admits a valid 3-visit schedule. -/
theorem CoreInput.core_feasible (I : CoreInput) : Feasible 3 I.deadlines := by
  by_cases ht0 : I.t = 0
  · exact I.core_feasible_t_zero ht0
  · by_cases hl0 : I.l = 0
    · exact I.core_feasible_ordinary (by omega) hl0
    · exact I.core_feasible_large_surplus (by omega) (by omega)

/-- Reduced case (`0 < r`, `r < excs.length`, `2 * excs.length < 9 * r`):
construct a padded `CoreInput`, apply `core_feasible`, and drop dummy tasks. -/
private theorem outer_pressure_reduced {D r : Nat} {excs : List Nat}
    (hr : 0 < r) (hDr : 7 * r ≤ D)
    (hsort : Sorted excs)
    (hgeD : ∀ d ∈ excs, D ≤ d)
    (houter : ∀ i : Fin excs.length, r ≤ i.val → 2 * D ≤ excs[i])
    (hden : density (List.replicate (D - r) D ++ excs) ≤ 1)
    (hk_lo : r < excs.length) (hk_hi : 2 * excs.length < 9 * r) :
    Feasible 3 (List.replicate (D - r) D ++ excs) := by
  let nReal := excs.length - r
  let n := max nReal (r + 1)
  have hn_lo : r < n := by omega
  have hn_hi : 2 * n < 7 * r := by omega
  have hnReal_le : nReal ≤ n := by omega
  let s : Fin r → Nat := fun i => excs[i.val]'(by omega) - D
  let E : Fin n → Nat := fun j =>
    if h : j.val < nReal then excs[r + j.val]'(by omega)
    else 3 * D + 3 * r + n + 1
  -- Verify `excs = mid_list ++ outer_real_list`.
  have hexcs_split : excs =
      (List.finRange r).map (fun i => D + s i) ++
      (List.finRange nReal).map (fun j => E ⟨j.val, by omega⟩) := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_map, List.length_finRange]; omega
    · intro idx h1 h2
      by_cases hlt : idx < r
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_finRange]
        have hd : D ≤ excs[idx]'h1 := hgeD _ (List.getElem_mem h1)
        dsimp only [s]; simp only [Fin.val_cast]; omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        dsimp only [E]
        have hlt' : idx - r < nReal := by omega
        rw [dite_eq_left hlt']
        congr 1; omega
  have hden' : density (List.replicate (D - r) D ++
      (List.finRange r).map (fun i => D + s i) ++
      (List.finRange nReal).map (fun j => E ⟨j.val, by omega⟩)) ≤ 1 := by
    rw [List.append_assoc, ← hexcs_split]; exact hden
  have hbudget := outer_cost_le_weight_sum (by omega : r ≤ D) (by omega : 0 < D) hden'
  -- Verify `E` is sorted (Wait: could `excs[r + j] > 3D + 3r + n + 1`?
  -- Note: `E` must be sorted! So set dummy value to `max (3 * D + 3 * r + n + 1) (excs[excs.length - 1] + 1)`!)
  let dummyVal := max (3 * D + 3 * r + n + 1) (excs[excs.length - 1]'(by omega) + 1)
  let E' : Fin n → Nat := fun j =>
    if h : j.val < nReal then excs[r + j.val]'(by omega) else dummyVal
  have hE'_eq : ∀ j : Fin nReal, E' ⟨j.val, by omega⟩ = E ⟨j.val, by omega⟩ := by
    intro j; dsimp only [E', E]; rw [dite_eq_left j.isLt, dite_eq_left j.isLt]
  have hbudget' : finSum (fun j : Fin nReal => (3 * (D : Rat)) / (E' ⟨j.val, by omega⟩ : Rat)) ≤
      finSum (fun i : Fin r => weight D (s i)) := by
    have hfun : (fun j : Fin nReal => (3 * (D : Rat)) / (E' ⟨j.val, by omega⟩ : Rat)) =
        (fun j : Fin nReal => (3 * (D : Rat)) / (E ⟨j.val, by omega⟩ : Rat)) := by
      funext j; rw [hE'_eq j]
    rw [hfun]; exact hbudget
  let I : CoreInput := {
    D := D
    r := r
    n := n
    nReal := nReal
    hr := hr
    hDr := hDr
    hn_lo := hn_lo
    hn_hi := hn_hi
    hnReal := hnReal_le
    s := s
    E := E'
    hs_sorted := fun i j hij => by
      dsimp only [s]
      by_cases heq : i.val = j.val
      · have : i = j := Fin.ext heq; subst this; exact Nat.le_refl _
      · have hle := List.pairwise_iff_getElem.mp hsort i.val j.val (by omega) (by omega) (by omega)
        omega
    hE_sorted := fun i j hij => by
      dsimp only [E']
      by_cases hi : i.val < nReal <;> by_cases hj : j.val < nReal
      · rw [dite_eq_left hi, dite_eq_left hj]
        by_cases heq : i.val = j.val
        · have : i = j := Fin.ext heq; subst this; exact Nat.le_refl _
        · exact List.pairwise_iff_getElem.mp hsort (r + i.val) (r + j.val) (by omega) (by omega) (by omega)
      · rw [dite_eq_left hi, dite_eq_right hj]
        have hle : excs[r + i.val]'(by omega) ≤ excs[excs.length - 1]'(by omega) := by
          by_cases heq : r + i.val = excs.length - 1
          · simp [heq]
          · exact List.pairwise_iff_getElem.mp hsort (r + i.val) (excs.length - 1) (by omega) (by omega) (by omega)
        dsimp only [dummyVal]; omega
      · omega
      · rw [dite_eq_right hi, dite_eq_right hj]; exact Nat.le_refl _
    hmid_le_E := fun i j => by
      have hd : D ≤ excs[i.val]'(by omega) := hgeD _ (List.getElem_mem (by omega))
      have hmid_eq : D + s i = excs[i.val]'(by omega) := by dsimp only [s]; omega
      rw [hmid_eq]; dsimp only [E']
      by_cases hj : j.val < nReal
      · rw [dite_eq_left hj]
        exact List.pairwise_iff_getElem.mp hsort i.val (r + j.val) (by omega) (by omega) (by omega)
      · rw [dite_eq_right hj]
        have hle := List.pairwise_iff_getElem.mp hsort i.val (excs.length - 1) (by omega) (by omega) (by omega)
        dsimp only [dummyVal]; omega
    hE_ge_2D := fun j => by
      dsimp only [E']
      by_cases hj : j.val < nReal
      · rw [dite_eq_left hj]
        exact houter ⟨r + j.val, by omega⟩ (by dsimp only; omega)
      · rw [dite_eq_right hj]; dsimp only [dummyVal]; omega
    hdummy := fun j hj => by
      dsimp only [E']
      rw [dite_eq_right (by omega)]; dsimp only [dummyVal]; omega
    hbudget := hbudget'
  }
  have hfeas : Feasible 3 I.deadlines := I.core_feasible
  -- Show `I.deadlines = (List.replicate (D - r) D ++ excs) ++ List.replicate (n - nReal) dummyVal`.
  have hE'_split : (List.finRange n).map (fun j => E' j) =
      (List.finRange nReal).map (fun j => E ⟨j.val, by omega⟩) ++ List.replicate (n - nReal) dummyVal := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_append, List.length_replicate]; omega
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      dsimp only [E']; simp only [Fin.val_cast]
      by_cases hlt : idx < nReal
      · rw [dite_eq_left hlt, List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_finRange]
        dsimp only [E]; simp only [Fin.val_cast]; rw [dite_eq_left hlt]
      · rw [dite_eq_right hlt, List.getElem_append_right (by simp; omega), List.getElem_replicate]
  have hdl : I.deadlines = (List.replicate (D - r) D ++ excs) ++ List.replicate (n - nReal) dummyVal := by
    unfold CoreInput.deadlines
    dsimp only [I]
    calc List.replicate (D - r) D ++ List.map (fun i => D + s i) (List.finRange r) ++
          List.map (fun j => E' j) (List.finRange n)
        = List.replicate (D - r) D ++ List.map (fun i => D + s i) (List.finRange r) ++
          (List.map (fun j => E ⟨j.val, by omega⟩) (List.finRange nReal) ++
            List.replicate (n - nReal) dummyVal) := by rw [hE'_split]
      _ = (List.replicate (D - r) D ++
            (List.map (fun i => D + s i) (List.finRange r) ++
              List.map (fun j => E ⟨j.val, by omega⟩) (List.finRange nReal))) ++
          List.replicate (n - nReal) dummyVal := by simp only [List.append_assoc]
      _ = (List.replicate (D - r) D ++ excs) ++ List.replicate (n - nReal) dummyVal := by
          exact congrArg (fun xs => (List.replicate (D - r) D ++ xs) ++ List.replicate (n - nReal) dummyVal) hexcs_split.symm
  rw [hdl] at hfeas
  exact feasible_drop_suffix hfeas

/-- Positive-`r` case by strong induction on `excs.length` (peeling while `2 * k ≥ 9 * r`). -/
private theorem outer_pressure_pos_r {D r : Nat} (hr : 0 < r) (hDr : 7 * r ≤ D) :
    ∀ (k : Nat) (excs : List Nat), excs.length = k →
      Sorted excs →
      (∀ d ∈ excs, D ≤ d) →
      (∀ i : Fin excs.length, r ≤ i.val → 2 * D ≤ excs[i]) →
      density (List.replicate (D - r) D ++ excs) ≤ 1 →
      Feasible 3 (List.replicate (D - r) D ++ excs) := by
  intro k
  induction k with
  | zero =>
    intro excs hk _ _ _ _
    have hnil : excs = [] := List.eq_nil_of_length_eq_zero hk
    subst hnil
    rw [List.append_nil]
    apply feasible_three_rounds (D := D) (by omega)
    · simp only [List.length_replicate]; omega
    · intro d hd
      rw [List.mem_replicate] at hd; omega
  | succ k' ih =>
    intro excs hk hsort hgeD houter hden
    by_cases hle_r : excs.length ≤ r
    · apply feasible_three_rounds (D := D) (by omega)
      · simp only [List.length_append, List.length_replicate]; omega
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with h1 | h2
        · rw [List.mem_replicate] at h1; omega
        · exact hgeD d h2
    · by_cases hlt_9r : 2 * excs.length < 9 * r
      · exact outer_pressure_reduced hr hDr hsort hgeD houter hden (by omega) hlt_9r
      · -- Peel the last exception using `peel_bound` + `feasible_append_three_consecutive`!
        have hpos : AllPos excs := fun d hd => by have := hgeD d hd; omega
        have hpeel := peel_bound hr hDr hsort hpos hden (by omega)
        have hne : excs ≠ [] := by intro h; rw [h] at hk; simp at hk
        let pref := excs.take k'
        let last := excs.getLast hne
        have hexcs_eq : excs = pref ++ [last] := by
          apply List.ext_getElem
          · simp only [pref, List.length_append, List.length_take, List.length_singleton]; omega
          · intro idx h1 h2
            by_cases hlt : idx < k'
            · rw [List.getElem_append_left (by simp [pref]; omega)]
              simp [pref]
            · rw [List.getElem_append_right (by simp [pref]; omega)]
              have hidx : idx = k' := by omega
              simp only [List.getElem_singleton, last, List.getLast_eq_getElem hne]
              congr 1; omega
        have hpref_len : pref.length = k' := by simp [pref, hk]
        have hpref_sort : Sorted pref := by
          rw [hexcs_eq] at hsort
          exact (List.pairwise_append.mp hsort).1
        have hpref_geD : ∀ d ∈ pref, D ≤ d := fun d hd => hgeD d (List.mem_of_mem_take hd)
        have hpref_outer : ∀ i : Fin pref.length, r ≤ i.val → 2 * D ≤ pref[i] := by
          intro i hi
          have h1 := houter ⟨i.val, by omega⟩ hi
          have heq : pref[i] = excs[i.val]'(by omega) := by
            change (excs.take k')[i.val] = _; exact List.getElem_take
          rw [heq]; exact h1
        have hpref_den : density (List.replicate (D - r) D ++ pref) ≤ 1 := by
          rw [hexcs_eq, ← List.append_assoc, density_append] at hden
          have hnn : 0 ≤ density [last] := by
            rw [density_cons, density_nil, Rat.add_zero]
            have hlast_pos : 0 < last := hpos last (List.getLast_mem hne)
            exact rat_div_nonneg (by decide) (rat_natCast_pos hlast_pos)
          have h1 := (Rat.add_le_add_left (c := density (List.replicate (D - r) D ++ pref))).mpr hnn
          rw [Rat.add_zero] at h1
          exact Rat.le_trans h1 hden
        have hsub := ih pref hpref_len hpref_sort hpref_geD hpref_outer hpref_den
        rw [hexcs_eq, ← List.append_assoc]
        apply feasible_append_three_consecutive _ hsub
        simp only [List.length_append, List.length_replicate, hpref_len]
        dsimp only [last] at hpeel ⊢
        omega

/-- **Theorem 1 (`outer_pressure.md`)**:
Let `D ≥ 7 * r`. Suppose `excs` is a sorted list of deadlines all `≥ D`, with at most `r`
elements strictly below `2 * D`, and total density `density (replicate (D - r) D ++ excs) ≤ 1`.
Then `List.replicate (D - r) D ++ excs` is 3-visit feasible. -/
theorem outer_pressure {D r : Nat} {excs : List Nat}
    (hD : 0 < D) (hDr : 7 * r ≤ D)
    (hsort : Sorted excs)
    (hgeD : ∀ d ∈ excs, D ≤ d)
    (houter : ∀ i : Fin excs.length, r ≤ i.val → 2 * D ≤ excs[i])
    (hden : density (List.replicate (D - r) D ++ excs) ≤ 1) :
    Feasible 3 (List.replicate (D - r) D ++ excs) := by
  by_cases hr : r = 0
  · subst hr
    -- `0 < D`, `r = 0`: `density (replicate D D) = 1`, so `excs = []`!
    have hnil : excs = [] := by
      cases excs with
      | nil => rfl
      | cons a as =>
        exfalso
        rw [Nat.sub_zero, density_append, density_replicate, density_cons] at hden
        have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
        have hrep1 : (D : Rat) * ((1 : Rat) / (D : Rat)) = 1 := by
          rw [rat_mul_div_assoc, Rat.mul_one, rat_div_eq_of_eq_mul (rat_ne_zero_of_pos hD_pos) (by rw [Rat.one_mul])]
        have ha_pos : 0 < a := by have := hgeD a (by simp); omega
        have h1a : (0 : Rat) < (1 : Rat) / (a : Rat) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos ha_pos)
        have has_nn : 0 ≤ density as := density_nonneg as
        have hpos : (0 : Rat) < (1 : Rat) / (a : Rat) + density as :=
          rat_add_pos_of_pos_of_nonneg h1a has_nn
        rw [hrep1] at hden
        have h1lt : (1 : Rat) < 1 + ((1 : Rat) / (a : Rat) + density as) := by
          have := (Rat.add_lt_add_left (c := (1 : Rat))).mpr hpos
          rwa [Rat.add_zero] at this
        exact (Rat.not_le.mpr h1lt) hden
    subst hnil
    rw [Nat.sub_zero, List.append_nil]
    apply feasible_three_rounds (D := D) hD
    · simp only [List.length_replicate]; omega
    · intro d hd; rw [List.mem_replicate] at hd; omega
  · exact outer_pressure_pos_r (by omega) hDr excs.length excs rfl hsort hgeD houter hden

end Pinwheel.ThreeVisits.OuterPressure
