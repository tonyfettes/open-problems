import Pinwheel.ThreeVisits.ShiftedGuards.Defs

namespace Pinwheel.ThreeVisits.ShiftedGuards

/-!
# Large-`a` calendar (`a ≥ 2t`, `shifted_guards.md`, lines 98–103)

When `2 * I.t ≤ I.a`:
- `I.t` common tasks retire on days `1 .. 3t` in consecutive triples.
- The remaining `I.D - I.a - I.t` common tasks and the first `I.a - 2 * I.t` early tasks use
  columns `3t + 1 .. D` of width `D`.
- The last `3t` early tasks use `[D + j + 1, 2D + j + 1, 3D + q + j + 1]` for `0 ≤ j < 3t`.
- The `q` late tasks use `[3D + j + 1]` for `0 ≤ j < q`.
-/

private def colOwner (I : ReducedInput) (col : Nat)
    (hlo : 3 * I.t < col) (hhi : col ≤ I.D) : ReducedTask I.D I.a I.t I.q :=
  have h4a := I.h4a_le_D
  if hc : col ≤ I.D - I.a + 2 * I.t then
    .common ⟨col - 2 * I.t - 1, by omega⟩
  else
    .early ⟨col - (I.D - I.a + 2 * I.t) - 1, by omega⟩

private theorem col_owner_common (I : ReducedInput)
    (i : Fin (I.D - I.a)) (hi : I.t ≤ i.val)
    (hlo : 3 * I.t < 3 * I.t + (i.val - I.t) + 1)
    (hhi : 3 * I.t + (i.val - I.t) + 1 ≤ I.D) :
    colOwner I (3 * I.t + (i.val - I.t) + 1) hlo hhi = .common i := by
  have h4a := I.h4a_le_D
  have hi_lt := i.isLt
  have hc : 3 * I.t + (i.val - I.t) + 1 ≤ I.D - I.a + 2 * I.t := by omega
  unfold colOwner
  simp only [hc, ↓reduceDIte]
  congr 1
  exact Fin.ext (by dsimp only; omega)

private theorem col_owner_early (I : ReducedInput)
    (k : Fin (I.a + I.t))
    (hlo : 3 * I.t < (I.D - I.a + 2 * I.t) + k.val + 1)
    (hhi : (I.D - I.a + 2 * I.t) + k.val + 1 ≤ I.D) :
    colOwner I ((I.D - I.a + 2 * I.t) + k.val + 1) hlo hhi = .early k := by
  have h4a := I.h4a_le_D
  have hc : ¬ ((I.D - I.a + 2 * I.t) + k.val + 1 ≤ I.D - I.a + 2 * I.t) := by omega
  unfold colOwner
  simp only [hc, ↓reduceDIte]
  congr 1
  exact Fin.ext (by dsimp only; omega)

private def largeAVisits (I : ReducedInput) : ReducedTask I.D I.a I.t I.q → List Nat
  | .common i =>
    if i.val < I.t then
      [3 * i.val + 1, 3 * i.val + 2, 3 * i.val + 3]
    else
      let col := 3 * I.t + (i.val - I.t) + 1
      [col, I.D + col, 2 * I.D + col]
  | .early k =>
    if k.val < I.a - 2 * I.t then
      let col := (I.D - I.a + 2 * I.t) + k.val + 1
      [col, I.D + col, 2 * I.D + col]
    else
      let j := k.val - (I.a - 2 * I.t)
      [I.D + j + 1, 2 * I.D + j + 1, 3 * I.D + I.q + j + 1]
  | .late j =>
    [3 * I.D + j.val + 1]

private def largeAOwner (I : ReducedInput) (h : 2 * I.t ≤ I.a) (day : Nat) :
    ReducedTask I.D I.a I.t I.q :=
  have h4a := I.h4a_le_D
  have ha := I.ha_pos
  have ht := I.ht_pos
  if h1 : 1 ≤ day ∧ day ≤ 3 * I.t then
    .common ⟨(day - 1) / 3, by omega⟩
  else if h2 : 3 * I.t < day ∧ day ≤ I.D then
    colOwner I day h2.1 h2.2
  else if h3 : I.D < day ∧ day ≤ I.D + 3 * I.t then
    .early ⟨(I.a - 2 * I.t) + (day - I.D - 1), by omega⟩
  else if h4 : I.D + 3 * I.t < day ∧ day ≤ 2 * I.D then
    colOwner I (day - I.D) (by omega) (by omega)
  else if h5 : 2 * I.D < day ∧ day ≤ 2 * I.D + 3 * I.t then
    .early ⟨(I.a - 2 * I.t) + (day - 2 * I.D - 1), by omega⟩
  else if h6 : 2 * I.D + 3 * I.t < day ∧ day ≤ 3 * I.D then
    colOwner I (day - 2 * I.D) (by omega) (by omega)
  else if h7 : 3 * I.D < day ∧ day ≤ 3 * I.D + I.q then
    .late ⟨day - 3 * I.D - 1, by omega⟩
  else if h8 : 3 * I.D + I.q < day ∧ day ≤ 3 * I.D + I.q + 3 * I.t then
    .early ⟨(I.a - 2 * I.t) + (day - 3 * I.D - I.q - 1), by omega⟩
  else
    .common ⟨0, by omega⟩

private theorem large_a_owner_le_3t (I : ReducedInput) (h : 2 * I.t ≤ I.a) {day : Nat}
    (h1 : 1 ≤ day ∧ day ≤ 3 * I.t) :
    largeAOwner I h day = .common ⟨(day - 1) / 3, by have := I.h4a_le_D; omega⟩ := by
  unfold largeAOwner
  simp only [h1, and_self, ↓reduceDIte]

private theorem large_a_owner_row1_col (I : ReducedInput) (h : 2 * I.t ≤ I.a) {day : Nat}
    (h2 : 3 * I.t < day ∧ day ≤ I.D) :
    largeAOwner I h day = colOwner I day h2.1 h2.2 := by
  have h1 : ¬ (1 ≤ day ∧ day ≤ 3 * I.t) := by omega
  unfold largeAOwner
  simp only [h1, h2, and_self, ↓reduceDIte]

private theorem large_a_owner_row1_shift (I : ReducedInput) (h : 2 * I.t ≤ I.a) {day : Nat}
    (h3 : I.D < day ∧ day ≤ I.D + 3 * I.t) :
    largeAOwner I h day =
      .early ⟨(I.a - 2 * I.t) + (day - I.D - 1), by omega⟩ := by
  have h4a := I.h4a_le_D
  have h1 : ¬ (1 ≤ day ∧ day ≤ 3 * I.t) := by omega
  have h2 : ¬ (3 * I.t < day ∧ day ≤ I.D) := by omega
  unfold largeAOwner
  simp only [h1, h2, h3, and_self, ↓reduceDIte]

private theorem large_a_owner_row2_col (I : ReducedInput) (h : 2 * I.t ≤ I.a) {day : Nat}
    (h4 : I.D + 3 * I.t < day ∧ day ≤ 2 * I.D) :
    largeAOwner I h day =
      colOwner I (day - I.D) (by omega) (by omega) := by
  have h4a := I.h4a_le_D
  have h1 : ¬ (1 ≤ day ∧ day ≤ 3 * I.t) := by omega
  have h2 : ¬ (3 * I.t < day ∧ day ≤ I.D) := by omega
  have h3 : ¬ (I.D < day ∧ day ≤ I.D + 3 * I.t) := by omega
  unfold largeAOwner
  simp only [h1, h2, h3, h4, and_self, ↓reduceDIte]

private theorem large_a_owner_row2_shift (I : ReducedInput) (h : 2 * I.t ≤ I.a) {day : Nat}
    (h5 : 2 * I.D < day ∧ day ≤ 2 * I.D + 3 * I.t) :
    largeAOwner I h day =
      .early ⟨(I.a - 2 * I.t) + (day - 2 * I.D - 1), by omega⟩ := by
  have h4a := I.h4a_le_D
  have h1 : ¬ (1 ≤ day ∧ day ≤ 3 * I.t) := by omega
  have h2 : ¬ (3 * I.t < day ∧ day ≤ I.D) := by omega
  have h3 : ¬ (I.D < day ∧ day ≤ I.D + 3 * I.t) := by omega
  have h4 : ¬ (I.D + 3 * I.t < day ∧ day ≤ 2 * I.D) := by omega
  unfold largeAOwner
  simp only [h1, h2, h3, h4, h5, and_self, ↓reduceDIte]

private theorem large_a_owner_row3_col (I : ReducedInput) (h : 2 * I.t ≤ I.a) {day : Nat}
    (h6 : 2 * I.D + 3 * I.t < day ∧ day ≤ 3 * I.D) :
    largeAOwner I h day =
      colOwner I (day - 2 * I.D) (by omega) (by omega) := by
  have h4a := I.h4a_le_D
  have h1 : ¬ (1 ≤ day ∧ day ≤ 3 * I.t) := by omega
  have h2 : ¬ (3 * I.t < day ∧ day ≤ I.D) := by omega
  have h3 : ¬ (I.D < day ∧ day ≤ I.D + 3 * I.t) := by omega
  have h4 : ¬ (I.D + 3 * I.t < day ∧ day ≤ 2 * I.D) := by omega
  have h5 : ¬ (2 * I.D < day ∧ day ≤ 2 * I.D + 3 * I.t) := by omega
  unfold largeAOwner
  simp only [h1, h2, h3, h4, h5, h6, and_self, ↓reduceDIte]

private theorem large_a_owner_late (I : ReducedInput) (h : 2 * I.t ≤ I.a) {day : Nat}
    (h7 : 3 * I.D < day ∧ day ≤ 3 * I.D + I.q) :
    largeAOwner I h day = .late ⟨day - 3 * I.D - 1, by omega⟩ := by
  have h4a := I.h4a_le_D
  have h1 : ¬ (1 ≤ day ∧ day ≤ 3 * I.t) := by omega
  have h2 : ¬ (3 * I.t < day ∧ day ≤ I.D) := by omega
  have h3 : ¬ (I.D < day ∧ day ≤ I.D + 3 * I.t) := by omega
  have h4 : ¬ (I.D + 3 * I.t < day ∧ day ≤ 2 * I.D) := by omega
  have h5 : ¬ (2 * I.D < day ∧ day ≤ 2 * I.D + 3 * I.t) := by omega
  have h6 : ¬ (2 * I.D + 3 * I.t < day ∧ day ≤ 3 * I.D) := by omega
  unfold largeAOwner
  simp only [h1, h2, h3, h4, h5, h6, h7, and_self, ↓reduceDIte]

private theorem large_a_owner_row3_shift (I : ReducedInput) (h : 2 * I.t ≤ I.a) {day : Nat}
    (h8 : 3 * I.D + I.q < day ∧ day ≤ 3 * I.D + I.q + 3 * I.t) :
    largeAOwner I h day =
      .early ⟨(I.a - 2 * I.t) + (day - 3 * I.D - I.q - 1), by omega⟩ := by
  have h4a := I.h4a_le_D
  have h1 : ¬ (1 ≤ day ∧ day ≤ 3 * I.t) := by omega
  have h2 : ¬ (3 * I.t < day ∧ day ≤ I.D) := by omega
  have h3 : ¬ (I.D < day ∧ day ≤ I.D + 3 * I.t) := by omega
  have h4 : ¬ (I.D + 3 * I.t < day ∧ day ≤ 2 * I.D) := by omega
  have h5 : ¬ (2 * I.D < day ∧ day ≤ 2 * I.D + 3 * I.t) := by omega
  have h6 : ¬ (2 * I.D + 3 * I.t < day ∧ day ≤ 3 * I.D) := by omega
  have h7 : ¬ (3 * I.D < day ∧ day ≤ 3 * I.D + I.q) := by omega
  unfold largeAOwner
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, and_self, ↓reduceDIte]

private theorem large_a_owner_mem_common (I : ReducedInput) (h : 2 * I.t ≤ I.a)
    (i : Fin (I.D - I.a)) (day : Nat) (hmem : day ∈ largeAVisits I (.common i)) :
    largeAOwner I h day = .common i := by
  have h4a := I.h4a_le_D
  have hi_lt := i.isLt
  simp only [largeAVisits] at hmem
  by_cases hi : i.val < I.t
  · rw [ite_eq_left hi] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [large_a_owner_le_3t I h (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [large_a_owner_le_3t I h (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [large_a_owner_le_3t I h (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [ite_eq_right hi] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hcol_lo : 3 * I.t < 3 * I.t + (i.val - I.t) + 1 := by omega
    have hcol_hi : 3 * I.t + (i.val - I.t) + 1 ≤ I.D := by omega
    rcases hmem with rfl | rfl | rfl
    · rw [large_a_owner_row1_col I h ⟨hcol_lo, hcol_hi⟩]
      exact col_owner_common I i (by omega) hcol_lo hcol_hi
    · rw [large_a_owner_row2_col I h (by omega)]
      have hsub : I.D + (3 * I.t + (i.val - I.t) + 1) - I.D = 3 * I.t + (i.val - I.t) + 1 := by omega
      simp only [hsub]
      exact col_owner_common I i (by omega) hcol_lo hcol_hi
    · rw [large_a_owner_row3_col I h (by omega)]
      have hsub : 2 * I.D + (3 * I.t + (i.val - I.t) + 1) - 2 * I.D =
          3 * I.t + (i.val - I.t) + 1 := by omega
      simp only [hsub]
      exact col_owner_common I i (by omega) hcol_lo hcol_hi

private theorem large_a_owner_mem_early (I : ReducedInput) (h : 2 * I.t ≤ I.a)
    (k : Fin (I.a + I.t)) (day : Nat) (hmem : day ∈ largeAVisits I (.early k)) :
    largeAOwner I h day = .early k := by
  have h4a := I.h4a_le_D
  have hk_lt := k.isLt
  simp only [largeAVisits] at hmem
  by_cases hk : k.val < I.a - 2 * I.t
  · rw [ite_eq_left hk] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hcol_lo : 3 * I.t < (I.D - I.a + 2 * I.t) + k.val + 1 := by omega
    have hcol_hi : (I.D - I.a + 2 * I.t) + k.val + 1 ≤ I.D := by omega
    rcases hmem with rfl | rfl | rfl
    · rw [large_a_owner_row1_col I h ⟨hcol_lo, hcol_hi⟩]
      exact col_owner_early I k hcol_lo hcol_hi
    · rw [large_a_owner_row2_col I h (by omega)]
      have hsub : I.D + ((I.D - I.a + 2 * I.t) + k.val + 1) - I.D =
          (I.D - I.a + 2 * I.t) + k.val + 1 := by omega
      simp only [hsub]
      exact col_owner_early I k hcol_lo hcol_hi
    · rw [large_a_owner_row3_col I h (by omega)]
      have hsub : 2 * I.D + ((I.D - I.a + 2 * I.t) + k.val + 1) - 2 * I.D =
          (I.D - I.a + 2 * I.t) + k.val + 1 := by omega
      simp only [hsub]
      exact col_owner_early I k hcol_lo hcol_hi
  · rw [ite_eq_right hk] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [large_a_owner_row1_shift I h (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [large_a_owner_row2_shift I h (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [large_a_owner_row3_shift I h (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)

private theorem large_a_owner_mem_late (I : ReducedInput) (h : 2 * I.t ≤ I.a)
    (j : Fin I.q) (day : Nat) (hmem : day ∈ largeAVisits I (.late j)) :
    largeAOwner I h day = .late j := by
  have hj_lt := j.isLt
  simp only [largeAVisits, List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  rw [large_a_owner_late I h (by omega)]
  congr 1; exact Fin.ext (by dsimp only; omega)

private theorem large_a_valid_common (I : ReducedInput) (h : 2 * I.t ≤ I.a)
    (i : Fin (I.D - I.a)) :
    (largeAVisits I (.common i)).length = 3 ∧ ValidVisits I.D (largeAVisits I (.common i)) := by
  have h4a := I.h4a_le_D
  have hD := I.hD_pos
  have hi_lt := i.isLt
  simp only [largeAVisits]
  by_cases hi : i.val < I.t
  · rw [ite_eq_left hi]
    refine ⟨rfl, ?_⟩
    rw [validVisits_three_iff]
    omega
  · rw [ite_eq_right hi]
    refine ⟨rfl, ?_⟩
    rw [validVisits_three_iff]
    omega

private theorem large_a_valid_early (I : ReducedInput) (h : 2 * I.t ≤ I.a)
    (k : Fin (I.a + I.t)) :
    ValidVisits (I.dVal k) (largeAVisits I (.early k)) ∧
    2 ≤ (largeAVisits I (.early k)).length ∧
    (I.dVal k ≤ 2 * I.D → (largeAVisits I (.early k)).length = 3) := by
  have h4a := I.h4a_le_D
  have hD := I.hD_pos
  have hd := I.hd_gt_D k
  have hs := I.hs_suffix k
  have hk_lt := k.isLt
  simp only [largeAVisits]
  by_cases hk : k.val < I.a - 2 * I.t
  · rw [ite_eq_left hk]
    refine ⟨?_, Nat.le_succ 2, fun _ => rfl⟩
    rw [validVisits_three_iff]
    omega
  · rw [ite_eq_right hk]
    refine ⟨?_, Nat.le_succ 2, fun _ => rfl⟩
    rw [validVisits_three_iff]
    omega

private theorem large_a_valid_late (I : ReducedInput) (j : Fin I.q) :
    (largeAVisits I (.late j)).length = 1 ∧
    ValidVisits (3 * I.D + j.val + 1) (largeAVisits I (.late j)) := by
  simp only [largeAVisits]
  refine ⟨rfl, ?_⟩
  simp only [ValidVisits, ValidVisitsFrom, and_true]
  omega

/-- Calendar for `ReducedInput` when `a ≥ 2t` (`shifted_guards.md`, lines 98–103). -/
theorem ReducedInput.calendar_large_a (I : ReducedInput) (h : 2 * I.t ≤ I.a) :
    Nonempty (ReducedCalendar I) :=
  ⟨{
    visits := largeAVisits I
    owner := largeAOwner I h
    owner_mem := fun τ day hmem => by
      cases τ with
      | common i => exact large_a_owner_mem_common I h i day hmem
      | early k => exact large_a_owner_mem_early I h k day hmem
      | late j => exact large_a_owner_mem_late I h j day hmem
    valid_common := large_a_valid_common I h
    valid_early := large_a_valid_early I h
    valid_late := large_a_valid_late I
  }⟩

end Pinwheel.ThreeVisits.ShiftedGuards
