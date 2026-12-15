import Pinwheel.Basic
import Pinwheel.Density
import Pinwheel.Schedule
import Pinwheel.TwoVisits.Calendar
import Pinwheel.TwoVisits.DensityOne
import Pinwheel.ThreeVisits.ExchangeCommon
import Pinwheel.ThreeVisits.SecondVisitExchange

namespace Pinwheel.ThreeVisits

/-! ## Schedule surgery helpers -/

/-- Replace the visit lists of two distinct tasks `i₁ ≠ i₂` with new valid lists `v₁, v₂`
of the same lengths that are pairwise disjoint and use only days previously owned by `i₁` or `i₂`. -/
private def swapTwoTasks {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) {i₁ i₂ : Fin ds.length} (_hne : i₁ ≠ i₂)
    (v₁ v₂ : List Nat)
    (hlen₁ : v₁.length = q i₁) (hlen₂ : v₂.length = q i₂)
    (hval₁ : ValidVisits ds[i₁] v₁) (hval₂ : ValidVisits ds[i₂] v₂)
    (hdisj₁₂ : ∀ t ∈ v₁, t ∉ v₂)
    (hsub₁ : ∀ t ∈ v₁, t ∈ S.visits i₁ ∨ t ∈ S.visits i₂)
    (hsub₂ : ∀ t ∈ v₂, t ∈ S.visits i₁ ∨ t ∈ S.visits i₂) :
    MixedSchedule ds q where
  visits k := if k = i₁ then v₁ else if k = i₂ then v₂ else S.visits k
  length_eq k := by
    by_cases h1 : k = i₁
    · simp [h1, hlen₁]
    · by_cases h2 : k = i₂
      · simp only [h1, ↓reduceIte]; rw [h2]; simp [hlen₂]
      · simp only [h1, h2, ↓reduceIte]; exact S.length_eq k
  valid k := by
    by_cases h1 : k = i₁
    · simp only [h1, ↓reduceIte]; exact hval₁
    · by_cases h2 : k = i₂
      · simp only [h1, ↓reduceIte]; rw [h2]; simp only [↓reduceIte]; exact hval₂
      · simp only [h1, h2, ↓reduceIte]; exact S.valid k
  disjoint a b t ha hb := by
    have hnot_other : ∀ k u, k ≠ i₁ → k ≠ i₂ → u ∈ S.visits k →
        u ∉ v₁ ∧ u ∉ v₂ := by
      intro k u hk1 hk2 hu
      constructor
      · intro hv
        rcases hsub₁ u hv with h | h
        · exact hk1 (S.disjoint k i₁ u hu h)
        · exact hk2 (S.disjoint k i₂ u hu h)
      · intro hv
        rcases hsub₂ u hv with h | h
        · exact hk1 (S.disjoint k i₁ u hu h)
        · exact hk2 (S.disjoint k i₂ u hu h)
    by_cases ha1 : a = i₁ <;> by_cases hb1 : b = i₁
    · rw [ha1, hb1]
    · simp only [ha1, hb1, ↓reduceIte] at ha hb
      by_cases hb2 : b = i₂
      · simp only [hb2, ↓reduceIte] at hb
        exact absurd hb (hdisj₁₂ t ha)
      · simp only [hb2, ↓reduceIte] at hb
        exact absurd ha (hnot_other b t hb1 hb2 hb).1
    · simp only [ha1, hb1, ↓reduceIte] at ha hb
      by_cases ha2 : a = i₂
      · simp only [ha2, ↓reduceIte] at ha
        exact absurd ha (hdisj₁₂ t hb)
      · simp only [ha2, ↓reduceIte] at ha
        exact absurd hb (hnot_other a t ha1 ha2 ha).1
    · simp only [ha1, hb1, ↓reduceIte] at ha hb
      by_cases ha2 : a = i₂ <;> by_cases hb2 : b = i₂
      · rw [ha2, hb2]
      · simp only [ha2, hb2, ↓reduceIte] at ha hb
        exact absurd ha (hnot_other b t hb1 hb2 hb).2
      · simp only [ha2, hb2, ↓reduceIte] at ha hb
        exact absurd hb (hnot_other a t ha1 ha2 ha).2
      · simp only [ha2, hb2, ↓reduceIte] at ha hb
        exact S.disjoint a b t ha hb

/-- If `swapTwoTasks` preserves the union of days of `i₁` and `i₂`, it preserves compactness. -/
private theorem swapTwoTasks_isCompact {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (hcomp : S.IsCompact)
    {i₁ i₂ : Fin ds.length} (hne : i₁ ≠ i₂)
    (v₁ v₂ : List Nat)
    (hlen₁ : v₁.length = q i₁) (hlen₂ : v₂.length = q i₂)
    (hval₁ : ValidVisits ds[i₁] v₁) (hval₂ : ValidVisits ds[i₂] v₂)
    (hdisj₁₂ : ∀ t ∈ v₁, t ∉ v₂)
    (hsub₁ : ∀ t ∈ v₁, t ∈ S.visits i₁ ∨ t ∈ S.visits i₂)
    (hsub₂ : ∀ t ∈ v₂, t ∈ S.visits i₁ ∨ t ∈ S.visits i₂)
    (hcov : ∀ t, t ∈ S.visits i₁ ∨ t ∈ S.visits i₂ → t ∈ v₁ ∨ t ∈ v₂) :
    (swapTwoTasks S hne v₁ v₂ hlen₁ hlen₂ hval₁ hval₂ hdisj₁₂ hsub₁ hsub₂).IsCompact := by
  let S' := swapTwoTasks S hne v₁ v₂ hlen₁ hlen₂ hval₁ hval₂ hdisj₁₂ hsub₁ hsub₂
  have hused_iff : ∀ u, S'.UsedDay u ↔ S.UsedDay u := by
    intro u
    constructor
    · rintro ⟨k, hk⟩
      dsimp only [S', swapTwoTasks] at hk
      by_cases hk1 : k = i₁
      · simp only [hk1, ↓reduceIte] at hk
        rcases hsub₁ u hk with h | h
        · exact ⟨i₁, h⟩
        · exact ⟨i₂, h⟩
      · by_cases hk2 : k = i₂
        · simp only [hk1, ↓reduceIte] at hk; rw [hk2] at hk; simp only [↓reduceIte] at hk
          rcases hsub₂ u hk with h | h
          · exact ⟨i₁, h⟩
          · exact ⟨i₂, h⟩
        · simp only [hk1, hk2, ↓reduceIte] at hk
          exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      by_cases hk1 : k = i₁
      · rw [hk1] at hk
        rcases hcov u (Or.inl hk) with h | h
        · exact ⟨i₁, by simp [S', swapTwoTasks, h]⟩
        · exact ⟨i₂, by simp [S', swapTwoTasks, hne.symm, h]⟩
      · by_cases hk2 : k = i₂
        · rw [hk2] at hk
          rcases hcov u (Or.inr hk) with h | h
          · exact ⟨i₁, by simp [S', swapTwoTasks, h]⟩
          · exact ⟨i₂, by simp [S', swapTwoTasks, hne.symm, h]⟩
        · exact ⟨k, by simp [S', swapTwoTasks, hk1, hk2, hk]⟩
  intro t ht g hgpos hgt
  exact (hused_iff g).mpr (hcomp t ((hused_iff t).mp ht) g hgpos hgt)

/-- Sort three distinct positive numbers `a, b, c` into a valid 3-visit list when all are `≤ d`. -/
private def sortThree (a b c : Nat) : List Nat :=
  insertSorted a (insertSorted b [c])

private theorem sortThree_length (a b c : Nat) : (sortThree a b c).length = 3 := by
  simp [sortThree, insertSorted_length]

private theorem sortThree_mem {a b c t : Nat} :
    t ∈ sortThree a b c ↔ t = a ∨ t = b ∨ t = c := by
  simp [sortThree, insertSorted_mem]

private theorem validVisits_sortThree {d a b c : Nat}
    (ha : 0 < a ∧ a ≤ d) (hb : 0 < b ∧ b ≤ d) (hc : 0 < c ∧ c ≤ d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ValidVisits d (sortThree a b c) := by
  by_cases hbc' : b ≤ c <;> by_cases hab' : a ≤ b <;> by_cases hac' : a ≤ c <;>
    simp only [sortThree, insertSorted, hbc', hab', hac', ↓reduceIte,
      ValidVisits, ValidVisitsFrom] <;>
    (repeat' constructor) <;> first | trivial | omega

/-- Append day `T` as the third visit of `X` when `S` is compact on `[1, T - 1]` and `T ≤ y + L`. -/
private def completeAtT {ds : List Nat} {q : Fin ds.length → Nat}
    {X : Fin ds.length} (hqX : q X = 3)
    (S : MixedSchedule ds (fun i => if i = X then 2 else q i))
    (hcomp : S.IsCompact)
    {x y : Nat} (hX_vis : S.visits X = [x, y])
    (hT_le : Pinwheel.TwoVisits.totalQuota q ≤ y + ds[X]) :
    MixedSchedule ds q := by
  let T := Pinwheel.TwoVisits.totalQuota q
  let q' : Fin ds.length → Nat := fun i => if i = X then 2 else q i
  have hT_part : Pinwheel.TwoVisits.totalQuota q' + 1 = T := by
    have h := totalQuota_dec q X (by omega)
    have hq'_eq : q' = (fun i => if i = X then q X - 1 else q i) := by
      funext i; dsimp only [q']; split <;> omega
    rwa [hq'_eq]
  have hS_bound : ∀ i t, t ∈ S.visits i → t ≤ T - 1 := by
    intro i t ht
    have h1 := Pinwheel.TwoVisits.compact_visit_le_totalQuota S hcomp i t ht
    change t ≤ Pinwheel.TwoVisits.totalQuota q' at h1
    omega
  exact {
    visits := fun i => if i = X then [x, y, T] else S.visits i
    length_eq := fun i => by
      by_cases hi : i = X
      · simp [hi, hqX]
      · simp only [hi, ↓reduceIte]; rw [S.length_eq i]; simp [hi]
    valid := fun i => by
      by_cases hi : i = X
      · simp only [hi, ↓reduceIte, validVisits_three_iff]
        have hv := S.valid X
        rw [hX_vis, validVisits_two_iff] at hv
        have hy_le : y ≤ T - 1 := hS_bound X y (by rw [hX_vis]; simp)
        omega
      · simp only [hi, ↓reduceIte]; exact S.valid i
    disjoint := fun i j t hi hj => by
      by_cases hiX : i = X <;> by_cases hjX : j = X
      · rw [hiX, hjX]
      · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with ht | ht | ht
        · rw [hiX]; exact S.disjoint X j t (ht ▸ by rw [hX_vis]; simp) hj
        · rw [hiX]; exact S.disjoint X j t (ht ▸ by rw [hX_vis]; simp) hj
        · have := hS_bound j t hj; omega
      · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hj with ht | ht | ht
        · rw [hjX]; exact S.disjoint i X t hi (ht ▸ by rw [hX_vis]; simp)
        · rw [hjX]; exact S.disjoint i X t hi (ht ▸ by rw [hX_vis]; simp)
        · have := hS_bound i t hi; omega
      · simp only [hiX, hjX, ↓reduceIte] at hi hj
        exact S.disjoint i j t hi hj
  }

/-! ## Unconditional Last-Visit Exchange Theorem (`T ≤ 2L + 1`) -/

/-- **Last-Visit (Third-Visit) Exchange Theorem (`3-Visits/notes/anchors/last_visit_exchange.md`, Section 2)**:
Given tasks with demands `q i ≤ 3` and a task `X` with `q X = 3` and deadline `L = ds[X]`,
if a partial schedule missing only the third visit of `X` exists and `T ≤ 2 * L + 1`
(where `T = totalQuota q`), then a full schedule exists. No density assumption is needed. -/
theorem last_visit_exchange {ds : List Nat} {q : Fin ds.length → Nat}
    (hq_le : ∀ i, q i ≤ 3) (X : Fin ds.length) (hqX : q X = 3)
    (hbound : Pinwheel.TwoVisits.totalQuota q ≤ 2 * ds[X] + 1)
    (hpart : MixedFeasible ds (fun i => if i = X then 2 else q i)) :
    MixedFeasible ds q := by
  let T := Pinwheel.TwoVisits.totalQuota q
  let L := ds[X]
  let q' : Fin ds.length → Nat := fun i => if i = X then 2 else q i
  have hT_part : Pinwheel.TwoVisits.totalQuota q' + 1 = T := by
    have h := totalQuota_dec q X (by omega)
    have hq'_eq : q' = (fun i => if i = X then q X - 1 else q i) := by
      funext i; dsimp only [q']; split <;> omega
    rwa [hq'_eq]
  -- Induct on `fuel = 2 * L + 1 - y` while maintaining `S.IsCompact`!
  suffices ∀ (fuel : Nat) (S : MixedSchedule ds q'), S.IsCompact →
      (∃ x y, S.visits X = [x, y] ∧ 2 * L + 1 - y ≤ fuel) →
      MixedFeasible ds q by
    rcases hpart with ⟨S₀⟩
    rcases exists_compact_schedule S₀ with ⟨S, hcomp⟩
    have hlen : (S.visits X).length = 2 := by rw [S.length_eq X]; simp
    match hvis : S.visits X with
    | [x, y] => exact this (2 * L + 1 - y) S hcomp ⟨x, y, hvis, Nat.le_refl _⟩
    | [] | [_] | _ :: _ :: _ :: _ => rw [hvis] at hlen; simp at hlen
  intro fuel
  induction fuel with
  | zero =>
    intro S _ ⟨x, y, hX_vis, hfuel⟩
    have hv := S.valid X
    rw [hX_vis, validVisits_two_iff] at hv
    omega
  | succ fuel ih =>
    intro S hcomp ⟨x, y, hX_vis, hfuel⟩
    have hX_valid : 0 < x ∧ x ≤ L ∧ x < y ∧ y ≤ x + L := by
      have hv := S.valid X
      rw [hX_vis, validVisits_two_iff] at hv
      exact hv
    have hS_bound : ∀ i t, t ∈ S.visits i → t ≤ T - 1 := by
      intro i t ht
      have h1 := Pinwheel.TwoVisits.compact_visit_le_totalQuota S hcomp i t ht
      change t ≤ Pinwheel.TwoVisits.totalQuota q' at h1
      omega
    -- Step 1: If `T ≤ y + L`, append `T` to `X` and finish!
    by_cases hdone : T ≤ y + L
    · exact ⟨completeAtT hqX S hcomp hX_vis hdone⟩
    -- Otherwise `y + L < T ≤ 2 * L + 1`, so `y ≤ L`.
    have hy_le_L : y ≤ L := by omega
    have hT_ge3 : 3 ≤ T := by omega
    -- Step 2: Check if there is a terminal date `t` in `(y, y + L]`.
    by_cases hterm_mid : ∃ t, y < t ∧ t ≤ y + L ∧ IsTerminal S t
    · rcases hterm_mid with ⟨t, hyt, htyL, H, hH_last⟩
      have hH_ne : S.visits H ≠ [] := (getLast?_eq_some_iff_last.mp hH_last).1
      have hH_getLast : (S.visits H).getLast hH_ne = t := (getLast?_eq_some_iff_last.mp hH_last).2
      have hH_mem : t ∈ S.visits H := hH_getLast ▸ List.getLast_mem hH_ne
      have hH_ne_X : H ≠ X := by
        intro heq; rw [heq, hX_vis] at hH_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH_mem; omega
      have hx_not_H : x ∉ S.visits H := fun hm =>
        hH_ne_X (S.disjoint H X x hm (by rw [hX_vis]; simp))
      have hmem_H : ∀ u ∈ moveLastEarlier (S.visits H) x,
          u = x ∨ (u ∈ S.visits H ∧ u < t) := by
        intro u hu
        rw [moveLastEarlier_mem] at hu
        rcases hu with rfl | hu
        · exact Or.inl rfl
        · right
          have hsub : u ∈ S.visits H := List.mem_of_mem_take (by rwa [← List.dropLast_eq_take])
          have hlt : u < t := by
            have hpw := validVisitsFrom_pairwise_lt (S.valid H)
            rcases List.getElem_of_mem hu with ⟨idx, hidx, rfl⟩
            rw [List.getElem_dropLast]
            rw [List.length_dropLast] at hidx
            rw [← hH_getLast, List.getLast_eq_getElem hH_ne]
            exact List.pairwise_iff_getElem.mp hpw idx ((S.visits H).length - 1)
              (by omega) (by omega) (by omega)
          exact ⟨hsub, hlt⟩
      -- Swap `X := [y, t]` and `H := moveLastEarlier (S.visits H) x`!
      have hX_ne_H : X ≠ H := hH_ne_X.symm
      have hlen_X : ([y, t] : List Nat).length = q' X := by simp [q']
      have hlen_H : (moveLastEarlier (S.visits H) x).length = q' H := by
        rw [moveLastEarlier_length hH_ne, S.length_eq H]
      have hval_X : ValidVisits ds[X] [y, t] := by rw [validVisits_two_iff]; omega
      have hval_H : ValidVisits ds[H] (moveLastEarlier (S.visits H) x) :=
        validVisits_moveLastEarlier hH_ne (S.valid H) hX_valid.1 hx_not_H (by omega)
      have hdisj : ∀ u ∈ ([y, t] : List Nat), u ∉ moveLastEarlier (S.visits H) x := by
        intro u hu hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hmem_H u hm with rfl | ⟨huH, hult⟩
        · rcases hu with h1 | h1 <;> omega
        · rcases hu with huy | hut
          · exact hH_ne_X (S.disjoint H X y (huy ▸ huH) (by rw [hX_vis]; simp))
          · omega
      have hsub1 : ∀ u ∈ ([y, t] : List Nat), u ∈ S.visits X ∨ u ∈ S.visits H := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · left; rw [hX_vis]; simp
        · right; exact hH_mem
      have hsub2 : ∀ u ∈ moveLastEarlier (S.visits H) x, u ∈ S.visits X ∨ u ∈ S.visits H := by
        intro u hu
        rcases hmem_H u hu with rfl | ⟨huH, _⟩
        · left; rw [hX_vis]; simp
        · right; exact huH
      have hcov : ∀ u, u ∈ S.visits X ∨ u ∈ S.visits H →
          u ∈ ([y, t] : List Nat) ∨ u ∈ moveLastEarlier (S.visits H) x := by
        intro u hu
        rcases hu with huX | huH
        · rw [hX_vis] at huX
          simp only [List.mem_cons, List.not_mem_nil, or_false] at huX
          rcases huX with rfl | rfl
          · right; rw [moveLastEarlier_mem]; exact Or.inl rfl
          · left; simp
        · by_cases hut : u = t
          · left; simp [hut]
          · right; rw [moveLastEarlier_mem]; right
            rcases List.getElem_of_mem huH with ⟨idx, hidx, rfl⟩
            have hne_last : idx ≠ (S.visits H).length - 1 := by
              intro heq
              have hgl := List.getLast_eq_getElem hH_ne
              rw [← hH_getLast, hgl] at hut
              exact hut (by congr 1)
            have hidx' : idx < (S.visits H).dropLast.length := by
              rw [List.length_dropLast]; omega
            have hget : (S.visits H).dropLast[idx]'hidx' = (S.visits H)[idx]'hidx :=
              List.getElem_dropLast hidx'
            rw [← hget]
            exact List.getElem_mem hidx'
      let S' := swapTwoTasks S hX_ne_H [y, t] (moveLastEarlier (S.visits H) x)
        hlen_X hlen_H hval_X hval_H hdisj hsub1 hsub2
      have hcomp' : S'.IsCompact :=
        swapTwoTasks_isCompact S hcomp hX_ne_H _ _ hlen_X hlen_H hval_X hval_H hdisj hsub1 hsub2 hcov
      exact ih S' hcomp' ⟨y, t, by simp [S', swapTwoTasks], by omega⟩
    -- Step 3: No terminal date in `(y, y + L]`.
    -- Since `T - 1` is terminal and `y + L < T`, we must have `y + L < T - 1`, hence `y < L` and `T = 2L + 1`!
    have hT1_term : IsTerminal S (T - 1) := by
      have := last_day_isTerminal S hcomp (by omega)
      have heq : Pinwheel.TwoVisits.totalQuota q' = T - 1 := by omega
      rwa [heq] at this
    have hyL_lt_T1 : y + L < T - 1 := by
      apply Classical.byContradiction
      intro hle
      have heq : T - 1 = y + L := by omega
      exact hterm_mid ⟨T - 1, by omega, by omega, hT1_term⟩
    have hy_lt_L : y < L := by omega
    -- Step 4: Check if two distinct dates `s < t` in `(y, L]` belong to the same task `B`.
    by_cases hdup : ∃ s t, y < s ∧ s < t ∧ t ≤ L ∧
        ∃ B : Fin ds.length, s ∈ S.visits B ∧ t ∈ S.visits B
    · rcases hdup with ⟨s, t, hys, hst, htL, B, hsB, htB⟩
      have hB_ne_X : B ≠ X := by
        intro heq; rw [heq, hX_vis] at hsB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsB; omega
      have hB_ne : S.visits B ≠ [] := List.ne_nil_of_mem hsB
      let z := (S.visits B).getLast hB_ne
      have hz_mem : z ∈ S.visits B := List.getLast_mem hB_ne
      have hz_term : IsTerminal S z := ⟨B, List.getLast?_eq_some_getLast hB_ne⟩
      have ht_le_z : t ≤ z := le_of_mem_of_getLast? (S.valid B) (List.getLast?_eq_some_getLast hB_ne) t htB
      have hz_gt_yL : y + L < z := by
        apply Classical.byContradiction
        intro hle
        exact hterm_mid ⟨z, by omega, by omega, hz_term⟩
      have hB_len_le : (S.visits B).length ≤ 3 := by
        rw [S.length_eq B]; simp [q', hB_ne_X, hq_le B]
      have hB_vis : S.visits B = [s, t, z] := by
        have hpw := validVisitsFrom_pairwise_lt (S.valid B)
        match hvs : S.visits B with
        | [a₁, a₂, a₃] =>
          rw [hvs] at hpw hsB htB hz_mem
          have hlt12 : a₁ < a₂ := (List.pairwise_cons.mp hpw).1 a₂ (by simp)
          have hlt23 : a₂ < a₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 a₃ (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsB htB hz_mem
          have h1 : a₁ = s := by omega
          have h2 : a₂ = t := by omega
          have h3 : a₃ = z := by omega
          rw [h1, h2, h3]
        | [] => rw [hvs] at hsB; cases hsB
        | [_] => rw [hvs] at hsB htB; simp at hsB htB; omega
        | [_, _] => rw [hvs] at hsB htB hz_mem; simp at hsB htB hz_mem; omega
        | _ :: _ :: _ :: _ :: _ => rw [hvs] at hB_len_le; simp at hB_len_le
      have hB_valid : 0 < s ∧ s ≤ ds[B] ∧ s < t ∧ t ≤ s + ds[B] ∧ t < z ∧ z ≤ t + ds[B] := by
        have hv := S.valid B; rw [hB_vis, validVisits_three_iff] at hv; exact hv
      have hB_q' : q' B = 3 := by
        have hlen := S.length_eq B; rw [hB_vis] at hlen; exact hlen.symm
      have hX_ne_B : X ≠ B := hB_ne_X.symm
      by_cases hdB : L ≤ ds[B]
      · -- `ds[B] ≥ L`: give `X := [y, s]` and `B := [x, t, z]`.
        let S' := swapTwoTasks S hX_ne_B [y, s] [x, t, z]
          (by simp [q']) (by simp [hB_q'])
          (by rw [validVisits_two_iff]; omega)
          (by rw [validVisits_three_iff]; omega)
          (by intro u hu hm; simp at hu hm; omega)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl
              · left; rw [hX_vis]; simp
              · right; rw [hB_vis]; simp)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl
              · left; rw [hX_vis]; simp
              · right; rw [hB_vis]; simp
              · right; rw [hB_vis]; simp)
        have hcomp' : S'.IsCompact := swapTwoTasks_isCompact S hcomp hX_ne_B [y, s] [x, t, z]
          (by simp [q']) (by simp [hB_q'])
          (by rw [validVisits_two_iff]; omega)
          (by rw [validVisits_three_iff]; omega)
          (by intro u hu hm; simp at hu hm; omega)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl
              · left; rw [hX_vis]; simp
              · right; rw [hB_vis]; simp)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl
              · left; rw [hX_vis]; simp
              · right; rw [hB_vis]; simp
              · right; rw [hB_vis]; simp)
          (by intro u hu; rw [hX_vis, hB_vis] at hu; simp at hu ⊢; omega)
        exact ih S' hcomp' ⟨y, s, by simp [S', swapTwoTasks], by omega⟩
      · -- `ds[B] < L`: give `X := [t, z]` and `B := [x, y, s]`.
        let S' := swapTwoTasks S hX_ne_B [t, z] [x, y, s]
          (by simp [q']) (by simp [hB_q'])
          (by rw [validVisits_two_iff]; omega)
          (by rw [validVisits_three_iff]; omega)
          (by intro u hu hm; simp at hu hm; omega)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl
              · right; rw [hB_vis]; simp
              · right; rw [hB_vis]; simp)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl
              · left; rw [hX_vis]; simp
              · left; rw [hX_vis]; simp
              · right; rw [hB_vis]; simp)
        have hcomp' : S'.IsCompact := swapTwoTasks_isCompact S hcomp hX_ne_B [t, z] [x, y, s]
          (by simp [q']) (by simp [hB_q'])
          (by rw [validVisits_two_iff]; omega)
          (by rw [validVisits_three_iff]; omega)
          (by intro u hu hm; simp at hu hm; omega)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl
              · right; rw [hB_vis]; simp
              · right; rw [hB_vis]; simp)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl
              · left; rw [hX_vis]; simp
              · left; rw [hX_vis]; simp
              · right; rw [hB_vis]; simp)
          (by intro u hu; rw [hX_vis, hB_vis] at hu; simp at hu ⊢; omega)
        exact ih S' hcomp' ⟨t, z, by simp [S', swapTwoTasks], by omega⟩
    -- Step 5: All `L - y` labels in `(y, L]` are pairwise distinct!
    -- Therefore their terminal dates in `(y + L, 2L]` are `L - y` distinct dates in a set of size `L - y`:
    -- EVERY date in `(y + L, 2L]` is a terminal date of some task in `(y, L]`!
    have hall_tail_terminal : ∀ w, y + L < w → w ≤ 2 * L → IsTerminal S w := by
      -- Map `idx : Fin (L - y)` to the terminal date of `owner (y + 1 + idx)` in `[y + L + 1, 2L]`.
      let m := L - y
      let termOf (idx : Fin m) : Nat :=
        let u := y + 1 + idx.val
        let owner := compactOwner S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
        have hne : S.visits owner ≠ [] :=
          List.ne_nil_of_mem (compactOwner_mem S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega))
        (S.visits owner).getLast hne
      have hterm_inj : ∀ i₁ i₂ : Fin m, termOf i₁ = termOf i₂ → i₁ = i₂ := by
        intro i₁ i₂ heq
        by_cases h12 : i₁.val = i₂.val
        · exact Fin.ext h12
        · exfalso
          let u₁ := y + 1 + i₁.val
          let u₂ := y + 1 + i₂.val
          let o₁ := compactOwner S hcomp (t := u₁) (by omega) (by change u₁ ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
          let o₂ := compactOwner S hcomp (t := u₂) (by omega) (by change u₂ ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
          have hm₁ : u₁ ∈ S.visits o₁ :=
            compactOwner_mem S hcomp (t := u₁) (by omega) (by change u₁ ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
          have hm₂ : u₂ ∈ S.visits o₂ :=
            compactOwner_mem S hcomp (t := u₂) (by omega) (by change u₂ ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
          have hne₁ : S.visits o₁ ≠ [] := List.ne_nil_of_mem hm₁
          have hne₂ : S.visits o₂ ≠ [] := List.ne_nil_of_mem hm₂
          have heq' : (S.visits o₁).getLast hne₁ = (S.visits o₂).getLast hne₂ := heq
          have ho_eq : o₁ = o₂ := S.disjoint o₁ o₂ _ (List.getLast_mem hne₁) (heq'.symm ▸ List.getLast_mem hne₂)
          have hm₂' : u₂ ∈ S.visits o₁ := ho_eq ▸ hm₂
          by_cases hlt : i₁.val < i₂.val
          · exact hdup ⟨u₁, u₂, by omega, by omega, by have := i₂.isLt; dsimp only [u₂, m] at *; omega, o₁, hm₁, hm₂'⟩
          · exact hdup ⟨u₂, u₁, by omega, by omega, by have := i₁.isLt; dsimp only [u₁, m] at *; omega, o₁, hm₂', hm₁⟩
      have hterm_bounds : ∀ idx : Fin m, y + L + 1 ≤ termOf idx ∧ termOf idx ≤ 2 * L := by
        intro idx
        let u := y + 1 + idx.val
        let owner := compactOwner S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
        have hmem : u ∈ S.visits owner :=
          compactOwner_mem S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
        have hne : S.visits owner ≠ [] := List.ne_nil_of_mem hmem
        have hu_le : u ≤ (S.visits owner).getLast hne :=
          le_of_mem_of_getLast? (S.valid owner) (List.getLast?_eq_some_getLast hne) u hmem
        have hle2L : (S.visits owner).getLast hne ≤ 2 * L := by
          have := hS_bound owner _ (List.getLast_mem hne); omega
        have hgt_yL : y + L < (S.visits owner).getLast hne := by
          apply Classical.byContradiction
          intro hle
          exact hterm_mid ⟨(S.visits owner).getLast hne, by omega, by omega,
            ⟨owner, List.getLast?_eq_some_getLast hne⟩⟩
        change y + L + 1 ≤ (S.visits owner).getLast hne ∧ (S.visits owner).getLast hne ≤ 2 * L
        exact ⟨by omega, hle2L⟩
      -- Any `w ∈ [y + L + 1, 2L]` must equal `termOf idx` for some `idx` (by pigeonhole!).
      intro w hw1 hw2
      have hex_idx : ∃ idx : Fin m, termOf idx = w := by
        apply Classical.byContradiction
        intro hno
        -- Then `termOf` maps `m` distinct values into `[y + L + 1, 2L] \ {w}` of size `m - 1`!
        let f : Fin m → Nat := fun idx =>
          if termOf idx < w then termOf idx else termOf idx - 1
        have hf_bounds : ∀ idx : Fin m, y + L + 1 ≤ f idx ∧ f idx ≤ 2 * L - 1 := by
          intro idx
          have hb := hterm_bounds idx
          have hne : termOf idx ≠ w := fun h => hno ⟨idx, h⟩
          dsimp only [f]; split <;> omega
        rcases pigeonhole_range f hf_bounds (by dsimp only [m]; omega) with ⟨i₁, i₂, hi12, hfeq⟩
        have hne1 : termOf i₁ ≠ w := fun h => hno ⟨i₁, h⟩
        have hne2 : termOf i₂ ≠ w := fun h => hno ⟨i₂, h⟩
        have hteq : termOf i₁ = termOf i₂ := by
          dsimp only [f] at hfeq; split at hfeq <;> split at hfeq <;> omega
        have := hterm_inj i₁ i₂ hteq
        have := congrArg Fin.val this
        omega
      rcases hex_idx with ⟨idx, rfl⟩
      let u := y + 1 + idx.val
      let owner := compactOwner S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
      have hne : S.visits owner ≠ [] :=
        List.ne_nil_of_mem (compactOwner_mem S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega))
      exact ⟨owner, List.getLast?_eq_some_getLast hne⟩
    -- Step 6: Inspect task `A = owner L`!
    let A := compactOwner S hcomp (t := L) (by omega) (by change L ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
    have hL_mem : L ∈ S.visits A :=
      compactOwner_mem S hcomp (t := L) (by omega) (by change L ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
    have hA_ne_X : A ≠ X := by
      intro heq; rw [heq, hX_vis] at hL_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem; omega
    have hX_ne_A : X ≠ A := hA_ne_X.symm
    have hA_ne : S.visits A ≠ [] := List.ne_nil_of_mem hL_mem
    let z := (S.visits A).getLast hA_ne
    have hz_mem : z ∈ S.visits A := List.getLast_mem hA_ne
    have hL_le_z : L ≤ z := le_of_mem_of_getLast? (S.valid A) (List.getLast?_eq_some_getLast hA_ne) L hL_mem
    have hz_gt_yL : y + L < z := by
      apply Classical.byContradiction
      intro hle
      exact hterm_mid ⟨z, by omega, by omega, ⟨A, List.getLast?_eq_some_getLast hA_ne⟩⟩
    have hz_le_2L : z ≤ 2 * L := by have := hS_bound A z hz_mem; omega
    have hA_len_le : (S.visits A).length ≤ 3 := by
      rw [S.length_eq A]; simp [q', hA_ne_X, hq_le A]
    -- `A` cannot have any other visit in `(y + L, 2L]` besides `z` (every date there is terminal!).
    have hA_no_other_tail : ∀ u ∈ S.visits A, y + L < u → u = z := by
      intro u hu hu_gt
      have hu_le : u ≤ 2 * L := by have := hS_bound A u hu; omega
      rcases hall_tail_terminal u hu_gt hu_le with ⟨owner_u, hlast_u⟩
      have hne_u := (getLast?_eq_some_iff_last.mp hlast_u).1
      have hgl_u := (getLast?_eq_some_iff_last.mp hlast_u).2
      have hu_mem_o : u ∈ S.visits owner_u := hgl_u ▸ List.getLast_mem hne_u
      have ho_eq : A = owner_u := S.disjoint A owner_u u hu hu_mem_o
      subst ho_eq
      have hle1 : u ≤ z := le_of_mem_of_getLast? (S.valid A) (List.getLast?_eq_some_getLast hA_ne) u hu
      have hle2 : z ≤ u := le_of_mem_of_getLast? (S.valid A) hlast_u z hz_mem
      omega
    -- `A` cannot have any other visit in `(y, L)` (by no duplicates in `(y, L]`).
    have hA_no_mid : ∀ u ∈ S.visits A, y < u → u < L → False := by
      intro u hu h1 h2
      exact hdup ⟨u, L, h1, h2, Nat.le_refl L, A, hu, hL_mem⟩
    -- Now case-split on `S.visits A` (length 2 or 3)!
    match hA_vis : S.visits A with
    | [] => rw [hA_vis] at hL_mem; cases hL_mem
    | [a₁] =>
      rw [hA_vis] at hL_mem hz_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem hz_mem
      omega
    | [a₁, a₂] =>
      have hvA := S.valid A; rw [hA_vis, validVisits_two_iff] at hvA
      rw [hA_vis] at hL_mem hz_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem hz_mem
      have ha1_eq : a₁ = L := by omega
      have ha2_eq : a₂ = z := by omega
      subst ha1_eq ha2_eq
      have hA_q' : q' A = 2 := by have := S.length_eq A; rw [hA_vis] at this; exact this.symm
      -- Swap `X := [L, z]` and `A := [x, y]`!
      let S' := swapTwoTasks S hX_ne_A [L, z] [x, y]
        (by simp [q']) (by simp [hA_q'])
        (by rw [validVisits_two_iff]; omega)
        (by rw [validVisits_two_iff]; omega)
        (by intro u hu hm; simp at hu hm; omega)
        (by intro u hu; simp at hu; rcases hu with rfl | rfl
            · right; rw [hA_vis]; simp
            · right; rw [hA_vis]; simp)
        (by intro u hu; simp at hu; rcases hu with rfl | rfl
            · left; rw [hX_vis]; simp
            · left; rw [hX_vis]; simp)
      have hcomp' : S'.IsCompact := swapTwoTasks_isCompact S hcomp hX_ne_A [L, z] [x, y]
        (by simp [q']) (by simp [hA_q'])
        (by rw [validVisits_two_iff]; omega)
        (by rw [validVisits_two_iff]; omega)
        (by intro u hu hm; simp at hu hm; omega)
        (by intro u hu; simp at hu; rcases hu with rfl | rfl
            · right; rw [hA_vis]; simp
            · right; rw [hA_vis]; simp)
        (by intro u hu; simp at hu; rcases hu with rfl | rfl
            · left; rw [hX_vis]; simp
            · left; rw [hX_vis]; simp)
        (by intro u hu; rw [hX_vis, hA_vis] at hu; simp at hu ⊢; omega)
      exact ih S' hcomp' ⟨L, z, by simp [S', swapTwoTasks], by omega⟩
    | [a₁, a₂, a₃] =>
      have hvA := S.valid A; rw [hA_vis, validVisits_three_iff] at hvA
      rw [hA_vis] at hL_mem hz_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem hz_mem
      have ha3_eq : a₃ = z := by dsimp only [z]; simp [hA_vis]
      subst ha3_eq
      have hA_q' : q' A = 3 := by have := S.length_eq A; rw [hA_vis] at this; exact this.symm
      by_cases ha1L : a₁ = L
      · -- Subcase 6a: `S.visits A = [L, a₂, z]` with `L < a₂ ≤ y + L`.
        subst ha1L
        have ha2_le : a₂ ≤ y + L := by
          apply Classical.byContradiction
          intro hgt
          have heq := hA_no_other_tail a₂ (by rw [hA_vis]; simp) (by omega)
          omega
        -- Swap `X := [x, L]` and `A := [y, a₂, z]`!
        let S' := swapTwoTasks S hX_ne_A [x, L] [y, a₂, z]
          (by simp [q']) (by simp [hA_q'])
          (by rw [validVisits_two_iff]; omega)
          (by rw [validVisits_three_iff]; omega)
          (by intro u hu hm; simp at hu hm; omega)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl
              · left; rw [hX_vis]; simp
              · right; rw [hA_vis]; simp)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl
              · left; rw [hX_vis]; simp
              · right; rw [hA_vis]; simp
              · right; rw [hA_vis]; simp)
        have hcomp' : S'.IsCompact := swapTwoTasks_isCompact S hcomp hX_ne_A [x, L] [y, a₂, z]
          (by simp [q']) (by simp [hA_q'])
          (by rw [validVisits_two_iff]; omega)
          (by rw [validVisits_three_iff]; omega)
          (by intro u hu hm; simp at hu hm; omega)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl
              · left; rw [hX_vis]; simp
              · right; rw [hA_vis]; simp)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl
              · left; rw [hX_vis]; simp
              · right; rw [hA_vis]; simp
              · right; rw [hA_vis]; simp)
          (by intro u hu; rw [hX_vis, hA_vis] at hu; simp at hu ⊢; omega)
        exact ih S' hcomp' ⟨x, L, by simp [S', swapTwoTasks], by omega⟩
      · -- Subcase 6b: `S.visits A = [a₁, L, z]` with `a₁ < y` (since `a₁ ≠ x, y` and `a₁ ∉ (y, L)`).
        have ha2L : a₂ = L := by omega
        subst ha2L
        have ha1_ne_x : a₁ ≠ x := fun h => hA_ne_X (S.disjoint A X a₁ (by rw [hA_vis]; simp) (h ▸ by rw [hX_vis]; simp))
        have ha1_ne_y : a₁ ≠ y := fun h => hA_ne_X (S.disjoint A X a₁ (by rw [hA_vis]; simp) (h ▸ by rw [hX_vis]; simp))
        have ha1_lt_y : a₁ < y := by
          apply Classical.byContradiction
          intro hge
          exact hA_no_mid a₁ (by rw [hA_vis]; simp) (by omega) (by omega)
        -- Swap `X := [L, z]` and `A := sortThree a₁ x y`!
        let vA := sortThree a₁ x y
        let S' := swapTwoTasks S hX_ne_A [L, z] vA
          (by simp [q']) (by rw [sortThree_length, hA_q'])
          (by rw [validVisits_two_iff]; omega)
          (validVisits_sortThree ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            ha1_ne_x ha1_ne_y (by omega))
          (by intro u hu hm; simp only [vA, sortThree_mem, List.mem_cons, List.not_mem_nil, or_false] at hu hm; omega)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl
              · right; rw [hA_vis]; simp
              · right; rw [hA_vis]; simp)
          (by intro u hu; simp only [vA, sortThree_mem] at hu; rcases hu with rfl | rfl | rfl
              · right; rw [hA_vis]; simp
              · left; rw [hX_vis]; simp
              · left; rw [hX_vis]; simp)
        have hcomp' : S'.IsCompact := swapTwoTasks_isCompact S hcomp hX_ne_A [L, z] vA
          (by simp [q']) (by rw [sortThree_length, hA_q'])
          (by rw [validVisits_two_iff]; omega)
          (validVisits_sortThree ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            ha1_ne_x ha1_ne_y (by omega))
          (by intro u hu hm; simp only [vA, sortThree_mem, List.mem_cons, List.not_mem_nil, or_false] at hu hm; omega)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl
              · right; rw [hA_vis]; simp
              · right; rw [hA_vis]; simp)
          (by intro u hu; simp only [vA, sortThree_mem] at hu; rcases hu with rfl | rfl | rfl
              · right; rw [hA_vis]; simp
              · left; rw [hX_vis]; simp
              · left; rw [hX_vis]; simp)
          (by intro u hu; rw [hX_vis, hA_vis] at hu
              simp only [vA, sortThree_mem, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; omega)
        exact ih S' hcomp' ⟨L, z, by simp [S', swapTwoTasks], by omega⟩
    | _ :: _ :: _ :: _ :: _ => rw [hA_vis] at hA_len_le; simp at hA_len_le

/-! ## First-visit append and mixed-prefix reduction corollaries -/

/-- Restoring a first visit of `X` when `totalQuota q ≤ ds[X]`: simply append `X` at day `T`. -/
theorem first_visit_append {ds : List Nat} {q : Fin ds.length → Nat}
    (X : Fin ds.length) (hqX : q X = 1)
    (hbound : Pinwheel.TwoVisits.totalQuota q ≤ ds[X])
    (hpart : MixedFeasible ds (fun i => if i = X then 0 else q i)) :
    MixedFeasible ds q := by
  let T := Pinwheel.TwoVisits.totalQuota q
  let q' : Fin ds.length → Nat := fun i => if i = X then 0 else q i
  have hT_part : Pinwheel.TwoVisits.totalQuota q' + 1 = T := by
    have h := totalQuota_dec q X (by omega)
    have hq'_eq : q' = (fun i => if i = X then q X - 1 else q i) := by
      funext i; dsimp only [q']; split <;> omega
    rwa [hq'_eq]
  rcases hpart with ⟨S₀⟩
  rcases exists_compact_schedule S₀ with ⟨S, hcomp⟩
  have hS_bound : ∀ i t, t ∈ S.visits i → t ≤ T - 1 := by
    intro i t ht
    have h1 := Pinwheel.TwoVisits.compact_visit_le_totalQuota S hcomp i t ht
    change t ≤ Pinwheel.TwoVisits.totalQuota q' at h1
    omega
  refine ⟨{
    visits := fun i => if i = X then [T] else S.visits i
    length_eq := fun i => by
      by_cases hi : i = X
      · simp [hi, hqX]
      · simp only [hi, ↓reduceIte]; rw [S.length_eq i]; simp [hi]
    valid := fun i => by
      by_cases hi : i = X
      · simp only [hi, ↓reduceIte, validVisits_one_iff]
        have : 1 ≤ T := by omega
        omega
      · simp only [hi, ↓reduceIte]; exact S.valid i
    disjoint := fun i j t hi hj => by
      by_cases hiX : i = X <;> by_cases hjX : j = X
      · rw [hiX, hjX]
      · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
        have := hS_bound j t hj; omega
      · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
        have := hS_bound i t hi; omega
      · simp only [hiX, hjX, ↓reduceIte] at hi hj
        exact S.disjoint i j t hi hj
  }⟩

/-- Helper: total quota of `fun i : Fin n => if i.val < k then 3 else 2` is `2 * n + k` (for `k ≤ n`). -/
private theorem totalQuota_prefix_three {ds : List Nat} {k : Nat} (hk : k ≤ ds.length) :
    Pinwheel.TwoVisits.totalQuota (ds := ds) (fun i => if i.val < k then 3 else 2) =
    2 * ds.length + k := by
  unfold Pinwheel.TwoVisits.totalQuota
  have h1 : ∀ (m : Nat) (hm : m ≤ ds.length),
      ((List.finRange ds.length).take m |>.map (fun i : Fin ds.length => if i.val < k then 3 else 2)).sum =
      2 * m + min m k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hlt : m < (List.finRange ds.length).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
                 List.getElem_finRange]
      by_cases hmk : m < k
      · simp [hmk]; omega
      · simp [hmk]; omega
  have hfull : (List.finRange ds.length).take ds.length = List.finRange ds.length :=
    List.take_of_length_le (by simp)
  rw [← hfull, h1 ds.length (Nat.le_refl _), Nat.min_eq_right hk]

/-- **Mixed-Prefix Reduction Corollary**:
If `ds` satisfies `2 * ds.length + i + 1 ≤ 2 * ds[i] + 1` (i.e. `2 * n + i ≤ 2 * ds[i]`)
for all `r ≤ i < n`, then 3-visit feasibility of `ds` is equivalent to giving 3 visits to
the prefix `i < r` and 2 visits to the suffix `i ≥ r`. -/
theorem feasible_three_iff_mixed_prefix {ds : List Nat} {r : Nat} (hr : r ≤ ds.length)
    (hsuf : ∀ (i : Nat) (hi : i < ds.length), r ≤ i → 2 * ds.length + i ≤ 2 * ds[i]'hi) :
    Feasible 3 ds ↔ MixedFeasible ds (fun i => if i.val < r then 3 else 2) := by
  constructor
  · rintro ⟨S⟩
    exact ⟨S.monoQuota (fun i => by split <;> omega)⟩
  · intro hmix
    -- Restore third visits for `r, r + 1, ..., n - 1` in order using `last_visit_exchange`.
    suffices ∀ (k : Nat), r ≤ k → k ≤ ds.length →
        MixedFeasible ds (fun i => if i.val < k then 3 else 2) by
      have hfull := this ds.length hr (Nat.le_refl _)
      rcases hfull with ⟨S⟩
      refine ⟨S.monoQuota (fun i => ?_)⟩
      simp [i.isLt]
    intro k
    induction k with
    | zero =>
      intro hr0 _
      have hr_eq : r = 0 := by omega
      subst hr_eq
      exact hmix
    | succ k ih =>
      intro hrk hkn
      by_cases hkr : k < r
      · have heq : r = k + 1 := by omega
        subst heq
        exact hmix
      · have hprev : MixedFeasible ds (fun i => if i.val < k then 3 else 2) := ih (by omega) (by omega)
        let X : Fin ds.length := ⟨k, by omega⟩
        have hq_eq : (fun i : Fin ds.length => if i = X then 2 else if i.val < k + 1 then 3 else 2) =
            (fun i : Fin ds.length => if i.val < k then 3 else 2) := by
          funext i
          by_cases hiX : i = X
          · subst hiX; simp [X]
          · have hval_ne : i.val ≠ k := fun h => hiX (Fin.ext h)
            simp only [hiX, ↓reduceIte]
            by_cases h1 : i.val < k
            · have h2 : i.val < k + 1 := by omega
              simp [h1, h2]
            · have h2 : ¬ i.val < k + 1 := by omega
              simp [h1, h2]
        apply last_visit_exchange (q := fun i => if i.val < k + 1 then 3 else 2)
          (fun i => by split <;> omega) X (by simp [X])
        · rw [totalQuota_prefix_three hkn]
          have hs := hsuf k (by omega) (by omega)
          change 2 * ds.length + (k + 1) ≤ 2 * ds[k]'(by omega) + 1
          omega
        · rwa [hq_eq]

/-- Direct corollary combining `feasible_three_iff_mixed_prefix` with `Pinwheel.TwoVisits.density_one`:
if `AllPos ds`, `density ds ≤ 1`, and `2 * n + i ≤ 2 * ds[i]` for all `i < n`,
then `ds` admits a 3-visit schedule! -/
theorem feasible_three_of_density_one_of_prefix_empty {ds : List Nat}
    (hpos : AllPos ds) (hden : density ds ≤ 1)
    (hlarge : ∀ (i : Nat) (hi : i < ds.length), 2 * ds.length + i ≤ 2 * ds[i]'hi) :
    Feasible 3 ds := by
  rw [feasible_three_iff_mixed_prefix (r := 0) (Nat.zero_le _) (fun i hi _ => hlarge i hi)]
  have h2 : Feasible 2 ds := Pinwheel.TwoVisits.density_one hpos hden
  rcases h2 with ⟨S⟩
  exact ⟨S.monoQuota (fun _ => by simp)⟩

end Pinwheel.ThreeVisits
