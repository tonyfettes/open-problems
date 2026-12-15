import Pinwheel.Basic
import Pinwheel.Schedule
import Pinwheel.TwoVisits.Calendar
import Pinwheel.ThreeVisits.ExchangeCommon

namespace Pinwheel.ThreeVisits

/-- Updating one task's quota from `q X` to `q X - 1` (when `1 ≤ q X`) decreases `totalQuota` by 1. -/
theorem totalQuota_dec {ds : List Nat} (q : Fin ds.length → Nat) (X : Fin ds.length)
    (hX : 1 ≤ q X) :
    Pinwheel.TwoVisits.totalQuota (fun i => if i = X then q X - 1 else q i) + 1 =
    Pinwheel.TwoVisits.totalQuota q := by
  unfold Pinwheel.TwoVisits.totalQuota
  have hmem : X ∈ List.finRange ds.length := List.mem_finRange X
  have hnodup : (List.finRange ds.length).Nodup := List.nodup_finRange ds.length
  have : ∀ (l : List (Fin ds.length)), l.Nodup → X ∈ l →
      (l.map (fun i => if i = X then q X - 1 else q i)).sum + 1 = (l.map q).sum := by
    intro l
    induction l with
    | nil => intro _ hx; cases hx
    | cons a as ih =>
      intro hl hx
      rw [List.nodup_cons] at hl
      simp only [List.mem_cons] at hx
      simp only [List.map_cons, List.sum_cons]
      rcases hx with rfl | hx
      · have hrest : as.map (fun i => if i = X then q X - 1 else q i) = as.map q := by
          apply List.map_congr_left
          intro y hy
          have hne : y ≠ X := fun h => hl.1 (h ▸ hy)
          simp [hne]
        simp only [↓reduceIte, hrest]
        omega
      · have hne : a ≠ X := fun h => hl.1 (h ▸ hx)
        simp only [hne, ↓reduceIte]
        have := ih hl.2 hx
        omega
  exact this _ hnodup hmem

/-- **Second-Visit Exchange Theorem (`3-Visits/notes/anchors/second_visit_exchange.md`, Section 1)**:
Given tasks with demands `q i ≤ 3` and a task `X` with `q X = 2` and deadline `L = ds[X]`,
if a partial schedule missing only the second visit of `X` exists and `T ≤ ⌈3L/2⌉`
(equivalently `2 * T ≤ 3 * L + 1` where `T = totalQuota q`), then a full schedule exists. -/
theorem second_visit_exchange {ds : List Nat} {q : Fin ds.length → Nat}
    (hq_le : ∀ i, q i ≤ 3) (X : Fin ds.length) (hqX : q X = 2)
    (hbound : 2 * Pinwheel.TwoVisits.totalQuota q ≤ 3 * ds[X] + 1)
    (hpart : MixedFeasible ds (fun i => if i = X then 1 else q i)) :
    MixedFeasible ds q := by
  let T := Pinwheel.TwoVisits.totalQuota q
  let L := ds[X]
  let q' : Fin ds.length → Nat := fun i => if i = X then 1 else q i
  have hT_part : Pinwheel.TwoVisits.totalQuota q' + 1 = T := by
    have h := totalQuota_dec q X (by omega)
    have hq'_eq : q' = (fun i => if i = X then q X - 1 else q i) := by
      funext i; dsimp only [q']; split <;> omega
    rwa [hq'_eq]
  have hT_ge2 : 2 ≤ T := by
    have hmem : q X ∈ (List.finRange ds.length).map q :=
      List.mem_map.mpr ⟨X, List.mem_finRange X, rfl⟩
    have : ∀ (l : List Nat), q X ∈ l → q X ≤ l.sum := by
      intro l hx
      induction l with
      | nil => cases hx
      | cons a as ih =>
        simp only [List.mem_cons] at hx
        simp only [List.sum_cons]
        rcases hx with rfl | hx
        · omega
        · have := ih hx; omega
    have hge := this _ hmem
    change q X ≤ T at hge
    omega
  rcases hpart with ⟨S₀⟩
  rcases exists_compact_schedule S₀ with ⟨S, hcomp⟩
  have hS_bound : ∀ i t, t ∈ S.visits i → t ≤ T - 1 := by
    intro i t ht
    have h1 := Pinwheel.TwoVisits.compact_visit_le_totalQuota S hcomp i t ht
    change t ≤ Pinwheel.TwoVisits.totalQuota q' at h1
    omega
  -- Extract the unique visit `x` of `X` in `S`.
  have hX_len : (S.visits X).length = 1 := by
    rw [S.length_eq X]; simp
  match hX_vis : S.visits X with
  | [x] =>
    have hx_valid : 0 < x ∧ x ≤ L := by
      have hv := S.valid X
      rw [hX_vis, validVisits_one_iff] at hv
      exact hv
    have hL_pos : 1 ≤ L := by omega
    let K := T - 1 - L
    -- Case 1: `x > K` (equivalently `T ≤ x + L`): simply append `T` to `X`!
    by_cases hxK : K < x
    · refine ⟨{
        visits := fun i => if i = X then [x, T] else S.visits i
        length_eq := fun i => by
          by_cases hi : i = X
          · simp [hi, hqX]
          · simp only [hi, ↓reduceIte]; rw [S.length_eq i]; simp [hi]
        valid := fun i => by
          by_cases hi : i = X
          · simp only [hi, ↓reduceIte, validVisits_two_iff]
            have hx_le : x ≤ T - 1 := hS_bound X x (by rw [hX_vis]; simp)
            omega
          · simp only [hi, ↓reduceIte]; exact S.valid i
        disjoint := fun i j t hi hj => by
          by_cases hiX : i = X <;> by_cases hjX : j = X
          · rw [hiX, hjX]
          · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
            rcases hi with ht | ht
            · rw [hiX]; exact S.disjoint X j t (ht ▸ by rw [hX_vis]; simp) hj
            · have := hS_bound j t hj; omega
          · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
            rcases hj with ht | ht
            · rw [hjX]; exact S.disjoint i X t hi (ht ▸ by rw [hX_vis]; simp)
            · have := hS_bound i t hi; omega
          · simp only [hiX, hjX, ↓reduceIte] at hi hj
            exact S.disjoint i j t hi hj
      }⟩
    -- Case 2: `x ≤ K`. Find the earliest terminal day `h > K` in `[K + 1, T - 1]`.
    have hK_lt : K < Pinwheel.TwoVisits.totalQuota q' := by omega
    rcases exists_earliest_terminal S hcomp hK_lt with ⟨h, hKh, hh_le, hterm_h, hmin_h⟩
    rcases hterm_h with ⟨H, hH_last⟩
    have hH_ne : S.visits H ≠ [] := (getLast?_eq_some_iff_last.mp hH_last).1
    have hH_getLast : (S.visits H).getLast hH_ne = h := (getLast?_eq_some_iff_last.mp hH_last).2
    have hH_mem : h ∈ S.visits H := hH_getLast ▸ List.getLast_mem hH_ne
    have hH_ne_X : H ≠ X := by
      intro heq
      subst heq
      rw [hX_vis] at hH_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH_mem
      omega
    have hx_not_H : x ∉ S.visits H := fun hmem =>
      hH_ne_X (S.disjoint H X x hmem (by rw [hX_vis]; simp))
    -- Subcase 2a: `h ≤ L`. Move terminal `h` of `H` to `x`, and give `X` dates `[h, T]`.
    by_cases hhL : h ≤ L
    · have hmem_H : ∀ u ∈ moveLastEarlier (S.visits H) x,
          u = x ∨ (u ∈ S.visits H ∧ u ≠ h) := by
        intro u hu
        rw [moveLastEarlier_mem] at hu
        rcases hu with rfl | hu
        · exact Or.inl rfl
        · right
          have hsub : u ∈ S.visits H := List.mem_of_mem_take (by rwa [← List.dropLast_eq_take])
          have hlt_last : u < h := by
            have hpw := validVisitsFrom_pairwise_lt (S.valid H)
            rcases List.getElem_of_mem hu with ⟨idx, hidx, rfl⟩
            rw [List.getElem_dropLast]
            rw [List.length_dropLast] at hidx
            have hgl := List.getLast_eq_getElem hH_ne
            rw [← hH_getLast, hgl]
            exact List.pairwise_iff_getElem.mp hpw idx ((S.visits H).length - 1)
              (by omega) (by omega) (by omega)
          exact ⟨hsub, by omega⟩
      refine ⟨{
        visits := fun i =>
          if i = X then [h, T]
          else if i = H then moveLastEarlier (S.visits H) x
          else S.visits i
        length_eq := fun i => by
          by_cases hiX : i = X
          · simp [hiX, hqX]
          · by_cases hiH : i = H
            · simp only [hiX, ↓reduceIte]; rw [hiH]; simp only [↓reduceIte]
              rw [moveLastEarlier_length hH_ne, S.length_eq H]; simp [hH_ne_X]
            · simp only [hiX, hiH, ↓reduceIte]; rw [S.length_eq i]; simp [hiX]
        valid := fun i => by
          by_cases hiX : i = X
          · simp only [hiX, ↓reduceIte, validVisits_two_iff]
            have hh_le' : h ≤ T - 1 := by
              change h ≤ Pinwheel.TwoVisits.totalQuota q' at hh_le; omega
            omega
          · by_cases hiH : i = H
            · simp only [hiX, ↓reduceIte]; rw [hiH]; simp only [↓reduceIte]
              exact validVisits_moveLastEarlier hH_ne (S.valid H) hx_valid.1 hx_not_H (by omega)
            · simp only [hiX, hiH, ↓reduceIte]; exact S.valid i
        disjoint := fun i j t hi hj => by
          by_cases hiX : i = X <;> by_cases hjX : j = X
          · rw [hiX, hjX]
          · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
            by_cases hjH : j = H
            · simp only [hjH, ↓reduceIte] at hj
              rcases hmem_H t hj with ht_eq | ⟨htH, hne⟩
              · rcases hi with h1 | h1 <;> omega
              · rcases hi with h1 | h1
                · exact absurd h1 hne
                · have := hS_bound H t htH; omega
            · simp only [hjH, ↓reduceIte] at hj
              rcases hi with h1 | h1
              · exact absurd (S.disjoint j H t hj (h1 ▸ hH_mem)) hjH
              · have := hS_bound j t hj; omega
          · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
            by_cases hiH : i = H
            · simp only [hiH, ↓reduceIte] at hi
              rcases hmem_H t hi with ht_eq | ⟨htH, hne⟩
              · rcases hj with h1 | h1 <;> omega
              · rcases hj with h1 | h1
                · exact absurd h1 hne
                · have := hS_bound H t htH; omega
            · simp only [hiH, ↓reduceIte] at hi
              rcases hj with h1 | h1
              · exact absurd (S.disjoint i H t hi (h1 ▸ hH_mem)) hiH
              · have := hS_bound i t hi; omega
          · simp only [hiX, hjX, ↓reduceIte] at hi hj
            by_cases hiH : i = H <;> by_cases hjH : j = H
            · rw [hiH, hjH]
            · simp only [hiH, hjH, ↓reduceIte] at hi hj
              rcases hmem_H t hi with ht_eq | ⟨htH, _⟩
              · exact absurd (S.disjoint j X t hj (ht_eq ▸ by rw [hX_vis]; simp)) hjX
              · rw [hiH]; exact S.disjoint H j t htH hj
            · simp only [hiH, hjH, ↓reduceIte] at hi hj
              rcases hmem_H t hj with ht_eq | ⟨htH, _⟩
              · exact absurd (S.disjoint i X t hi (ht_eq ▸ by rw [hX_vis]; simp)) hiX
              · rw [hjH]; exact S.disjoint i H t hi htH
            · simp only [hiH, hjH, ↓reduceIte] at hi hj
              exact S.disjoint i j t hi hj
      }⟩
    -- Subcase 2b: `h > L`. Put `c = (h - 1) / 2`.
    have hh_le_T1 : h ≤ T - 1 := by
      change h ≤ Pinwheel.TwoVisits.totalQuota q' at hh_le; omega
    let c := (h - 1) / 2
    have hKc : K ≤ c := by omega
    have hgap_gt : T - h < L - c := by omega
    -- Map each day `u = c + 1 + idx` in `(c, L]` to the terminal day of `owner u` in `[h, T - 1]`.
    let m := L - c
    let termOf (idx : Fin m) : Nat :=
      let u := c + 1 + idx.val
      let owner := compactOwner S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
      have hne : S.visits owner ≠ [] :=
        List.ne_nil_of_mem (compactOwner_mem S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega))
      (S.visits owner).getLast hne
    have hterm_bounds : ∀ idx : Fin m, h ≤ termOf idx ∧ termOf idx ≤ T - 1 := by
      intro idx
      let u := c + 1 + idx.val
      let owner := compactOwner S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
      have hmem : u ∈ S.visits owner :=
        compactOwner_mem S hcomp (t := u) (by omega) (by change u ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
      have hne : S.visits owner ≠ [] := List.ne_nil_of_mem hmem
      have hterm_last : IsTerminal S ((S.visits owner).getLast hne) :=
        ⟨owner, List.getLast?_eq_some_getLast hne⟩
      have hu_le_last : u ≤ (S.visits owner).getLast hne :=
        le_of_mem_of_getLast? (S.valid owner) (List.getLast?_eq_some_getLast hne) u hmem
      have hle_T1 : (S.visits owner).getLast hne ≤ T - 1 :=
        hS_bound owner _ (List.getLast_mem hne)
      have hge_h : h ≤ (S.visits owner).getLast hne := by
        apply Classical.byContradiction
        intro hlt
        exact hmin_h ((S.visits owner).getLast hne) (by omega) (by omega) hterm_last
      exact ⟨hge_h, hle_T1⟩
    rcases pigeonhole_range termOf hterm_bounds (by omega) with ⟨i₁, i₂, hi12, hterm_eq⟩
    let f := c + 1 + i₁.val
    let g := c + 1 + i₂.val
    have hf_le_L : f ≤ L := by have := i₁.isLt; dsimp only [f, m] at *; omega
    have hg_le_L : g ≤ L := by have := i₂.isLt; dsimp only [g, m] at *; omega
    have hf_gt_c : c < f := by dsimp only [f]; omega
    have hg_gt_f : f < g := by dsimp only [f, g]; omega
    let B := compactOwner S hcomp (t := f) (by omega) (by change f ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
    let B₂ := compactOwner S hcomp (t := g) (by omega) (by change g ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
    have hf_mem : f ∈ S.visits B :=
      compactOwner_mem S hcomp (t := f) (by omega) (by change f ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
    have hg_mem₂ : g ∈ S.visits B₂ :=
      compactOwner_mem S hcomp (t := g) (by omega) (by change g ≤ Pinwheel.TwoVisits.totalQuota q'; omega)
    have hB_ne : S.visits B ≠ [] := List.ne_nil_of_mem hf_mem
    have hB₂_ne : S.visits B₂ ≠ [] := List.ne_nil_of_mem hg_mem₂
    have hB_eq : B = B₂ := by
      have hlast1 : (S.visits B).getLast hB_ne ∈ S.visits B := List.getLast_mem hB_ne
      have hlast2 : (S.visits B₂).getLast hB₂_ne ∈ S.visits B₂ := List.getLast_mem hB₂_ne
      have hterm_eq' : (S.visits B).getLast hB_ne = (S.visits B₂).getLast hB₂_ne := hterm_eq
      exact S.disjoint B B₂ _ hlast1 (hterm_eq'.symm ▸ hlast2)
    have hg_mem : g ∈ S.visits B := by rw [hB_eq]; exact hg_mem₂
    let z := (S.visits B).getLast hB_ne
    have hz_ge_h : h ≤ z := (hterm_bounds i₁).1
    have hB_ne_X : B ≠ X := by
      intro heq
      rw [heq, hX_vis] at hf_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem
      omega
    -- `S.visits B` has 3 distinct elements `f < g < z` and length `≤ 3`, so `S.visits B = [f, g, z]`!
    have hB_len_le : (S.visits B).length ≤ 3 := by
      rw [S.length_eq B]; simp [hB_ne_X, hq_le B]
    have hB_vis : S.visits B = [f, g, z] := by
      have hpw := validVisitsFrom_pairwise_lt (S.valid B)
      have hz_mem : z ∈ S.visits B := List.getLast_mem hB_ne
      match hvs : S.visits B with
      | [a₁, a₂, a₃] =>
        rw [hvs] at hpw hf_mem hg_mem hz_mem
        have hlt12 : a₁ < a₂ := (List.pairwise_cons.mp hpw).1 a₂ (by simp)
        have hlt23 : a₂ < a₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 a₃ (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem hg_mem hz_mem
        have hf_lt_g : f < g := by omega
        have hg_lt_z : g < z := by omega
        have h1 : a₁ = f := by omega
        have h2 : a₂ = g := by omega
        have h3 : a₃ = z := by omega
        rw [h1, h2, h3]
      | [] => rw [hvs] at hf_mem; cases hf_mem
      | [a₁] =>
        rw [hvs] at hf_mem hg_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem hg_mem
        omega
      | [a₁, a₂] =>
        rw [hvs] at hf_mem hg_mem hz_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_mem hg_mem hz_mem
        omega
      | _ :: _ :: _ :: _ :: _ =>
        rw [hvs] at hB_len_le; simp at hB_len_le
    have hB_valid : 0 < f ∧ f ≤ ds[B] ∧ f < g ∧ g ≤ f + ds[B] ∧ g < z ∧ z ≤ g + ds[B] := by
      have hv := S.valid B
      rw [hB_vis, validVisits_three_iff] at hv
      exact hv
    have hB_q : q B = 3 := by
      have hlen := S.length_eq B
      rw [hB_vis] at hlen
      simp [hB_ne_X] at hlen
      exact hlen.symm
    -- Now split on `z = h` vs `z > h`:
    by_cases hzh : z = h
    · -- Case `z = h`: give `X` dates `[g, T]` and `B` dates `[x, f, h]`.
      refine ⟨{
        visits := fun i =>
          if i = X then [g, T]
          else if i = B then [x, f, h]
          else S.visits i
        length_eq := fun i => by
          by_cases hiX : i = X
          · simp [hiX, hqX]
          · by_cases hiB : i = B
            · simp only [hiX, ↓reduceIte]; rw [hiB]; simp [hB_q]
            · simp only [hiX, hiB, ↓reduceIte]; rw [S.length_eq i]; simp [hiX]
        valid := fun i => by
          by_cases hiX : i = X
          · simp only [hiX, ↓reduceIte, validVisits_two_iff]; omega
          · by_cases hiB : i = B
            · simp only [hiX, ↓reduceIte]; rw [hiB]; simp only [↓reduceIte, validVisits_three_iff]; omega
            · simp only [hiX, hiB, ↓reduceIte]; exact S.valid i
        disjoint := fun i j t hi hj => by
          by_cases hiX : i = X <;> by_cases hjX : j = X
          · rw [hiX, hjX]
          · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
            by_cases hjB : j = B
            · simp only [hjB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hj
              omega
            · simp only [hjB, ↓reduceIte] at hj
              rcases hi with h1 | h1
              · exact absurd (S.disjoint j B t hj (h1 ▸ by rw [hB_vis]; simp)) hjB
              · have := hS_bound j t hj; omega
          · simp only [hiX, hjX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
            by_cases hiB : i = B
            · simp only [hiB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi
              omega
            · simp only [hiB, ↓reduceIte] at hi
              rcases hj with h1 | h1
              · exact absurd (S.disjoint i B t hi (h1 ▸ by rw [hB_vis]; simp)) hiB
              · have := hS_bound i t hi; omega
          · simp only [hiX, hjX, ↓reduceIte] at hi hj
            by_cases hiB : i = B <;> by_cases hjB : j = B
            · rw [hiB, hjB]
            · simp only [hiB, hjB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
              rcases hi with h1 | h1 | h1
              · exact absurd (S.disjoint j X t hj (h1 ▸ by rw [hX_vis]; simp)) hjX
              · exact absurd (S.disjoint j B t hj (h1 ▸ by rw [hB_vis]; simp)) hjB
              · exact absurd (S.disjoint j B t hj (h1 ▸ by rw [hB_vis, hzh]; simp)) hjB
            · simp only [hiB, hjB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
              rcases hj with h1 | h1 | h1
              · exact absurd (S.disjoint i X t hi (h1 ▸ by rw [hX_vis]; simp)) hiX
              · exact absurd (S.disjoint i B t hi (h1 ▸ by rw [hB_vis]; simp)) hiB
              · exact absurd (S.disjoint i B t hi (h1 ▸ by rw [hB_vis, hzh]; simp)) hiB
            · simp only [hiB, hjB, ↓reduceIte] at hi hj
              exact S.disjoint i j t hi hj
      }⟩
    · -- Case `z > h`: `H ≠ B`, `H ≠ X`, `B ≠ X`.
      -- Move terminal `h` of `H` to `x`, give `B` dates `[f, h, z]`, and give `X` dates `[g, T]`.
      have hH_ne_B : H ≠ B := by
        intro heq
        rw [heq, hB_vis] at hH_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH_mem
        omega
      have hmem_H : ∀ u ∈ moveLastEarlier (S.visits H) x,
          u = x ∨ (u ∈ S.visits H ∧ u ≠ h) := by
        intro u hu
        rw [moveLastEarlier_mem] at hu
        rcases hu with rfl | hu
        · exact Or.inl rfl
        · right
          have hsub : u ∈ S.visits H := List.mem_of_mem_take (by rwa [← List.dropLast_eq_take])
          have hlt_last : u < h := by
            have hpw := validVisitsFrom_pairwise_lt (S.valid H)
            rcases List.getElem_of_mem hu with ⟨idx, hidx, rfl⟩
            rw [List.getElem_dropLast]
            rw [List.length_dropLast] at hidx
            have hgl := List.getLast_eq_getElem hH_ne
            rw [← hH_getLast, hgl]
            exact List.pairwise_iff_getElem.mp hpw idx ((S.visits H).length - 1)
              (by omega) (by omega) (by omega)
          exact ⟨hsub, by omega⟩
      refine ⟨{
        visits := fun i =>
          if i = X then [g, T]
          else if i = B then [f, h, z]
          else if i = H then moveLastEarlier (S.visits H) x
          else S.visits i
        length_eq := fun i => by
          by_cases hiX : i = X
          · simp [hiX, hqX]
          · by_cases hiB : i = B
            · simp only [hiX, ↓reduceIte]; rw [hiB]; simp [hB_q]
            · by_cases hiH : i = H
              · simp only [hiX, hiB, ↓reduceIte]; rw [hiH]; simp only [↓reduceIte]
                rw [moveLastEarlier_length hH_ne, S.length_eq H]; simp [hH_ne_X]
              · simp only [hiX, hiB, hiH, ↓reduceIte]; rw [S.length_eq i]; simp [hiX]
        valid := fun i => by
          by_cases hiX : i = X
          · simp only [hiX, ↓reduceIte, validVisits_two_iff]; omega
          · by_cases hiB : i = B
            · simp only [hiX, ↓reduceIte]; rw [hiB]; simp only [↓reduceIte, validVisits_three_iff]; omega
            · by_cases hiH : i = H
              · simp only [hiX, hiB, ↓reduceIte]; rw [hiH]; simp only [↓reduceIte]
                exact validVisits_moveLastEarlier hH_ne (S.valid H) hx_valid.1 hx_not_H (by omega)
              · simp only [hiX, hiB, hiH, ↓reduceIte]; exact S.valid i
        disjoint := fun i j t hi hj => by
          have honly_T : ∀ k, T ∈ (if k = X then [g, T] else if k = B then [f, h, z]
              else if k = H then moveLastEarlier (S.visits H) x else S.visits k) → k = X := by
            intro k hk
            by_cases hkX : k = X
            · exact hkX
            · exfalso
              simp only [hkX, ↓reduceIte] at hk
              by_cases hkB : k = B
              · simp only [hkB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hk
                have := hS_bound B z (by rw [hB_vis]; simp); omega
              · simp only [hkB, ↓reduceIte] at hk
                by_cases hkH : k = H
                · simp only [hkH, ↓reduceIte] at hk
                  rcases hmem_H T hk with h1 | ⟨h1, _⟩
                  · omega
                  · have := hS_bound H T h1; omega
                · simp only [hkH, ↓reduceIte] at hk
                  have := hS_bound k T hk; omega
          have honly_g : ∀ k, g ∈ (if k = X then [g, T] else if k = B then [f, h, z]
              else if k = H then moveLastEarlier (S.visits H) x else S.visits k) → k = X := by
            intro k hk
            by_cases hkX : k = X
            · exact hkX
            · exfalso
              simp only [hkX, ↓reduceIte] at hk
              by_cases hkB : k = B
              · simp only [hkB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
              · simp only [hkB, ↓reduceIte] at hk
                by_cases hkH : k = H
                · simp only [hkH, ↓reduceIte] at hk
                  rcases hmem_H g hk with h1 | ⟨h1, _⟩
                  · omega
                  · exact hH_ne_B (S.disjoint H B g h1 (by rw [hB_vis]; simp))
                · simp only [hkH, ↓reduceIte] at hk
                  exact hkB (S.disjoint k B g hk (by rw [hB_vis]; simp))
          have honly_h : ∀ k, h ∈ (if k = X then [g, T] else if k = B then [f, h, z]
              else if k = H then moveLastEarlier (S.visits H) x else S.visits k) → k = B := by
            intro k hk
            by_cases hkB : k = B
            · exact hkB
            · exfalso
              by_cases hkX : k = X
              · simp only [hkX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
              · simp only [hkX, hkB, ↓reduceIte] at hk
                by_cases hkH : k = H
                · simp only [hkH, ↓reduceIte] at hk
                  rcases hmem_H h hk with h1 | ⟨_, h2⟩
                  · omega
                  · exact h2 rfl
                · simp only [hkH, ↓reduceIte] at hk
                  exact hkH (S.disjoint k H h hk hH_mem)
          have honly_x : ∀ k, x ∈ (if k = X then [g, T] else if k = B then [f, h, z]
              else if k = H then moveLastEarlier (S.visits H) x else S.visits k) → k = H := by
            intro k hk
            by_cases hkH : k = H
            · exact hkH
            · exfalso
              by_cases hkX : k = X
              · simp only [hkX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
              · simp only [hkX, ↓reduceIte] at hk
                by_cases hkB : k = B
                · simp only [hkB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
                · simp only [hkB, hkH, ↓reduceIte] at hk
                  exact hkX (S.disjoint k X x hk (by rw [hX_vis]; simp))
          have hother : ∀ k u, u ≠ T → u ≠ g → u ≠ h → u ≠ x →
              u ∈ (if k = X then [g, T] else if k = B then [f, h, z]
                   else if k = H then moveLastEarlier (S.visits H) x else S.visits k) →
              u ∈ S.visits k := by
            intro k u hT hg hh hx hu
            by_cases hkX : k = X
            · simp only [hkX, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl <;> contradiction
            · simp only [hkX, ↓reduceIte] at hu
              by_cases hkB : k = B
              · simp only [hkB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
                rw [hkB, hB_vis]
                rcases hu with rfl | rfl | rfl
                · simp
                · exact absurd rfl hh
                · simp
              · simp only [hkB, ↓reduceIte] at hu
                by_cases hkH : k = H
                · simp only [hkH, ↓reduceIte] at hu
                  rcases hmem_H u hu with rfl | ⟨h1, _⟩
                  · exact absurd rfl hx
                  · rw [hkH]; exact h1
                · simp only [hkH, ↓reduceIte] at hu
                  exact hu
          by_cases hT : t = T
          · subst hT; rw [honly_T i hi, honly_T j hj]
          by_cases hg : t = g
          · subst hg; rw [honly_g i hi, honly_g j hj]
          by_cases hh : t = h
          · subst hh; rw [honly_h i hi, honly_h j hj]
          by_cases hx : t = x
          · subst hx; rw [honly_x i hi, honly_x j hj]
          exact S.disjoint i j t (hother i t hT hg hh hx hi) (hother j t hT hg hh hx hj)
      }⟩
  | [] | _ :: _ :: _ => rw [hX_vis] at hX_len; simp at hX_len

end Pinwheel.ThreeVisits
