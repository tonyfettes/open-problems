import Pinwheel.ThreeVisits.MixedPaths.Realize

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Tail schedule and ordinary-case feasibility (`mixed_paths.md`, Section 7)

Assembles the 3-visit calendar for `MixedInput` in the ordinary regime `I.a < 2 * I.t`
from `R := I.buildRealizedPaths ha`, combining Rows 1–3 (`[1, 3D]`) with the 7 consecutive
tail lists (`[3D + 1, 3D + 3n]`).
-/

namespace MixedInput

/-! ### Part 1: Inversion and key-rank helpers -/

/-- Invert an injective `f : Fin m → Nat` via `List.idxOf`. -/
def invFin {m : Nat} (f : Fin m → Nat) (x : Nat) : Option (Fin m) :=
  let idx := ((List.finRange m).map f).idxOf x
  if h : idx < m then some ⟨idx, h⟩ else none

theorem invFin_eq_some {m : Nat} {f : Fin m → Nat}
    (hinj : ∀ a b : Fin m, f a = f b → a = b) (i : Fin m) :
    invFin f (f i) = some i := by
  have hnd : ((List.finRange m).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange m)).imp (fun hne heq => hne (hinj _ _ heq))
  have hi : i.val < ((List.finRange m).map f).length := by simp [i.isLt]
  have hget : ((List.finRange m).map f)[i.val]'hi = f i := by simp
  have hidx : ((List.finRange m).map f).idxOf (f i) = i.val := by
    rw [← hget]; exact getElem_indexOf_eq hnd hi
  unfold invFin; rw [hidx, dite_eq_left i.isLt]

theorem invFin_eq_none {m : Nat} {f : Fin m → Nat} {x : Nat}
    (hne : ∀ i : Fin m, f i ≠ x) : invFin f x = none := by
  have hnot : x ∉ (List.finRange m).map f := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
    exact hne i hi
  have hge : ((List.finRange m).map f).length ≤ ((List.finRange m).map f).idxOf x :=
    Nat.le_of_not_lt (fun hlt => hnot (List.idxOf_lt_length_iff.mp hlt))
  rw [List.length_map, List.length_finRange] at hge
  unfold invFin; rw [dite_eq_right (by omega)]

/-- In a strictly increasing list `l`, `countLe l y = l.idxOf y + 1` for every `y ∈ l`. -/
theorem countLe_eq_idxOf_add_one {l : List Nat} (hp : l.Pairwise (· < ·)) {y : Nat} (hy : y ∈ l) :
    countLe l y = l.idxOf y + 1 := by
  have hlt : l.idxOf y < l.length := idxOf_lt_of_mem hy
  have hget : l[l.idxOf y]'hlt = y := getElem_idxOf_of_mem hy
  have hge : l.idxOf y + 1 ≤ countLe l y :=
    countLe_ge_of_getElem_le hp hlt (by rw [hget]; exact Nat.le_refl y)
  have hle : countLe l y ≤ l.idxOf y + 1 := by
    by_cases hlast : l.idxOf y + 1 < l.length
    · have hgt : y < l[l.idxOf y + 1]'hlast := by
        have h := pairwise_lt_getElem hp hlt hlast (by omega); omega
      exact countLe_le_of_lt_getElem hp hlast hgt
    · have hcl : countLe l y ≤ l.length := List.countP_le_length
      omega
  omega

/-- Every `y ∈ R.allKeys` with `I.u < y` satisfies `I.u < countLe R.allKeys y ≤ I.G + I.P`
and `R.allKeys[countLe R.allKeys y - 1] = y`. -/
theorem countLe_allKeys_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {y : Nat} (hy : y ∈ R.allKeys) (hgt : I.u < y) :
    I.u < countLe R.allKeys y ∧ countLe R.allKeys y ≤ I.G + I.P ∧
    ∀ h : countLe R.allKeys y - 1 < R.allKeys.length, R.allKeys[countLe R.allKeys y - 1]'h = y := by
  have heq := countLe_eq_idxOf_add_one R.allKeys_pairwise_lt hy
  have hlt := idxOf_lt_of_mem hy
  have hget := getElem_idxOf_of_mem hy
  have hle_tot : countLe R.allKeys y ≤ I.G + I.P := by
    rw [← R.allKeys_length]; exact List.countP_le_length
  have hu_lt : I.u < countLe R.allKeys y := by
    unfold countLe; rw [List.countP_eq_length_filter]
    have hnd : (rangeClosed 1 I.u ++ [y]).Nodup := by
      rw [List.nodup_append]
      exact ⟨(rangeClosed_pairwise_lt 1 I.u).imp (fun h => Nat.ne_of_lt h),
        List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun x hx z hz heq' => by rw [mem_rangeClosed] at hx; rw [List.mem_singleton] at hz; omega⟩
    have huG : I.u ≤ I.G := (I.count_identities ha).1
    have hsub : ∀ x ∈ rangeClosed 1 I.u ++ [y], x ∈ R.allKeys.filter (fun w => decide (w ≤ y)) := by
      intro x hx
      rw [List.mem_filter, decide_eq_true_iff]
      rcases List.mem_append.mp hx with hx1 | hx2
      · rw [mem_rangeClosed] at hx1
        have hurg := (R.guardEnd_urgent ⟨x - 1, by omega⟩ (by dsimp only; omega)).2
        have hmem_k : x ∈ R.allKeys := (R.mem_allKeys_iff x).mpr (Or.inl ⟨⟨x - 1, by omega⟩, by dsimp only at hurg; omega⟩)
        exact ⟨hmem_k, by omega⟩
      · rw [List.mem_singleton] at hx2; subst hx2; exact ⟨hy, Nat.le_refl _⟩
    have hlen := nodup_subset_len_le hnd hsub
    rw [List.length_append, rangeClosed_length, List.length_singleton] at hlen; omega
  refine ⟨hu_lt, hle_tot, fun h => ?_⟩
  have hidx_eq : countLe R.allKeys y - 1 = R.allKeys.idxOf y := by omega
  have hcongr : ∀ {a b : Nat} (h1 : a < R.allKeys.length) (h2 : b < R.allKeys.length),
      a = b → R.allKeys[a]'h1 = R.allKeys[b]'h2 := by intro a b _ _ he; subst he; rfl
  exact (hcongr h hlt hidx_eq).trans hget

/-! ### Part 2: Unified arithmetic identities and common-task indexing -/

theorem tail_arith (I : MixedInput) (ha : I.a < 2 * I.t) :
    I.D - I.a = I.w + I.g + (I.D - I.R) ∧
    (I.n + I.a + I.C - I.t) + I.P + I.H = I.n + 2 * I.C ∧
    I.n + 2 * I.C < I.D ∧
    I.n + I.C + I.t < I.D ∧
    I.n + I.t < I.D ∧
    I.a < I.n + I.t ∧
    I.q + I.a + I.C ≤ I.n + I.a + I.C - I.t ∧
    I.C + I.g ≤ I.t ∧
    I.C + I.g + I.H = I.t := by
  have hcnt := I.count_identities ha
  have ht_le_n := I.t_le_n
  have htq := I.t_add_q_le_n
  have h2t := I.two_t_lt_three_r
  have hn_hi := I.hn_hi
  have hDr := I.hDr
  have hdOff := I.dOff_add_a
  have hC_le_t := I.C_le_t ha
  have hR_le : I.R ≤ 2 * I.a := by omega
  have h4a : 4 * I.a < I.D := by have := I.a_pos; omega
  have hP_def : I.P = I.C - I.w := rfl
  have hH_def : I.H = I.t - I.a := rfl
  have hw_def : I.w = I.a - I.t := rfl
  have hwC := I.w_le_C
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Fallback task (always valid since `0 < D - r`). -/
def dummyTask (I : MixedInput) : MixedTask I.D I.r I.n :=
  .common ⟨0, by have := I.hr; have := I.hDr; omega⟩

/-- Map a unified common-style index `c < D - a` to its `MixedTask`. -/
def taskOfCommonIdx (I : MixedInput) (c : Nat) : MixedTask I.D I.r I.n :=
  if h1 : c < I.D - I.r then
    .common ⟨c, h1⟩
  else if h2 : c - (I.D - I.r) < I.r + I.n then
    .exc ⟨c - (I.D - I.r), h2⟩
  else
    I.dummyTask

theorem taskOfCommonIdx_common (I : MixedInput) (i : Fin (I.D - I.r)) :
    I.taskOfCommonIdx i.val = .common i := by
  unfold taskOfCommonIdx; rw [dite_eq_left i.isLt]

theorem taskOfCommonIdx_exc (I : MixedInput) (e : Fin (I.r + I.n)) (_he : e.val < I.dOff) :
    I.taskOfCommonIdx ((I.D - I.r) + e.val) = .exc e := by
  have hdOff := I.dOff_add_a
  have hDr := I.hDr
  unfold taskOfCommonIdx
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by dsimp only; omega)

/-! ### Part 3: Visit schedule `(v1, v2, v3)` and day-owner map `owner` -/

/-- Visit triple `(v1, v2, v3)` for a unified common-style index `c < D - a`. -/
def commonVisits (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha) (c : Nat) : Nat × Nat × Nat :=
  if h1 : c < I.w then
    (c + 1, I.w + c + 1, 2 * I.w + c + 1)
  else if h2 : c < I.w + I.g then
    let i : Fin I.g := ⟨c - I.w, by omega⟩
    (3 * I.w + i.val + 1, 3 * I.w + I.g + i.val + 1, I.D + I.outerInitOff ha i)
  else if h3 : c - (I.w + I.g) < I.D - I.R then
    let k := c - (I.w + I.g)
    (R.compX[k]'(by rw [R.compX_length]; exact h3),
     I.D + R.compY[k]'(by rw [R.compY_length]; exact h3),
     2 * I.D + R.compY[k]'(by rw [R.compY_length]; exact h3))
  else (0, 0, 0)

/-- Visit triple `(v1, v2, v3)` for any `MixedTask I.D I.r I.n`. -/
def ordVisits (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha) :
    MixedTask I.D I.r I.n → Nat × Nat × Nat
  | .common i => I.commonVisits ha R i.val
  | .exc e =>
      if h0 : e.val < I.dOff then
        I.commonVisits ha R ((I.D - I.r) + e.val)
      else if h1 : e.val < I.r + I.C then
        let m := e.val - I.dOff
        if hg : m < I.G then
          let g : Fin I.G := ⟨m, hg⟩
          let v3 :=
            if g.val < I.u then 3 * I.D + I.q + (g.val + 1)
            else 3 * I.D + I.q + I.H + countLe R.allKeys (R.guardEnd g)
          (I.D + R.guardSrc g, 2 * I.D + R.guardEnd g, v3)
        else if hp : m < I.G + 2 * I.P then
          let i : Fin I.P := ⟨(m - I.G) / 2, by omega⟩
          if (m - I.G) % 2 = 0 then
            (R.pairCol i, 2 * I.D + R.pairPred i, 3 * I.D + (I.q + I.G + I.H + I.P) + (i.val + 1))
          else
            (I.D + R.pairCol i,
             3 * I.D + I.q + I.H + countLe R.allKeys (R.pairPred i),
             3 * I.D + (I.n + I.a + I.C - I.t) + (i.val + 1))
        else
          have hcnt := I.count_identities ha
          have hdOff := I.dOff_add_a
          let j : Fin I.H := ⟨I.a + I.C - 1 - m, by omega⟩
          (I.D + I.crossX ha j,
           3 * I.D + I.q + I.u + (j.val + 1),
           3 * I.D + (I.n + I.a + I.C - I.t + I.P) + (j.val + 1))
      else
        let k := e.val - I.r
        let v2 := 3 * I.D + I.n + I.C + k + 1
        let v3 := 3 * I.D + 2 * I.n + k + 1
        let v1 :=
          if hc1 : k < I.C + I.g then
            2 * I.D + I.outerInitOff ha ⟨k - I.C, by omega⟩
          else if hc2 : k < I.t then
            have hta := I.tail_arith ha
            2 * I.D + I.crossX ha ⟨k - (I.C + I.g), by omega⟩
          else if k < I.t + I.q then
            3 * I.D + (k - I.t) + 1
          else
            3 * I.D + I.a + I.C + (k - I.t) + 1
        (v1, v2, v3)

/-- Row 1 owner (`1 ≤ x ≤ D`). -/
def row1Owner (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha) (x : Nat) :
    MixedTask I.D I.r I.n :=
  if x ≤ 3 * I.w then
    I.taskOfCommonIdx ((x - 1) % I.w)
  else if x ≤ 3 * I.w + 2 * I.g then
    I.taskOfCommonIdx (I.w + (x - 3 * I.w - 1) % I.g)
  else
    match invFin R.pairCol x with
    | some i =>
        have hcnt := I.count_identities ha
        have hdOff := I.dOff_add_a
        have hC := I.C_le_t ha
        have ht := I.t_le_n
        .exc ⟨I.dOff + I.G + 2 * i.val, by omega⟩
    | none =>
        I.taskOfCommonIdx (I.w + I.g + R.compX.idxOf x)

/-- Row 2 owner (`1 ≤ y ≤ D`). -/
def row2Owner (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha) (y : Nat) :
    MixedTask I.D I.r I.n :=
  match invFin R.guardSrc y with
  | some g =>
      have hcnt := I.count_identities ha
      have hdOff := I.dOff_add_a
      have hC := I.C_le_t ha
      have ht := I.t_le_n
      .exc ⟨I.dOff + g.val, by omega⟩
  | none =>
      match invFin (I.outerInitOff ha) y with
      | some k => I.taskOfCommonIdx (I.w + k.val)
      | none =>
          match invFin (I.crossX ha) y with
          | some j =>
              have hcnt := I.count_identities ha
              have hdOff := I.dOff_add_a
              have hC := I.C_le_t ha
              have ht := I.t_le_n
              .exc ⟨I.dOff + (I.a + I.C - 1 - j.val), by omega⟩
          | none =>
              match invFin R.pairCol y with
              | some i =>
                  have hcnt := I.count_identities ha
                  have hdOff := I.dOff_add_a
                  have hC := I.C_le_t ha
                  have ht := I.t_le_n
                  .exc ⟨I.dOff + I.G + 2 * i.val + 1, by omega⟩
              | none =>
                  I.taskOfCommonIdx (I.w + I.g + R.compY.idxOf y)

/-- Row 3 owner (`1 ≤ y ≤ D`). -/
def row3Owner (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha) (y : Nat) :
    MixedTask I.D I.r I.n :=
  match invFin R.guardEnd y with
  | some g =>
      have hcnt := I.count_identities ha
      have hdOff := I.dOff_add_a
      have hC := I.C_le_t ha
      have ht := I.t_le_n
      .exc ⟨I.dOff + g.val, by omega⟩
  | none =>
      match invFin (I.outerInitOff ha) y with
      | some k =>
          have hta := I.tail_arith ha
          have ht := I.t_le_n
          .exc ⟨I.r + I.C + k.val, by omega⟩
      | none =>
          match invFin (I.crossX ha) y with
          | some j =>
              have hta := I.tail_arith ha
              have ht := I.t_le_n
              .exc ⟨I.r + (I.C + I.g) + j.val, by omega⟩
          | none =>
              match invFin R.pairPred y with
              | some i =>
                  have hcnt := I.count_identities ha
                  have hdOff := I.dOff_add_a
                  have hC := I.C_le_t ha
                  have ht := I.t_le_n
                  .exc ⟨I.dOff + I.G + 2 * i.val, by omega⟩
              | none =>
                  I.taskOfCommonIdx (I.w + I.g + R.compY.idxOf y)

/-- Tail owner for offset `pos = day - 3D` (`1 ≤ pos ≤ 3n`). -/
def tailPosOwner (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha) (pos : Nat) :
    MixedTask I.D I.r I.n :=
  have hcnt := I.count_identities ha
  have hdOff := I.dOff_add_a
  have hC := I.C_le_t ha
  have ht := I.t_le_n
  have htq := I.t_add_q_le_n
  have hta := I.tail_arith ha
  have hap := I.a_pos
  if h0 : pos = 0 then
    I.dummyTask
  else if h1 : pos ≤ I.q then
    .exc ⟨I.r + I.t + (pos - 1), by omega⟩
  else if h2 : pos ≤ I.q + I.u then
    .exc ⟨I.dOff + (pos - I.q - 1), by omega⟩
  else if h3 : pos ≤ I.q + I.u + I.H then
    .exc ⟨I.dOff + (I.a + I.C - 1 - (pos - (I.q + I.u) - 1)), by omega⟩
  else if h4 : pos ≤ I.q + I.G + I.H + I.P then
    let keyIdx := pos - (I.q + I.H) - 1
    let y := R.allKeys[keyIdx]'(by rw [R.allKeys_length]; omega)
    match invFin R.guardEnd y with
    | some g => .exc ⟨I.dOff + g.val, by omega⟩
    | none =>
        match invFin R.pairPred y with
        | some i => .exc ⟨I.dOff + I.G + 2 * i.val + 1, by omega⟩
        | none => I.dummyTask
  else if h5 : pos ≤ I.q + I.a + I.C then
    .exc ⟨I.dOff + I.G + 2 * (pos - (I.q + I.G + I.H + I.P) - 1), by omega⟩
  else if h6 : pos ≤ I.n + I.a + I.C - I.t then
    .exc ⟨I.r + I.t + I.q + (pos - (I.q + I.a + I.C) - 1), by omega⟩
  else if h7 : pos ≤ I.n + I.a + I.C - I.t + I.P then
    .exc ⟨I.dOff + I.G + 2 * (pos - (I.n + I.a + I.C - I.t) - 1) + 1, by omega⟩
  else if h8 : pos ≤ I.n + 2 * I.C then
    .exc ⟨I.dOff + (I.a + I.C - 1 - (pos - (I.n + I.a + I.C - I.t + I.P) - 1)), by omega⟩
  else if h9 : pos ≤ 2 * I.n + I.C then
    .exc ⟨I.r + (pos - (I.n + I.C) - 1), by omega⟩
  else if h10 : pos ≤ 3 * I.n then
    .exc ⟨I.r + (pos - 2 * I.n - 1), by omega⟩
  else
    I.dummyTask

/-- Full calendar day-owner function. -/
def ordOwner (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha) (day : Nat) :
    MixedTask I.D I.r I.n :=
  if day ≤ I.D then I.row1Owner ha R day
  else if day ≤ 2 * I.D then I.row2Owner ha R (day - I.D)
  else if day ≤ 3 * I.D then I.row3Owner ha R (day - 2 * I.D)
  else I.tailPosOwner ha R (day - 3 * I.D)

/-! ### Part 4: Disjointness lemmas for `outerInitOff` and `crossX` -/

theorem outerInitOff_inj (I : MixedInput) (ha : I.a < 2 * I.t) {k1 k2 : Fin I.g}
    (h : I.outerInitOff ha k1 = I.outerInitOff ha k2) : k1 = k2 := by
  have hr := I.skipCross_injective ha h
  unfold outerInitRank at hr
  by_cases h1 : k1.val < I.z <;> by_cases h2 : k2.val < I.z
  · rw [ite_eq_left h1, ite_eq_left h2] at hr; exact Fin.ext (by omega)
  · rw [ite_eq_left h1, ite_eq_right h2] at hr; omega
  · rw [ite_eq_right h1, ite_eq_left h2] at hr; omega
  · rw [ite_eq_right h1, ite_eq_right h2] at hr; exact Fin.ext (by omega)

theorem crossX_inj (I : MixedInput) (ha : I.a < 2 * I.t) {j1 j2 : Fin I.H}
    (h : I.crossX ha j1 = I.crossX ha j2) : j1 = j2 := by
  by_cases hlt : j1.val < j2.val
  · have := I.crossX_strict ha j1 j2 hlt; omega
  · by_cases hgt : j2.val < j1.val
    · have := I.crossX_strict ha j2 j1 hgt; omega
    · exact Fin.ext (by omega)

theorem outerInitOff_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (k : Fin I.g) :
    1 ≤ I.outerInitOff ha k ∧ I.outerInitOff ha k ≤ I.G + I.g + I.H ∧ I.outerInitOff ha k < I.D := by
  have hlt := I.outerInitRank_lt ha k
  have hsk := I.skipCross_bounds ha (I.outerInitRank ha k)
  have h2a := I.G_add_g_add_H_le_two_a ha
  have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
  unfold outerInitOff; omega

theorem crossX_pos_le_D (I : MixedInput) (ha : I.a < 2 * I.t) (j : Fin I.H) :
    1 ≤ I.crossX ha j ∧ I.crossX ha j ≤ I.D := by
  have hcb := (I.crossX_bounds ha j).2
  have hpos : 1 ≤ I.crossX ha j := by unfold crossX; omega
  omega

theorem outerInitOff_ne_crossX (I : MixedInput) (ha : I.a < 2 * I.t) (k : Fin I.g) (j : Fin I.H) :
    I.outerInitOff ha k ≠ I.crossX ha j :=
  I.skipCross_ne_crossX ha (I.outerInitRank ha k) j

/-! ### Part 4b: Clean per-list evaluators for `tailPosOwner` -/

theorem tailPosOwner_list1 (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {pos : Nat} (h0 : 0 < pos) (h1 : pos ≤ I.q) :
    I.tailPosOwner ha R pos = .exc ⟨I.r + I.t + (pos - 1), by have := I.t_add_q_le_n; omega⟩ := by
  unfold tailPosOwner; rw [dite_eq_right (by omega : ¬ pos = 0), dite_eq_left h1]

theorem tailPosOwner_list2a (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {pos : Nat} (h1 : I.q < pos) (h2 : pos ≤ I.q + I.u) :
    I.tailPosOwner ha R pos = .exc ⟨I.dOff + (pos - I.q - 1), by
      have := I.dOff_add_a; have := (I.count_identities ha).1; have := (I.count_identities ha).2.2.2.2.1; have := I.C_le_t ha; have := I.t_le_n; omega⟩ := by
  unfold tailPosOwner; rw [dite_eq_right (by omega : ¬ pos = 0), dite_eq_right (by omega : ¬ pos ≤ I.q), dite_eq_left h2]

theorem tailPosOwner_list2b (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {pos : Nat} (h1 : I.q + I.u < pos) (h2 : pos ≤ I.q + I.u + I.H) :
    I.tailPosOwner ha R pos = .exc ⟨I.dOff + (I.a + I.C - 1 - (pos - (I.q + I.u) - 1)), by
      have := I.dOff_add_a; have := I.a_pos; have := I.C_le_t ha; have := I.t_le_n; omega⟩ := by
  unfold tailPosOwner
  rw [dite_eq_right (by omega : ¬ pos = 0), dite_eq_right (by omega : ¬ pos ≤ I.q), dite_eq_right (by omega : ¬ pos ≤ I.q + I.u), dite_eq_left h2]

theorem tailPosOwner_list3_guard (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (g : Fin I.G) (hu : I.u ≤ g.val) :
    I.tailPosOwner ha R (I.q + I.H + countLe R.allKeys (R.guardEnd g)) =
      .exc ⟨I.dOff + g.val, by have := I.dOff_add_a; have := (I.count_identities ha).2.2.2.2.1; have := I.C_le_t ha; have := I.t_le_n; omega⟩ := by
  have hmem : R.guardEnd g ∈ R.allKeys := (R.mem_allKeys_iff _).mpr (Or.inl ⟨g, rfl⟩)
  have hcl := I.countLe_allKeys_bounds ha R hmem (R.guardEnd_gt_u g hu)
  let pos := I.q + I.H + countLe R.allKeys (R.guardEnd g)
  have hp0 : ¬ pos = 0 := by dsimp only [pos]; omega
  have hp1 : ¬ pos ≤ I.q := by dsimp only [pos]; omega
  have hp2 : ¬ pos ≤ I.q + I.u := by dsimp only [pos]; omega
  have hp3 : ¬ pos ≤ I.q + I.u + I.H := by dsimp only [pos]; omega
  have hp4 : pos ≤ I.q + I.G + I.H + I.P := by dsimp only [pos]; omega
  unfold tailPosOwner
  rw [dite_eq_right hp0, dite_eq_right hp1, dite_eq_right hp2, dite_eq_right hp3, dite_eq_left hp4]
  have hcongr : ∀ {a b : Nat} (h1 : a < R.allKeys.length) (h2 : b < R.allKeys.length),
      a = b → R.allKeys[a]'h1 = R.allKeys[b]'h2 := by intro a b _ _ h; subst h; rfl
  have hget : R.allKeys[pos - (I.q + I.H) - 1]'(by rw [R.allKeys_length]; dsimp only [pos]; omega) = R.guardEnd g :=
    (hcongr _ (by rw [R.allKeys_length]; omega) (by dsimp only [pos]; omega)).trans (hcl.2.2 _)
  dsimp only; rw [hget, invFin_eq_some R.guardEnd_inj g]

theorem tailPosOwner_list3_pair (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (i : Fin I.P) :
    I.tailPosOwner ha R (I.q + I.H + countLe R.allKeys (R.pairPred i)) =
      .exc ⟨I.dOff + I.G + 2 * i.val + 1, by have := I.dOff_add_a; have := (I.count_identities ha).2.2.2.2.1; have := I.C_le_t ha; have := I.t_le_n; omega⟩ := by
  have hmem : R.pairPred i ∈ R.allKeys := (R.mem_allKeys_iff _).mpr (Or.inr ⟨i, rfl⟩)
  have hcl := I.countLe_allKeys_bounds ha R hmem (R.pairPred_gt_u i)
  let pos := I.q + I.H + countLe R.allKeys (R.pairPred i)
  have hp0 : ¬ pos = 0 := by dsimp only [pos]; omega
  have hp1 : ¬ pos ≤ I.q := by dsimp only [pos]; omega
  have hp2 : ¬ pos ≤ I.q + I.u := by dsimp only [pos]; omega
  have hp3 : ¬ pos ≤ I.q + I.u + I.H := by dsimp only [pos]; omega
  have hp4 : pos ≤ I.q + I.G + I.H + I.P := by dsimp only [pos]; omega
  unfold tailPosOwner
  rw [dite_eq_right hp0, dite_eq_right hp1, dite_eq_right hp2, dite_eq_right hp3, dite_eq_left hp4]
  have hcongr : ∀ {a b : Nat} (h1 : a < R.allKeys.length) (h2 : b < R.allKeys.length),
      a = b → R.allKeys[a]'h1 = R.allKeys[b]'h2 := by intro a b _ _ h; subst h; rfl
  have hget : R.allKeys[pos - (I.q + I.H) - 1]'(by rw [R.allKeys_length]; dsimp only [pos]; omega) = R.pairPred i :=
    (hcongr _ (by rw [R.allKeys_length]; omega) (by dsimp only [pos]; omega)).trans (hcl.2.2 _)
  dsimp only; rw [hget, invFin_eq_none (fun g heq => R.pairPred_ne_guardEnd i g heq.symm),
      invFin_eq_some R.pairPred_inj i]

theorem tailPosOwner_list4 (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {pos : Nat} (h1 : I.q + I.G + I.H + I.P < pos) (h2 : pos ≤ I.q + I.a + I.C) :
    I.tailPosOwner ha R pos = .exc ⟨I.dOff + I.G + 2 * (pos - (I.q + I.G + I.H + I.P) - 1), by
      have := I.dOff_add_a; have := (I.count_identities ha).2.2.2.2.1; have := I.C_le_t ha; have := I.t_le_n; omega⟩ := by
  have huG : I.u ≤ I.G := (I.count_identities ha).1
  unfold tailPosOwner
  rw [dite_eq_right (by omega : ¬ pos = 0), dite_eq_right (by omega : ¬ pos ≤ I.q), dite_eq_right (by omega : ¬ pos ≤ I.q + I.u),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.u + I.H), dite_eq_right (by omega : ¬ pos ≤ I.q + I.G + I.H + I.P),
      dite_eq_left h2]

theorem tailPosOwner_list5 (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {pos : Nat} (h1 : I.q + I.a + I.C < pos) (h2 : pos ≤ I.n + I.a + I.C - I.t) :
    I.tailPosOwner ha R pos = .exc ⟨I.r + I.t + I.q + (pos - (I.q + I.a + I.C) - 1), by
      have := I.t_add_q_le_n; omega⟩ := by
  have hcnt := I.count_identities ha
  unfold tailPosOwner
  rw [dite_eq_right (by omega : ¬ pos = 0), dite_eq_right (by omega : ¬ pos ≤ I.q), dite_eq_right (by omega : ¬ pos ≤ I.q + I.u),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.u + I.H), dite_eq_right (by omega : ¬ pos ≤ I.q + I.G + I.H + I.P),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.a + I.C), dite_eq_left h2]

theorem tailPosOwner_list6a (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {pos : Nat} (h1 : I.n + I.a + I.C - I.t < pos) (h2 : pos ≤ I.n + I.a + I.C - I.t + I.P) :
    I.tailPosOwner ha R pos = .exc ⟨I.dOff + I.G + 2 * (pos - (I.n + I.a + I.C - I.t) - 1) + 1, by
      have := I.dOff_add_a; have := (I.count_identities ha).2.2.2.2.1; have := I.C_le_t ha; have := I.t_le_n; omega⟩ := by
  have hcnt := I.count_identities ha
  have htq := I.t_add_q_le_n
  unfold tailPosOwner
  rw [dite_eq_right (by omega : ¬ pos = 0), dite_eq_right (by omega : ¬ pos ≤ I.q), dite_eq_right (by omega : ¬ pos ≤ I.q + I.u),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.u + I.H), dite_eq_right (by omega : ¬ pos ≤ I.q + I.G + I.H + I.P),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.a + I.C), dite_eq_right (by omega : ¬ pos ≤ I.n + I.a + I.C - I.t),
      dite_eq_left h2]

theorem tailPosOwner_list6b (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {pos : Nat} (h1 : I.n + I.a + I.C - I.t + I.P < pos) (h2 : pos ≤ I.n + 2 * I.C) :
    I.tailPosOwner ha R pos = .exc ⟨I.dOff + (I.a + I.C - 1 - (pos - (I.n + I.a + I.C - I.t + I.P) - 1)), by
      have := I.dOff_add_a; have := I.a_pos; have := I.C_le_t ha; have := I.t_le_n; omega⟩ := by
  have hcnt := I.count_identities ha
  have htq := I.t_add_q_le_n
  unfold tailPosOwner
  rw [dite_eq_right (by omega : ¬ pos = 0), dite_eq_right (by omega : ¬ pos ≤ I.q), dite_eq_right (by omega : ¬ pos ≤ I.q + I.u),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.u + I.H), dite_eq_right (by omega : ¬ pos ≤ I.q + I.G + I.H + I.P),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.a + I.C), dite_eq_right (by omega : ¬ pos ≤ I.n + I.a + I.C - I.t),
      dite_eq_right (by omega : ¬ pos ≤ I.n + I.a + I.C - I.t + I.P), dite_eq_left h2]

theorem tailPosOwner_list7a (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {pos : Nat} (h1 : I.n + 2 * I.C < pos) (h2 : pos ≤ 2 * I.n + I.C) :
    I.tailPosOwner ha R pos = .exc ⟨I.r + (pos - (I.n + I.C) - 1), by omega⟩ := by
  have hcnt := I.count_identities ha
  have htq := I.t_add_q_le_n
  have hta := (I.tail_arith ha).2.1
  unfold tailPosOwner
  rw [dite_eq_right (by omega : ¬ pos = 0), dite_eq_right (by omega : ¬ pos ≤ I.q), dite_eq_right (by omega : ¬ pos ≤ I.q + I.u),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.u + I.H), dite_eq_right (by omega : ¬ pos ≤ I.q + I.G + I.H + I.P),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.a + I.C), dite_eq_right (by omega : ¬ pos ≤ I.n + I.a + I.C - I.t),
      dite_eq_right (by omega : ¬ pos ≤ I.n + I.a + I.C - I.t + I.P), dite_eq_right (by omega : ¬ pos ≤ I.n + 2 * I.C),
      dite_eq_left h2]

theorem tailPosOwner_list7b (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    {pos : Nat} (h1 : 2 * I.n + I.C < pos) (h2 : pos ≤ 3 * I.n) :
    I.tailPosOwner ha R pos = .exc ⟨I.r + (pos - 2 * I.n - 1), by omega⟩ := by
  have hcnt := I.count_identities ha
  have htq := I.t_add_q_le_n
  have hC := I.C_le_t ha
  have ht := I.t_le_n
  have hta := (I.tail_arith ha).2.1
  unfold tailPosOwner
  rw [dite_eq_right (by omega : ¬ pos = 0), dite_eq_right (by omega : ¬ pos ≤ I.q), dite_eq_right (by omega : ¬ pos ≤ I.q + I.u),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.u + I.H), dite_eq_right (by omega : ¬ pos ≤ I.q + I.G + I.H + I.P),
      dite_eq_right (by omega : ¬ pos ≤ I.q + I.a + I.C), dite_eq_right (by omega : ¬ pos ≤ I.n + I.a + I.C - I.t),
      dite_eq_right (by omega : ¬ pos ≤ I.n + I.a + I.C - I.t + I.P), dite_eq_right (by omega : ¬ pos ≤ I.n + 2 * I.C),
      dite_eq_right (by omega : ¬ pos ≤ 2 * I.n + I.C), dite_eq_left h2]

/-! ### Part 5: Owner verification by task family -/

theorem owner_commonVisits (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (c : Nat) (hc : c < I.D - I.a) :
    let v := I.commonVisits ha R c
    I.ordOwner ha R v.1 = I.taskOfCommonIdx c ∧
    I.ordOwner ha R v.2.1 = I.taskOfCommonIdx c ∧
    I.ordOwner ha R v.2.2 = I.taskOfCommonIdx c := by
  have hcnt := I.count_identities ha
  have hta := I.tail_arith ha
  have h2a := I.G_add_g_add_H_le_two_a ha
  have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
  unfold commonVisits
  by_cases h1 : c < I.w
  · rw [dite_eq_left h1]; dsimp only
    have h3w : 3 * I.w < I.D := by omega
    have hm1 : (c + 1 - 1) % I.w = c := by rw [Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt h1
    have hm2 : (I.w + c + 1 - 1) % I.w = c := by
      rw [Nat.add_sub_cancel, Nat.add_mod_left]; exact Nat.mod_eq_of_lt h1
    have hm3 : (2 * I.w + c + 1 - 1) % I.w = c := by
      rw [Nat.add_sub_cancel, show 2 * I.w + c = c + I.w * 2 by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt h1
    refine ⟨?_, ?_, ?_⟩ <;> (unfold ordOwner row1Owner; rw [ite_eq_left (by omega), ite_eq_left (by omega)])
    · rw [hm1]
    · rw [hm2]
    · rw [hm3]
  · rw [dite_eq_right h1]
    by_cases h2 : c < I.w + I.g
    · rw [dite_eq_left h2]; dsimp only
      let i : Fin I.g := ⟨c - I.w, by omega⟩
      have h3w2g : 3 * I.w + 2 * I.g < I.D := by omega
      have hob := I.outerInitOff_bounds ha i
      have hm1 : (3 * I.w + i.val + 1 - 3 * I.w - 1) % I.g = i.val := by
        have : 3 * I.w + i.val + 1 - 3 * I.w - 1 = i.val := by omega
        rw [this]; exact Nat.mod_eq_of_lt i.isLt
      have hm2 : (3 * I.w + I.g + i.val + 1 - 3 * I.w - 1) % I.g = i.val := by
        have : 3 * I.w + I.g + i.val + 1 - 3 * I.w - 1 = I.g + i.val := by omega
        rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt i.isLt
      refine ⟨?_, ?_, ?_⟩
      · unfold ordOwner row1Owner
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hm1]
        exact congrArg I.taskOfCommonIdx (by dsimp only [i]; omega)
      · unfold ordOwner row1Owner
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hm2]
        exact congrArg I.taskOfCommonIdx (by dsimp only [i]; omega)
      · unfold ordOwner row2Owner
        rw [ite_eq_right (by dsimp only [i] at hob; omega),
            ite_eq_left (by dsimp only [i] at hob; omega), Nat.add_sub_cancel_left]
        rw [invFin_eq_none (fun g => R.guardSrc_ne_outer g i),
            invFin_eq_some (fun _ _ h => I.outerInitOff_inj ha h) i]
        exact congrArg I.taskOfCommonIdx (by dsimp only [i]; omega)
    · rw [dite_eq_right h2]
      have h3 : c - (I.w + I.g) < I.D - I.R := by omega
      rw [dite_eq_left h3]; dsimp only
      have hkx : c - (I.w + I.g) < R.compX.length := by rw [R.compX_length]; exact h3
      have hky : c - (I.w + I.g) < R.compY.length := by rw [R.compY_length]; exact h3
      have hmx := R.compX_mem _ (List.getElem_mem hkx)
      have hmy := R.compY_mem _ (List.getElem_mem hky)
      have hix : R.compX.idxOf (R.compX[c - (I.w + I.g)]'hkx) = c - (I.w + I.g) :=
        getElem_indexOf_eq (R.compX_pairwise_lt.imp (fun h => Nat.ne_of_lt h)) hkx
      have hiy : R.compY.idxOf (R.compY[c - (I.w + I.g)]'hky) = c - (I.w + I.g) :=
        getElem_indexOf_eq (R.compY_pairwise_lt.imp (fun h => Nat.ne_of_lt h)) hky
      refine ⟨?_, ?_, ?_⟩
      · unfold ordOwner row1Owner
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            invFin_eq_none (fun i heq => hmx.2.2 i heq.symm), hix]
        exact congrArg I.taskOfCommonIdx (by omega)
      · unfold ordOwner row2Owner
        rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
            invFin_eq_none (fun g heq => hmy.2.2.1 g heq.symm),
            invFin_eq_none (fun o heq => hmy.2.2.2.1 o heq.symm),
            invFin_eq_none (fun j heq => hmy.2.2.2.2.1 j heq.symm),
            invFin_eq_none (fun i heq => hmy.2.2.2.2.2.1 i heq.symm), hiy]
        exact congrArg I.taskOfCommonIdx (by omega)
      · unfold ordOwner row3Owner
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
            invFin_eq_none (fun g heq => hmy.2.2.2.2.2.2.1 g heq.symm),
            invFin_eq_none (fun o heq => hmy.2.2.2.1 o heq.symm),
            invFin_eq_none (fun j heq => hmy.2.2.2.2.1 j heq.symm),
            invFin_eq_none (fun i heq => hmy.2.2.2.2.2.2.2 i heq.symm), hiy]
        exact congrArg I.taskOfCommonIdx (by omega)

theorem owner_guard (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (e : Fin (I.r + I.n)) (hge : I.dOff ≤ e.val) (hg : e.val - I.dOff < I.G) :
    let v := I.ordVisits ha R (.exc e)
    I.ordOwner ha R v.1 = .exc e ∧
    I.ordOwner ha R v.2.1 = .exc e ∧
    I.ordOwner ha R v.2.2 = .exc e := by
  have hcnt := I.count_identities ha
  have hdOff := I.dOff_add_a
  have hlt : e.val < I.r + I.C := by omega
  unfold ordVisits; dsimp only
  rw [dite_eq_right (by omega : ¬ e.val < I.dOff), dite_eq_left hlt, dite_eq_left hg]; dsimp only
  let g : Fin I.G := ⟨e.val - I.dOff, hg⟩
  have hsb := R.guardSrc_bounds g
  have heb := R.guardEnd_bounds g
  refine ⟨?_, ?_, ?_⟩
  · unfold ordOwner row2Owner
    rw [ite_eq_right (by dsimp only [g] at hsb; omega), ite_eq_left (by dsimp only [g] at hsb; omega),
        Nat.add_sub_cancel_left, invFin_eq_some R.guardSrc_inj g]
    exact congrArg MixedTask.exc (Fin.ext (by dsimp only [g]; omega))
  · unfold ordOwner row3Owner
    rw [ite_eq_right (by dsimp only [g] at heb; omega), ite_eq_right (by dsimp only [g] at heb; omega),
        ite_eq_left (by dsimp only [g] at heb; omega), Nat.add_sub_cancel_left, invFin_eq_some R.guardEnd_inj g]
    exact congrArg MixedTask.exc (Fin.ext (by dsimp only [g]; omega))
  · by_cases hu : g.val < I.u
    · rw [ite_eq_left hu]
      unfold ordOwner
      rw [ite_eq_right (by dsimp only [g] at hu ⊢; omega),
          ite_eq_right (by dsimp only [g] at hu ⊢; omega),
          ite_eq_right (by dsimp only [g] at hu ⊢; omega),
          show 3 * I.D + I.q + (e.val - I.dOff + 1) - 3 * I.D = I.q + (e.val - I.dOff + 1) by omega,
          I.tailPosOwner_list2a ha R (by omega) (by dsimp only [g] at hu; omega)]
      exact congrArg MixedTask.exc (Fin.ext (by dsimp only; omega))
    · rw [ite_eq_right hu]
      have hmem_k : R.guardEnd g ∈ R.allKeys := (R.mem_allKeys_iff _).mpr (Or.inl ⟨g, rfl⟩)
      have hcl := I.countLe_allKeys_bounds ha R hmem_k (R.guardEnd_gt_u g (by omega))
      unfold ordOwner
      rw [ite_eq_right (by dsimp only [g] at hcl ⊢; omega),
          ite_eq_right (by dsimp only [g] at hcl ⊢; omega),
          ite_eq_right (by dsimp only [g] at hcl ⊢; omega),
          show 3 * I.D + I.q + I.H + countLe R.allKeys (R.guardEnd g) - 3 * I.D =
            I.q + I.H + countLe R.allKeys (R.guardEnd g) by omega,
          I.tailPosOwner_list3_guard ha R g (by omega)]
      exact congrArg MixedTask.exc (Fin.ext (by dsimp only [g]; omega))

theorem owner_pair (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (e : Fin (I.r + I.n)) (hge : I.dOff + I.G ≤ e.val) (hp : e.val - I.dOff < I.G + 2 * I.P) :
    let v := I.ordVisits ha R (.exc e)
    I.ordOwner ha R v.1 = .exc e ∧
    I.ordOwner ha R v.2.1 = .exc e ∧
    I.ordOwner ha R v.2.2 = .exc e := by
  have hcnt := I.count_identities ha
  have hdOff := I.dOff_add_a
  have hlt : e.val < I.r + I.C := by omega
  unfold ordVisits; dsimp only
  rw [dite_eq_right (by omega : ¬ e.val < I.dOff), dite_eq_left hlt,
      dite_eq_right (by omega : ¬ e.val - I.dOff < I.G), dite_eq_left hp]
  let i : Fin I.P := ⟨(e.val - I.dOff - I.G) / 2, by omega⟩
  have hcb := R.pairCol_bounds i
  have hpb := R.pairPred_bounds i
  by_cases hev : (e.val - I.dOff - I.G) % 2 = 0
  · rw [ite_eq_left hev]; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · unfold ordOwner row1Owner
      rw [ite_eq_left (by dsimp only [i] at hcb; omega),
          ite_eq_right (by dsimp only [i] at hcb; omega),
          ite_eq_right (by dsimp only [i] at hcb; omega),
          invFin_eq_some R.pairCol_inj i]
      exact congrArg MixedTask.exc (Fin.ext (by dsimp only [i]; omega))
    · unfold ordOwner row3Owner
      rw [ite_eq_right (by dsimp only [i] at hpb; omega),
          ite_eq_right (by dsimp only [i] at hpb; omega),
          ite_eq_left (by dsimp only [i] at hpb; omega), Nat.add_sub_cancel_left,
          invFin_eq_none (fun g heq => R.pairPred_ne_guardEnd i g heq.symm),
          invFin_eq_none (fun k heq => R.pairPred_ne_outer i k heq.symm),
          invFin_eq_none (fun j heq => R.pairPred_ne_cross i j heq.symm),
          invFin_eq_some R.pairPred_inj i]
      exact congrArg MixedTask.exc (Fin.ext (by dsimp only [i]; omega))
    · unfold ordOwner
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show 3 * I.D + (I.q + I.G + I.H + I.P) + (i.val + 1) - 3 * I.D =
            (I.q + I.G + I.H + I.P) + (i.val + 1) by omega,
          I.tailPosOwner_list4 ha R (by omega) (by dsimp only [i]; omega)]
      exact congrArg MixedTask.exc (Fin.ext (by dsimp only [i]; omega))
  · rw [ite_eq_right hev]; dsimp only
    have hmem_k : R.pairPred i ∈ R.allKeys := (R.mem_allKeys_iff _).mpr (Or.inr ⟨i, rfl⟩)
    have hcl := I.countLe_allKeys_bounds ha R hmem_k (R.pairPred_gt_u i)
    refine ⟨?_, ?_, ?_⟩
    · unfold ordOwner row2Owner
      rw [ite_eq_right (by dsimp only [i] at hcb; omega),
          ite_eq_left (by dsimp only [i] at hcb; omega), Nat.add_sub_cancel_left,
          invFin_eq_none (fun g heq => R.pairCol_ne_guardSrc i g heq.symm),
          invFin_eq_none (fun k heq => R.pairCol_ne_outer i k heq.symm),
          invFin_eq_none (fun j heq => R.pairCol_ne_cross i j heq.symm),
          invFin_eq_some R.pairCol_inj i]
      exact congrArg MixedTask.exc (Fin.ext (by dsimp only [i]; omega))
    · unfold ordOwner
      rw [ite_eq_right (by dsimp only [i] at hcl ⊢; omega),
          ite_eq_right (by dsimp only [i] at hcl ⊢; omega),
          ite_eq_right (by dsimp only [i] at hcl ⊢; omega),
          show 3 * I.D + I.q + I.H + countLe R.allKeys (R.pairPred i) - 3 * I.D =
            I.q + I.H + countLe R.allKeys (R.pairPred i) by omega,
          I.tailPosOwner_list3_pair ha R i]
      exact congrArg MixedTask.exc (Fin.ext (by dsimp only [i]; omega))
    · unfold ordOwner
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show 3 * I.D + (I.n + I.a + I.C - I.t) + (i.val + 1) - 3 * I.D =
            (I.n + I.a + I.C - I.t) + (i.val + 1) by omega,
          I.tailPosOwner_list6a ha R (by omega) (by dsimp only [i]; omega)]
      exact congrArg MixedTask.exc (Fin.ext (by dsimp only [i]; omega))

theorem owner_cross (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (e : Fin (I.r + I.n)) (hge : I.dOff + I.G + 2 * I.P ≤ e.val) (hlt : e.val < I.r + I.C) :
    let v := I.ordVisits ha R (.exc e)
    I.ordOwner ha R v.1 = .exc e ∧
    I.ordOwner ha R v.2.1 = .exc e ∧
    I.ordOwner ha R v.2.2 = .exc e := by
  have hcnt := I.count_identities ha
  have hdOff := I.dOff_add_a
  have hta2 := (I.tail_arith ha).2.1
  unfold ordVisits; dsimp only
  rw [dite_eq_right (by omega : ¬ e.val < I.dOff), dite_eq_left hlt,
      dite_eq_right (by omega : ¬ e.val - I.dOff < I.G),
      dite_eq_right (by omega : ¬ e.val - I.dOff < I.G + 2 * I.P)]; dsimp only
  let j : Fin I.H := ⟨I.a + I.C - 1 - (e.val - I.dOff), by omega⟩
  have hxb := I.crossX_pos_le_D ha j
  refine ⟨?_, ?_, ?_⟩
  · unfold ordOwner row2Owner
    rw [ite_eq_right (by dsimp only [j] at hxb; omega),
        ite_eq_left (by dsimp only [j] at hxb; omega), Nat.add_sub_cancel_left,
        invFin_eq_none (fun g => R.guardSrc_ne_cross g j),
        invFin_eq_none (fun k => I.outerInitOff_ne_crossX ha k j),
        invFin_eq_some (fun _ _ h => I.crossX_inj ha h) j]
    exact congrArg MixedTask.exc (Fin.ext (by dsimp only [j]; omega))
  · unfold ordOwner
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show 3 * I.D + I.q + I.u + (j.val + 1) - 3 * I.D = I.q + I.u + (j.val + 1) by omega,
        I.tailPosOwner_list2b ha R (by omega) (by dsimp only [j]; omega)]
    exact congrArg MixedTask.exc (Fin.ext (by dsimp only [j]; omega))
  · unfold ordOwner
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show 3 * I.D + (I.n + I.a + I.C - I.t + I.P) + (j.val + 1) - 3 * I.D =
          (I.n + I.a + I.C - I.t + I.P) + (j.val + 1) by omega,
        I.tailPosOwner_list6b ha R (by omega) (by dsimp only [j]; omega)]
    exact congrArg MixedTask.exc (Fin.ext (by dsimp only [j]; omega))

theorem owner_outer (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (e : Fin (I.r + I.n)) (hge : I.r + I.C ≤ e.val) :
    let v := I.ordVisits ha R (.exc e)
    I.ordOwner ha R v.1 = .exc e ∧
    I.ordOwner ha R v.2.1 = .exc e ∧
    I.ordOwner ha R v.2.2 = .exc e := by
  have hdOff := I.dOff_add_a
  have ht := I.t_le_n
  have htq := I.t_add_q_le_n
  have hC := I.C_le_t ha
  have hCgH := (I.tail_arith ha).2.2.2.2.2.2.2.2
  unfold ordVisits; dsimp only
  rw [dite_eq_right (by omega : ¬ e.val < I.dOff), dite_eq_right (by omega : ¬ e.val < I.r + I.C)]
  dsimp only
  have hk_ge : I.C ≤ e.val - I.r := by omega
  have hk_lt : e.val - I.r < I.n := by have := e.isLt; omega
  refine ⟨?_, ?_, ?_⟩
  · by_cases hc1 : e.val - I.r < I.C + I.g
    · rw [dite_eq_left hc1]
      let i : Fin I.g := ⟨e.val - I.r - I.C, by omega⟩
      have hob := I.outerInitOff_bounds ha i
      unfold ordOwner row3Owner
      rw [ite_eq_right (by dsimp only [i] at hob; omega),
          ite_eq_right (by dsimp only [i] at hob; omega),
          ite_eq_left (by dsimp only [i] at hob; omega), Nat.add_sub_cancel_left,
          invFin_eq_none (fun g => R.guardEnd_ne_outer g i),
          invFin_eq_some (fun _ _ h => I.outerInitOff_inj ha h) i]
      exact congrArg MixedTask.exc (Fin.ext (by dsimp only [i]; omega))
    · rw [dite_eq_right hc1]
      by_cases hc2 : e.val - I.r < I.t
      · rw [dite_eq_left hc2]
        let j : Fin I.H := ⟨e.val - I.r - (I.C + I.g), by omega⟩
        have hxb := I.crossX_pos_le_D ha j
        unfold ordOwner row3Owner
        rw [ite_eq_right (by dsimp only [j] at hxb; omega),
            ite_eq_right (by dsimp only [j] at hxb; omega),
            ite_eq_left (by dsimp only [j] at hxb; omega), Nat.add_sub_cancel_left,
            invFin_eq_none (fun g => R.guardEnd_ne_cross g j),
            invFin_eq_none (fun o => I.outerInitOff_ne_crossX ha o j),
            invFin_eq_some (fun _ _ h => I.crossX_inj ha h) j]
        exact congrArg MixedTask.exc (Fin.ext (by dsimp only [j]; omega))
      · rw [dite_eq_right hc2]
        by_cases hc3 : e.val - I.r < I.t + I.q
        · rw [ite_eq_left hc3]
          unfold ordOwner
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              show 3 * I.D + (e.val - I.r - I.t) + 1 - 3 * I.D = (e.val - I.r - I.t) + 1 by omega,
              I.tailPosOwner_list1 ha R (by omega) (by omega)]
          exact congrArg MixedTask.exc (Fin.ext (by dsimp only; omega))
        · rw [ite_eq_right hc3]
          unfold ordOwner
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              show 3 * I.D + I.a + I.C + (e.val - I.r - I.t) + 1 - 3 * I.D =
                I.a + I.C + (e.val - I.r - I.t) + 1 by omega,
              I.tailPosOwner_list5 ha R (by omega) (by omega)]
          exact congrArg MixedTask.exc (Fin.ext (by dsimp only; omega))
  · unfold ordOwner
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show 3 * I.D + I.n + I.C + (e.val - I.r) + 1 - 3 * I.D = I.n + I.C + (e.val - I.r) + 1 by omega,
        I.tailPosOwner_list7a ha R (by omega) (by omega)]
    exact congrArg MixedTask.exc (Fin.ext (by dsimp only; omega))
  · unfold ordOwner
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show 3 * I.D + 2 * I.n + (e.val - I.r) + 1 - 3 * I.D = 2 * I.n + (e.val - I.r) + 1 by omega,
        I.tailPosOwner_list7b ha R (by omega) (by omega)]
    exact congrArg MixedTask.exc (Fin.ext (by dsimp only; omega))

/-! ### Part 6: Gap validity by task family -/

theorem valid_commonVisits (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (c d : Nat) (hc : c < I.D - I.a) (hd : I.D ≤ d) :
    let v := I.commonVisits ha R c
    (0 < v.1 ∧ v.1 ≤ d) ∧ (v.1 < v.2.1 ∧ v.2.1 ≤ v.1 + d) ∧ (v.2.1 < v.2.2 ∧ v.2.2 ≤ v.2.1 + d) := by
  have hcnt := I.count_identities ha
  have hta := I.tail_arith ha
  have h2a := I.G_add_g_add_H_le_two_a ha
  have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
  unfold commonVisits
  by_cases h1 : c < I.w
  · rw [dite_eq_left h1]; dsimp only; omega
  · rw [dite_eq_right h1]
    by_cases h2 : c < I.w + I.g
    · rw [dite_eq_left h2]; dsimp only
      let i : Fin I.g := ⟨c - I.w, by omega⟩
      have hob := I.outerInitOff_bounds ha i
      have hole := I.outerInitOff_le ha i
      dsimp only [i] at hob hole; omega
    · rw [dite_eq_right h2]
      have h3 : c - (I.w + I.g) < I.D - I.R := by omega
      rw [dite_eq_left h3]; dsimp only
      let k : Fin (I.D - I.R) := ⟨c - (I.w + I.g), h3⟩
      have hmx := R.compX_mem _ (List.getElem_mem (by rw [R.compX_length]; exact k.isLt))
      have hmy := R.compY_mem _ (List.getElem_mem (by rw [R.compY_length]; exact k.isLt))
      have hdom := R.comp_dom k
      dsimp only [k] at hmx hmy hdom; omega

private theorem D_add_S_le_dVal (I : MixedInput) (ha : I.a < 2 * I.t)
    (e : Fin (I.r + I.n)) (hge : I.dOff ≤ e.val) (hm_lt : e.val - I.dOff < I.a + I.C) :
    I.D + I.S ⟨e.val - I.dOff, hm_lt⟩ ha ≤ I.dVal e := by
  have hgtD := I.hd_gt_D e
  unfold S s; dsimp only
  have hfin : (⟨I.dOff + (e.val - I.dOff), by have := e.isLt; omega⟩ : Fin (I.r + I.n)) = e :=
    Fin.ext (by dsimp only; omega)
  rw [hfin]; omega

theorem valid_guard (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (e : Fin (I.r + I.n)) (hge : I.dOff ≤ e.val) (hg : e.val - I.dOff < I.G) :
    let v := I.ordVisits ha R (.exc e)
    let d := I.dVal e
    (0 < v.1 ∧ v.1 ≤ d) ∧ (v.1 < v.2.1 ∧ v.2.1 ≤ v.1 + d) ∧ (v.2.1 < v.2.2 ∧ v.2.2 ≤ v.2.1 + d) := by
  have hcnt := I.count_identities ha
  have hdOff := I.dOff_add_a
  have hC := I.C_le_t ha
  have ht := I.t_le_n
  have hgtD := I.hd_gt_D e
  have hlt : e.val < I.r + I.C := by omega
  unfold ordVisits; dsimp only
  rw [dite_eq_right (by omega : ¬ e.val < I.dOff), dite_eq_left hlt, dite_eq_left hg]; dsimp only
  let g : Fin I.G := ⟨e.val - I.dOff, hg⟩
  have hm_lt : e.val - I.dOff < I.a + I.C := by omega
  have hs_le_d : I.D + I.s ⟨I.dOff + (e.val - I.dOff), by omega⟩ ≤ I.dVal e := by
    unfold s; dsimp only
    have hfin : (⟨I.dOff + (e.val - I.dOff), by omega⟩ : Fin (I.r + I.n)) = e := Fin.ext (by dsimp only; omega)
    rw [hfin]; omega
  have hsb := R.guardSrc_bounds g
  have hs2a := R.guardSrc_le_two_a g
  have heb := R.guardEnd_bounds g
  have hwait := R.guard_wait g
  have hok := I.dOff_suffixOk (e.val - I.dOff) (by omega)
  have h2a_lt_D : 2 * I.a < I.D := by have := I.hDr; have := I.a_pos; omega
  have hv2 : I.D + R.guardSrc g < 2 * I.D + R.guardEnd g ∧
      2 * I.D + R.guardEnd g ≤ (I.D + R.guardSrc g) + I.dVal e := by
    have hS_eq : I.S ⟨g.val, by omega⟩ ha = I.s ⟨I.dOff + (e.val - I.dOff), by omega⟩ := rfl
    rw [hS_eq] at hwait; omega
  by_cases hu : g.val < I.u
  · rw [ite_eq_left hu]
    have hurg := R.guardEnd_urgent g hu
    dsimp only [g] at hurg hv2 hsb heb ⊢
    refine ⟨by omega, hv2, by omega⟩
  · rw [ite_eq_right hu]
    have h2a_le_s : 2 * I.a ≤ I.s ⟨I.dOff + (e.val - I.dOff), by omega⟩ := by
      have hiff := I.s_lt_two_a_iff ⟨e.val - I.dOff, by omega⟩
      dsimp only at hiff
      by_cases hlt2 : I.s ⟨I.dOff + (e.val - I.dOff), by omega⟩ < 2 * I.a
      · exfalso; have := hiff.mp hlt2; dsimp only [g] at hu; omega
      · omega
    have hcl_le : countLe R.allKeys (R.guardEnd g) ≤ R.guardEnd g :=
      countLe_le_self R.allKeys_pairwise_lt
        (fun x hx => by
          rcases (R.mem_allKeys_iff x).mp hx with ⟨g', rfl⟩ | ⟨i', rfl⟩
          · exact (R.guardEnd_bounds g').1
          · exact (R.pairPred_bounds i').1)
        (R.guardEnd g)
    have hcl_pos : 0 < countLe R.allKeys (R.guardEnd g) := by
      have := (I.countLe_allKeys_bounds ha R ((R.mem_allKeys_iff _).mpr (Or.inl ⟨g, rfl⟩)) (R.guardEnd_gt_u g (by omega))).1
      omega
    have hqH_le : I.q + I.H ≤ I.s ⟨I.dOff + (e.val - I.dOff), by omega⟩ := by
      by_cases hH0 : I.H = 0
      · omega
      · have := (I.q_add_H_bounds ha (by omega)).2 (by omega); omega
    dsimp only [g] at hsb hs2a heb hv2 hcl_le hcl_pos ⊢
    refine ⟨by omega, hv2, by omega⟩

theorem valid_pair1 (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (e : Fin (I.r + I.n)) (hge : I.dOff + I.G ≤ e.val) (hp : e.val - I.dOff < I.G + 2 * I.P)
    (hev : (e.val - I.dOff - I.G) % 2 = 0) :
    let v := I.ordVisits ha R (.exc e)
    let d := I.dVal e
    (0 < v.1 ∧ v.1 ≤ d) ∧ (v.1 < v.2.1 ∧ v.2.1 ≤ v.1 + d) ∧ (v.2.1 < v.2.2 ∧ v.2.2 ≤ v.2.1 + d) := by
  have hGP : I.G + 2 * I.P + I.H = I.a + I.C := (I.count_identities ha).2.2.2.2.1
  have hdOff := I.dOff_add_a
  have hC := I.C_le_t ha
  have h2t := I.two_t_lt_three_r
  have hDr := I.hDr
  have hgtD := I.hd_gt_D e
  have hlt : e.val < I.r + I.C := by omega
  unfold ordVisits; dsimp only
  rw [dite_eq_right (by omega : ¬ e.val < I.dOff), dite_eq_left hlt,
      dite_eq_right (by omega : ¬ e.val - I.dOff < I.G), dite_eq_left hp, ite_eq_left hev]; dsimp only
  have hm_lt : e.val - I.dOff < I.a + I.C := by omega
  have hS_le_d : I.D + I.S ⟨e.val - I.dOff, hm_lt⟩ ha ≤ I.dVal e :=
    I.D_add_S_le_dVal ha e (by omega) hm_lt
  let i : Fin I.P := ⟨(e.val - I.dOff - I.G) / 2, by omega⟩
  have hcb := R.pairCol_bounds i
  have hpb := R.pairPred_bounds i
  have hhalf := I.after_guards_ge_half_D ha (by have := i.isLt; omega) ⟨e.val - I.dOff, hm_lt⟩ (by dsimp only; omega)
  have hS_le_D : I.S ⟨e.val - I.dOff, hm_lt⟩ ha ≤ I.D := Nat.min_le_left _ _
  have heq8 := R.pair_eq8 i
  have hA_eq : I.A ha i = I.D - I.S ⟨e.val - I.dOff, hm_lt⟩ ha := by
    unfold A; congr 1; congr 1; exact Fin.ext (by dsimp only [i]; omega)
  have hq_le_r : I.q ≤ I.r := by have := (I.q_add_H_bounds ha (by have := i.isLt; omega)).1; omega
  dsimp only [i] at hcb hpb heq8 hA_eq ⊢
  refine ⟨by omega, by omega, by omega⟩

theorem valid_pair2 (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (e : Fin (I.r + I.n)) (hge : I.dOff + I.G ≤ e.val) (hp : e.val - I.dOff < I.G + 2 * I.P)
    (hodd : (e.val - I.dOff - I.G) % 2 ≠ 0) :
    let v := I.ordVisits ha R (.exc e)
    let d := I.dVal e
    (0 < v.1 ∧ v.1 ≤ d) ∧ (v.1 < v.2.1 ∧ v.2.1 ≤ v.1 + d) ∧ (v.2.1 < v.2.2 ∧ v.2.2 ≤ v.2.1 + d) := by
  have hGP : I.G + 2 * I.P + I.H = I.a + I.C := (I.count_identities ha).2.2.2.2.1
  have hL6 : (I.n + I.a + I.C - I.t) + I.P + I.H = I.n + 2 * I.C := (I.tail_arith ha).2.1
  have hn2C : I.n + 2 * I.C < I.D := (I.tail_arith ha).2.2.1
  have hqaC : I.q + I.a + I.C ≤ I.n + I.a + I.C - I.t := (I.tail_arith ha).2.2.2.2.2.2.1
  have hdOff := I.dOff_add_a
  have hlt : e.val < I.r + I.C := by omega
  unfold ordVisits; dsimp only
  rw [dite_eq_right (by omega : ¬ e.val < I.dOff), dite_eq_left hlt,
      dite_eq_right (by omega : ¬ e.val - I.dOff < I.G), dite_eq_left hp, ite_eq_right hodd]; dsimp only
  have hm_lt : e.val - I.dOff < I.a + I.C := by omega
  have hS_le_d : I.D + I.S ⟨e.val - I.dOff, hm_lt⟩ ha ≤ I.dVal e :=
    I.D_add_S_le_dVal ha e (by omega) hm_lt
  let i : Fin I.P := ⟨(e.val - I.dOff - I.G) / 2, by omega⟩
  have hcb := R.pairCol_bounds i
  have htb := R.pair_tail_bound i
  have hcbB := R.pairCol_add_B_le_D i
  have hhalf := I.after_guards_ge_half_D ha (by have := i.isLt; omega) ⟨e.val - I.dOff, hm_lt⟩ (by dsimp only; omega)
  have hS_le_D : I.S ⟨e.val - I.dOff, hm_lt⟩ ha ≤ I.D := Nat.min_le_left _ _
  have hB_eq : I.B ha i = I.D - I.S ⟨e.val - I.dOff, hm_lt⟩ ha := by
    unfold B; congr 1; congr 1; exact Fin.ext (by dsimp only [i]; omega)
  have hcl := I.countLe_allKeys_bounds ha R ((R.mem_allKeys_iff _).mpr (Or.inr ⟨i, rfl⟩)) (R.pairPred_gt_u i)
  have hcl1 := hcl.1; have hcl2 := hcl.2.1
  dsimp only [i] at hcb htb hcbB hB_eq hcl1 hcl2 ⊢
  refine ⟨by omega, by omega, by omega⟩

theorem valid_cross (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (e : Fin (I.r + I.n)) (hge : I.dOff + I.G + 2 * I.P ≤ e.val) (hlt : e.val < I.r + I.C) :
    let v := I.ordVisits ha R (.exc e)
    let d := I.dVal e
    (0 < v.1 ∧ v.1 ≤ d) ∧ (v.1 < v.2.1 ∧ v.2.1 ≤ v.1 + d) ∧ (v.2.1 < v.2.2 ∧ v.2.2 ≤ v.2.1 + d) := by
  have huG : I.u ≤ I.G := (I.count_identities ha).1
  have hGP : I.G + 2 * I.P + I.H = I.a + I.C := (I.count_identities ha).2.2.2.2.1
  have hL6 : (I.n + I.a + I.C - I.t) + I.P + I.H = I.n + 2 * I.C := (I.tail_arith ha).2.1
  have hn2C : I.n + 2 * I.C < I.D := (I.tail_arith ha).2.2.1
  have hqaC : I.q + I.a + I.C ≤ I.n + I.a + I.C - I.t := (I.tail_arith ha).2.2.2.2.2.2.1
  have hdOff := I.dOff_add_a
  unfold ordVisits; dsimp only
  rw [dite_eq_right (by omega : ¬ e.val < I.dOff), dite_eq_left hlt,
      dite_eq_right (by omega : ¬ e.val - I.dOff < I.G),
      dite_eq_right (by omega : ¬ e.val - I.dOff < I.G + 2 * I.P)]; dsimp only
  have hm_lt : e.val - I.dOff < I.a + I.C := by omega
  have hS_le_d : I.D + I.S ⟨e.val - I.dOff, hm_lt⟩ ha ≤ I.dVal e :=
    I.D_add_S_le_dVal ha e (by omega) hm_lt
  let j : Fin I.H := ⟨I.a + I.C - 1 - (e.val - I.dOff), by omega⟩
  have hxb := I.crossX_pos_le_D ha j
  have hcb := (I.crossX_bounds ha j).2
  have hhalf := I.after_guards_ge_half_D ha (by have := j.isLt; omega) ⟨e.val - I.dOff, hm_lt⟩ (by dsimp only; omega)
  have hS_le_D : I.S ⟨e.val - I.dOff, hm_lt⟩ ha ≤ I.D := Nat.min_le_left _ _
  have hb_eq : I.bCross ha j = I.D - I.S ⟨e.val - I.dOff, hm_lt⟩ ha := by
    unfold bCross; congr 1; congr 1; exact Fin.ext (by dsimp only [j]; omega)
  have hx_ge : I.bCross ha j + I.q + I.u + (j.val + 1) ≤ I.crossX ha j := Nat.le_max_right _ _
  dsimp only [j] at hxb hcb hb_eq hx_ge ⊢
  refine ⟨by omega, by omega, by omega⟩

theorem valid_outer (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (e : Fin (I.r + I.n)) (hge : I.r + I.C ≤ e.val) :
    let v := I.ordVisits ha R (.exc e)
    let d := I.dVal e
    (0 < v.1 ∧ v.1 ≤ d) ∧ (v.1 < v.2.1 ∧ v.2.1 ≤ v.1 + d) ∧ (v.2.1 < v.2.2 ∧ v.2.2 ≤ v.2.1 + d) := by
  have hCg_min : I.C + I.g = min I.a I.t := (I.count_identities ha).2.2.2.1
  have hdOff := I.dOff_add_a
  have hnCt : I.n + I.C + I.t < I.D := (I.tail_arith ha).2.2.2.1
  have hnt : I.n + I.t < I.D := (I.tail_arith ha).2.2.2.2.1
  have hant : I.a < I.n + I.t := (I.tail_arith ha).2.2.2.2.2.1
  have hCg_le : I.C + I.g ≤ I.t := (I.tail_arith ha).2.2.2.2.2.2.2.1
  have hCgH : I.C + I.g + I.H = I.t := (I.tail_arith ha).2.2.2.2.2.2.2.2
  have ht := I.t_le_n
  have hC := I.C_le_t ha
  unfold ordVisits; dsimp only
  rw [dite_eq_right (by omega : ¬ e.val < I.dOff), dite_eq_right (by omega : ¬ e.val < I.r + I.C)]
  dsimp only
  have hk_ge : I.C ≤ e.val - I.r := by omega
  have hk_lt : e.val - I.r < I.n := by have := e.isLt; omega
  have hE_eq : I.E ⟨e.val - I.r, hk_lt⟩ = I.dVal e := by
    unfold E; dsimp only; congr 1; exact Fin.ext (by dsimp only; omega)
  by_cases hc1 : e.val - I.r < I.C + I.g
  · rw [dite_eq_left hc1]
    let i : Fin I.g := ⟨e.val - I.r - I.C, by omega⟩
    have hob := I.outerInitOff_bounds ha i
    have hv1_le : 2 * I.D + I.outerInitOff ha i ≤ I.dVal e := by
      by_cases hz : i.val < I.z
      · rw [I.outerInitOff_eq_of_lt_z ha i hz]
        have heq4 := I.eq4 ⟨e.val - I.r, by omega⟩ hk_ge
        dsimp only at heq4
        rw [hE_eq] at heq4; dsimp only [i]; omega
      · have hge_z := I.E_ge_of_z ha i (by omega)
        have hole := I.outerInitOff_le ha i
        have hfin : (⟨I.C + i.val, by omega⟩ : Fin I.n) = ⟨e.val - I.r, hk_lt⟩ := Fin.ext (by dsimp only [i]; omega)
        rw [hfin, hE_eq] at hge_z; omega
    dsimp only [i] at hob hv1_le ⊢
    refine ⟨by omega, by omega, by omega⟩
  · rw [dite_eq_right hc1]
    by_cases hc2 : e.val - I.r < I.t
    · rw [dite_eq_left hc2]
      let j : Fin I.H := ⟨e.val - I.r - (I.C + I.g), by omega⟩
      have hxb := I.crossX_pos_le_D ha j
      have hcd := I.cross_outer_deadline ha j
      have hH0 : 0 < I.H := by omega
      have hCg_eq : I.C + I.g = I.a := by unfold H at hH0; omega
      have hfin : (⟨I.a + j.val, by have := j.isLt; omega⟩ : Fin I.n) = ⟨e.val - I.r, hk_lt⟩ :=
        Fin.ext (by dsimp only [j]; omega)
      rw [hfin, hE_eq] at hcd
      dsimp only [j] at hxb hcd ⊢
      refine ⟨by omega, by omega, by omega⟩
    · rw [dite_eq_right hc2]
      by_cases hc3 : e.val - I.r < I.t + I.q
      · rw [ite_eq_left hc3]
        have h1 := I.eq1_first ⟨e.val - I.r, hk_lt⟩ (by dsimp only; omega)
        dsimp only at h1; rw [hE_eq] at h1
        refine ⟨by omega, by omega, by omega⟩
      · rw [ite_eq_right hc3]
        have h2 := I.eq1_second ⟨e.val - I.r, hk_lt⟩ (by dsimp only; omega)
        dsimp only at h2; rw [hE_eq] at h2
        have haC : I.a + I.C ≤ 3 * I.r := by have := I.two_t_lt_three_r; omega
        refine ⟨by omega, by omega, by omega⟩

/-! ### Part 7: Ordinary-regime feasibility theorem -/

private theorem ord_owner_all (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (τ : MixedTask I.D I.r I.n) :
    let v := I.ordVisits ha R τ
    I.ordOwner ha R v.1 = τ ∧ I.ordOwner ha R v.2.1 = τ ∧ I.ordOwner ha R v.2.2 = τ := by
  have hdOff := I.dOff_add_a
  have hDr := I.hDr
  cases τ with
  | common i =>
    have h := I.owner_commonVisits ha R i.val (by have := i.isLt; omega)
    rw [I.taskOfCommonIdx_common i] at h; exact h
  | exc e =>
    by_cases h0 : e.val < I.dOff
    · have h := I.owner_commonVisits ha R ((I.D - I.r) + e.val) (by omega)
      rw [I.taskOfCommonIdx_exc e h0] at h
      unfold ordVisits; dsimp only; rw [dite_eq_left h0]; exact h
    · by_cases h1 : e.val < I.r + I.C
      · by_cases hg : e.val - I.dOff < I.G
        · exact I.owner_guard ha R e (by omega) hg
        · by_cases hp : e.val - I.dOff < I.G + 2 * I.P
          · exact I.owner_pair ha R e (by omega) hp
          · exact I.owner_cross ha R e (by omega) h1
      · exact I.owner_outer ha R e (by omega)

private theorem ord_valid_all (I : MixedInput) (ha : I.a < 2 * I.t) (R : I.RealizedPaths ha)
    (τ : MixedTask I.D I.r I.n) :
    let v := I.ordVisits ha R τ
    let d := I.taskDeadline τ
    (0 < v.1 ∧ v.1 ≤ d) ∧ (v.1 < v.2.1 ∧ v.2.1 ≤ v.1 + d) ∧ (v.2.1 < v.2.2 ∧ v.2.2 ≤ v.2.1 + d) := by
  have hdOff := I.dOff_add_a
  have hDr := I.hDr
  cases τ with
  | common i =>
    exact I.valid_commonVisits ha R i.val I.D (by have := i.isLt; omega) (Nat.le_refl _)
  | exc e =>
    by_cases h0 : e.val < I.dOff
    · have h := I.valid_commonVisits ha R ((I.D - I.r) + e.val) (I.dVal e) (by omega) (by have := I.hd_gt_D e; omega)
      unfold ordVisits taskDeadline; dsimp only; rw [dite_eq_left h0]; exact h
    · by_cases h1 : e.val < I.r + I.C
      · by_cases hg : e.val - I.dOff < I.G
        · exact I.valid_guard ha R e (by omega) hg
        · by_cases hp : e.val - I.dOff < I.G + 2 * I.P
          · by_cases hev : (e.val - I.dOff - I.G) % 2 = 0
            · exact I.valid_pair1 ha R e (by omega) hp hev
            · exact I.valid_pair2 ha R e (by omega) hp hev
          · exact I.valid_cross ha R e (by omega) h1
      · exact I.valid_outer ha R e (by omega)

/-- Full ordinary-case (`a < 2t`) 3-visit feasibility for `MixedInput`. -/
theorem feasible_ordinary (I : MixedInput) (ha : I.a < 2 * I.t) : Feasible 3 I.deadlines := by
  let R := I.buildRealizedPaths ha
  let cal : MixedCalendar I := {
    v1 := fun τ => (I.ordVisits ha R τ).1
    v2 := fun τ => (I.ordVisits ha R τ).2.1
    v3 := fun τ => (I.ordVisits ha R τ).2.2
    owner := I.ordOwner ha R
    owner_v1 := fun τ => (I.ord_owner_all ha R τ).1
    owner_v2 := fun τ => (I.ord_owner_all ha R τ).2.1
    owner_v3 := fun τ => (I.ord_owner_all ha R τ).2.2
    valid_v1 := fun τ => (I.ord_valid_all ha R τ).1
    valid_v2 := fun τ => (I.ord_valid_all ha R τ).2.1
    valid_v3 := fun τ => (I.ord_valid_all ha R τ).2.2
  }
  exact ⟨cal.toSchedule⟩

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
