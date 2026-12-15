import Pinwheel.ThreeVisits.MixedPaths.RealizeHelpers

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Ordinary path loop and realized column definitions (`mixed_paths.md`, Section 6, Part 2a)

Sequentially realizes all ordinary paths via `realizeOrdLoop`, defines `ownerPathIdx`,
`zeroCols`, `pCol`, `pPred`, `gEnd`, `allKeys`, `compX`, `compY`, and proves the basic
bounds, disjointness, and injectivity of `pCol`.
-/

namespace MixedInput

/-! ### Reusable `Nodup` / `countLe` helpers -/

theorem nodup_subset_len_le {a b : List Nat} (ha : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at ha
    have hperm := List.perm_cons_erase (hsub x (List.mem_cons_self ..))
    have hlen := ih ha.2 (fun y hy =>
      (List.mem_erase_of_ne (fun (heq : y = x) => ha.1 (heq ▸ hy))).mpr (hsub y (List.mem_cons_of_mem x hy)))
    have hbe : (b.erase x).length + 1 = b.length := by have := hperm.length_eq; simp at this; omega
    simp; omega

theorem countLe_le_self {l : List Nat} (hpw : l.Pairwise (· < ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) (M : Nat) : countLe l M ≤ M := by
  by_cases h0 : countLe l M = 0
  · omega
  · have hlt_len : countLe l M - 1 < l.length := by
      have := List.countP_le_length (l := l) (p := fun x => decide (x ≤ M)); unfold countLe at *; omega
    have hle : l[countLe l M - 1]'hlt_len ≤ M := by
      by_cases hgt : M < l[countLe l M - 1]'hlt_len
      · have := countLe_le_of_lt_getElem hpw hlt_len hgt; omega
      · omega
    have hge := strict_getElem_ge hpw hpos hlt_len
    omega

theorem disjoint_nodup_len_sum_le {A B : List Nat} {y : Nat}
    (hA : A.Nodup) (hB : B.Nodup) (hdisj : ∀ x ∈ A, x ∉ B)
    (hbA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ y) (hbB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ y) :
    A.length + B.length ≤ y := by
  have hnd : (A ++ B).Nodup := List.nodup_append.mpr ⟨hA, hB, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hsub : ∀ x ∈ A ++ B, x ∈ rangeClosed 1 y := by
    intro x hx; rw [mem_rangeClosed]
    rcases List.mem_append.mp hx with h | h
    · exact hbA x h
    · exact hbB x h
  have hle := nodup_subset_len_le hnd hsub
  rw [List.length_append, rangeClosed_length] at hle; omega

theorem skipCross_mem_guard_or_outer (I : MixedInput) (ha : I.a < 2 * I.t)
    (plan : I.PathPlan ha) (r : Nat) (hr : r < I.G + I.g) :
    (∃ k : Fin I.G, I.guardSrc ha plan k = I.skipCross ha r) ∨
    (∃ i : Fin I.g, I.outerInitOff ha i = I.skipCross ha r) := by
  have huM := I.u_le_G_sub_M ha
  have hM := I.M_le_G ha
  have hz := I.z_le_g
  have hU : I.U = I.u + I.z := rfl
  have hinit : (∃ k' : Fin I.G, I.guardInitRank ha k' = r) ∨ (∃ i : Fin I.g, I.outerInitRank ha i = r) := by
    by_cases h1 : r < I.u
    · left; refine ⟨⟨r, by omega⟩, ?_⟩
      unfold guardInitRank; simp only [h1, ↓reduceIte]
    · by_cases h2 : r < I.U
      · right; refine ⟨⟨r - I.u, by omega⟩, ?_⟩
        unfold outerInitRank; have hltz : r - I.u < I.z := by omega
        simp only [hltz, ↓reduceIte]; omega
      · by_cases h3 : r < I.U + min I.P (I.M ha)
        · left; refine ⟨⟨I.G - I.M ha + (r - I.U), by omega⟩, ?_⟩
          unfold guardInitRank
          have ha1 : ¬ I.G - I.M ha + (r - I.U) < I.u := by omega
          have ha2 : I.G - I.M ha ≤ I.G - I.M ha + (r - I.U) ∧
              I.G - I.M ha + (r - I.U) < I.G - I.M ha + min I.P (I.M ha) := by omega
          simp only [ha1, ha2, and_self, ↓reduceIte]; omega
        · by_cases h4 : r < I.u + min I.P (I.M ha) + I.g
          · right; refine ⟨⟨r - (I.u + min I.P (I.M ha)), by omega⟩, ?_⟩
            unfold outerInitRank
            have hnotz : ¬ r - (I.u + min I.P (I.M ha)) < I.z := by omega
            simp only [hnotz, ↓reduceIte]; omega
          · by_cases h5 : r < I.u + min I.P (I.M ha) + I.g + (I.G - I.M ha - I.u)
            · left; refine ⟨⟨I.u + (r - (I.u + min I.P (I.M ha) + I.g)), by omega⟩, ?_⟩
              unfold guardInitRank
              have ha1 : ¬ I.u + (r - (I.u + min I.P (I.M ha) + I.g)) < I.u := by omega
              have ha2 : ¬ (I.G - I.M ha ≤ I.u + (r - (I.u + min I.P (I.M ha) + I.g)) ∧
                  I.u + (r - (I.u + min I.P (I.M ha) + I.g)) < I.G - I.M ha + min I.P (I.M ha)) := by omega
              have ha3 : I.u + (r - (I.u + min I.P (I.M ha) + I.g)) < I.G - I.M ha := by omega
              simp only [ha1, ha2, ha3, ↓reduceIte]; omega
            · left
              let off := r - (I.u + min I.P (I.M ha) + I.g + (I.G - I.M ha - I.u))
              refine ⟨⟨I.G - I.M ha + min I.P (I.M ha) + off, by dsimp only [off]; omega⟩, ?_⟩
              unfold guardInitRank
              have ha1 : ¬ I.G - I.M ha + min I.P (I.M ha) + off < I.u := by omega
              have ha2 : ¬ (I.G - I.M ha ≤ I.G - I.M ha + min I.P (I.M ha) + off ∧
                  I.G - I.M ha + min I.P (I.M ha) + off < I.G - I.M ha + min I.P (I.M ha)) := by omega
              have ha3 : ¬ I.G - I.M ha + min I.P (I.M ha) + off < I.G - I.M ha := by omega
              simp only [ha1, ha2, ha3, ↓reduceIte]; dsimp only [off]; omega
  rcases hinit with ⟨k', hk'⟩ | ⟨i, hi⟩
  · rcases I.guardInitRank_mem_guardReRank ha plan k' with ⟨k, hk⟩
    left; exact ⟨k, by unfold guardSrc; rw [hk, hk']⟩
  · right; exact ⟨i, by unfold outerInitOff; rw [hi]⟩

/-! ### Part 1: Sequential realization of all ordinary paths -/

/-- Sum of lengths `stop - start` of the first `m` ordinary paths (`m ≤ ordPos.length`). -/
def ordLenSum (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : Nat → Nat
  | 0 => 0
  | m + 1 =>
      I.ordLenSum ha plan m +
      if hm : m < (I.ordPos ha plan).length then
        let idx := (I.ordPos ha plan)[m]
        if hidx : idx < plan.paths.length then
          plan.paths[idx].2.1 - plan.paths[idx].1
        else 0
      else 0

theorem plan_len_sum_eq_Ppos (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.specPos ha plan).length + I.ordLenSum ha plan (I.ordPos ha plan).length = I.Ppos ha := by
  have hpref : ∀ (k : Nat) (hk : k ≤ plan.paths.length),
      ((List.range k).map (fun idx =>
        if h : idx < plan.paths.length then plan.paths[idx].2.1 - plan.paths[idx].1 else 0)).sum =
      if h0 : k = 0 then 0 else (plan.paths[k - 1]'(by omega)).2.1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          ih (by omega), dite_eq_left (by omega : k < plan.paths.length)]
      have hch := plan.chain k (by omega)
      have hne := plan.nonempty_mem _ (List.getElem_mem (by omega : k < plan.paths.length))
      rw [dite_eq_right (Nat.add_one_ne_zero k)]
      by_cases h0 : k = 0
      · subst h0; simp only [↓reduceIte] at hch; simp only [↓reduceDIte, Nat.add_sub_cancel]; omega
      · simp only [h0, ↓reduceIte] at hch; simp only [h0, ↓reduceDIte, Nat.add_sub_cancel]; omega
  have hsplit : ∀ (l : List Nat), (∀ idx ∈ l, idx < plan.paths.length) →
      (l.map (fun idx => if h : idx < plan.paths.length then plan.paths[idx].2.1 - plan.paths[idx].1 else 0)).sum =
      (l.filter (fun idx => if h : idx < plan.paths.length then plan.paths[idx].2.2 else false)).length +
      ((l.filter (fun idx => if h : idx < plan.paths.length then !plan.paths[idx].2.2 else false)).map
        (fun idx => if h : idx < plan.paths.length then plan.paths[idx].2.1 - plan.paths[idx].1 else 0)).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons idx rest ih =>
      intro hall
      have hidx : idx < plan.paths.length := hall idx (List.mem_cons_self ..)
      have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem idx hx))
      simp only [List.map_cons, List.sum_cons, List.filter_cons, dite_eq_left hidx]
      cases hsp : plan.paths[idx].2.2 with
      | true =>
        have hlen1 := plan.special_len idx hidx hsp
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, dite_eq_left hidx]
        omega
  have hord_eq : ∀ m : Nat, m ≤ (I.ordPos ha plan).length →
      I.ordLenSum ha plan m =
      (((I.ordPos ha plan).take m).map (fun idx =>
        if h : idx < plan.paths.length then plan.paths[idx].2.1 - plan.paths[idx].1 else 0)).sum := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      unfold ordLenSum
      rw [dite_eq_left (by omega : m < (I.ordPos ha plan).length), ih (by omega)]
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
  have h1 := hpref plan.paths.length (Nat.le_refl _)
  have h2 := hsplit (List.range plan.paths.length) (fun x hx => List.mem_range.mp hx)
  have h3 := hord_eq (I.ordPos ha plan).length (Nat.le_refl _)
  rw [List.take_length] at h3
  rw [h3]; unfold specPos ordPos; rw [← h2, h1]
  rcases plan.covers_all with ⟨hnil, hp0⟩ | ⟨hpos, hlast⟩
  · have hlen0 : plan.paths.length = 0 := by rw [hnil]; rfl
    rw [dite_eq_left hlen0, hp0]
  · rw [dite_eq_right (by omega : plan.paths.length ≠ 0)]; exact hlast

theorem ordLenSum_mono (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {m1 m2 : Nat} (h : m1 ≤ m2) : I.ordLenSum ha plan m1 ≤ I.ordLenSum ha plan m2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    change I.ordLenSum ha plan m1 ≤ I.ordLenSum ha plan _ + _
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Sequential realization loop for the first `m` ordinary paths (`m ≤ ordPos.length`). -/
def realizeOrdLoop (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    Nat → List Nat × List (List Nat)
  | 0 => (I.initUsedList ha plan, [])
  | m + 1 =>
      let (used, acc) := I.realizeOrdLoop ha plan m
      if hm : m < (I.ordPos ha plan).length then
        let idx := (I.ordPos ha plan)[m]
        if hidx : idx < plan.paths.length then
          let start := plan.paths[idx].1
          let len := plan.paths[idx].2.1 - start
          let cols := (I.realizeOneOrdAux ha used start (I.ordT ha plan) len).2
          (used ++ cols, acc ++ [cols])
        else (used, acc)
      else (used, acc)

theorem realizeOrdLoop_cols_len (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    ∀ m : Nat, m ≤ (I.ordPos ha plan).length →
      (I.realizeOrdLoop ha plan m).2.length = m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hm_lt : m < (I.ordPos ha plan).length := by omega
    have hidx : (I.ordPos ha plan)[m] < plan.paths.length :=
      ((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hm_lt)).1
    unfold realizeOrdLoop; dsimp only
    rw [dite_eq_left hm_lt, dite_eq_left hidx]
    simp [ih (by omega)]

private theorem countLe_init_le_used {D T : Nat} {init used : List Nat}
    (hsub : ∀ x ∈ init, x ∈ used) :
    countLe ((rangeClosed 1 D).filter (fun x => init.contains x)) T ≤
      (used.filter (fun w => decide (w ≤ T))).length := by
  let a := ((rangeClosed 1 D).filter (fun x => init.contains x)).filter (fun w => decide (w ≤ T))
  let b := used.filter (fun w => decide (w ≤ T))
  have ha_len : a.length = countLe ((rangeClosed 1 D).filter (fun x => init.contains x)) T := by
    unfold countLe; rw [List.countP_eq_length_filter]
  have ha_nd : a.Nodup :=
    (((rangeClosed_pairwise_lt 1 D).filter _).filter _).imp (fun h => Nat.ne_of_lt h)
  have hsub_ab : ∀ x ∈ a, x ∈ b := by
    intro x hx
    dsimp only [a] at hx; rw [List.mem_filter, List.mem_filter, List.contains_iff_mem] at hx
    dsimp only [b]; rw [List.mem_filter]; exact ⟨hsub x hx.1.2, hx.2⟩
  rw [← ha_len]; exact nodup_subset_len_le ha_nd hsub_ab

private theorem filter_le_add_countInRange_le (used : List Nat) (T M : Nat) :
    (used.filter (fun w => decide (w ≤ T))).length + countInRange used T M ≤ used.length := by
  unfold countInRange
  induction used with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases h1 : x ≤ T
    · have h2 : ¬ (T < x ∧ x ≤ M) := by omega
      rw [decide_eq_true h1, decide_eq_false h2]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · by_cases h2 : T < x ∧ x ≤ M
      · rw [decide_eq_false h1, decide_eq_true h2]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · rw [decide_eq_false h1, decide_eq_false h2]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- Full invariants of `realizeOrdLoop m` for `m ≤ ordPos.length`. -/
theorem realizeOrdLoop_spec (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    ∀ (m : Nat) (hm : m ≤ (I.ordPos ha plan).length),
      let res := I.realizeOrdLoop ha plan m
      res.1.Nodup ∧
      res.1.length = I.G + I.g + I.H + (I.specPos ha plan).length + I.ordLenSum ha plan m ∧
      (∀ x ∈ I.initUsedList ha plan, x ∈ res.1) ∧
      (∀ x ∈ res.1, 1 ≤ x ∧ x ≤ I.D) ∧
      (∀ (j : Nat) (hj : j < m),
        let idx := (I.ordPos ha plan)[j]'(by omega)
        have hidx : idx < plan.paths.length := ((I.mem_ordPos_iff ha plan idx).mp (List.getElem_mem (by omega))).1
        let start := plan.paths[idx].1
        let stop := plan.paths[idx].2.1
        let cols := res.2[j]'(by rw [I.realizeOrdLoop_cols_len ha plan m hm]; omega)
        cols.length = stop - start ∧
        cols.Pairwise (· < ·) ∧
        (∀ c ∈ cols, c ∈ res.1 ∧ I.ordT ha plan < c ∧
          c ≤ I.S ⟨I.G - I.M ha + idx, by have := hidx; have := plan.length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha) ∧
        (∀ k : Nat, (hk : k < stop - start) → (hkc : k < cols.length) →
          let prev := if _ : k = 0 then I.ordT ha plan else cols[k - 1]'(by omega)
          let ai := I.A ha ⟨start + k, by have := plan.nonempty_mem _ (List.getElem_mem hidx); have := I.Ppos_le_P ha; omega⟩
          prev + ai ≤ cols[k]'hkc)) ∧
      (∀ x ∈ res.1, x ∈ I.initUsedList ha plan ∨
        ∃ (j : Nat) (hj : j < m), x ∈ res.2[j]'(by rw [I.realizeOrdLoop_cols_len ha plan m hm]; omega)) ∧
      (∀ (j1 j2 : Nat) (hj1 : j1 < m) (hj2 : j2 < m), j1 ≠ j2 →
        ∀ x ∈ res.2[j1]'(by rw [I.realizeOrdLoop_cols_len ha plan m hm]; omega),
          x ∉ res.2[j2]'(by rw [I.realizeOrdLoop_cols_len ha plan m hm]; omega)) ∧
      (∀ (j : Nat) (hj : j < m),
        ∀ x ∈ res.2[j]'(by rw [I.realizeOrdLoop_cols_len ha plan m hm]; omega),
          x ∉ I.initUsedList ha plan) := by
  intro m
  induction m with
  | zero =>
    intro _
    dsimp only [realizeOrdLoop, ordLenSum]
    refine ⟨I.initUsedList_nodup ha plan, by rw [I.initUsedList_length ha plan]; omega,
      fun _ h => h, I.initUsedList_mem_bounds ha plan,
      (fun _ hj => by omega), (fun x hx => Or.inl hx), (fun _ _ hj1 => by omega), (fun _ hj => by omega)⟩
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨hnd, hlen, hsub_init, hbd, hpaths, hmem_or, hdisj_ord, hdisj_init⟩
    have hm_lt : m < (I.ordPos ha plan).length := by omega
    let idx := (I.ordPos ha plan)[m]
    have hord_mem := (I.mem_ordPos_iff ha plan idx).mp (List.getElem_mem hm_lt)
    have hidx : idx < plan.paths.length := hord_mem.1
    have hord_false : plan.paths[idx].2.2 = false := hord_mem.2
    have hne := plan.nonempty_mem _ (List.getElem_mem hidx)
    let start := plan.paths[idx].1
    let stop := plan.paths[idx].2.1
    let len := stop - start
    let used := (I.realizeOrdLoop ha plan m).1
    let acc := (I.realizeOrdLoop ha plan m).2
    have hacc_len : acc.length = m := I.realizeOrdLoop_cols_len ha plan m (by omega)
    let oneRes := I.realizeOneOrdAux ha used start (I.ordT ha plan) len
    let cols := oneRes.2
    have hcols_len : cols.length = len := I.realizeOneOrdAux_length ha used start (I.ordT ha plan) len
    have hone := I.realizeOneOrdAux_spec ha used start (I.ordT ha plan) len (by dsimp only [start, stop, len]; omega)
    have hcap := plan.ordinary_cap idx hidx hord_false
    have hfb := I.forbList_props ha plan
    have hstep_sum : I.ordLenSum ha plan (m + 1) = I.ordLenSum ha plan m + len := by
      change I.ordLenSum ha plan m + (if hm : m < (I.ordPos ha plan).length then
        let idx := (I.ordPos ha plan)[m]
        if hidx : idx < plan.paths.length then plan.paths[idx].2.1 - plan.paths[idx].1 else 0
      else 0) = I.ordLenSum ha plan m + len
      rw [dite_eq_left hm_lt, dite_eq_left hidx]
    have hlen_bound : used.length ≤ I.R := by
      have htot := I.plan_len_sum_eq_Ppos ha plan
      have hmono := I.ordLenSum_mono ha plan (by omega : m + 1 ≤ (I.ordPos ha plan).length)
      have hPpos := I.Ppos_le_P ha
      dsimp only [used] at hlen ⊢; unfold R; omega
    have hcnt_le := countLe_init_le_used (D := I.D) (T := I.ordT ha plan) hsub_init
    have hdisj_cnt := filter_le_add_countInRange_le used (I.ordT ha plan) oneRes.1
    have hsum_eq : start + len = stop := by dsimp only [start, stop, len]; omega
    have hlast_le_S : oneRes.1 ≤
        I.S ⟨I.G - I.M ha + idx, by have := plan.length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha := by
      have hup := hone.2.1
      dsimp only [oneRes, used] at hup hcnt_le hdisj_cnt hlen_bound ⊢
      rw [hsum_eq] at hup
      have hT_eq := hfb.2.2.1
      have hcap2 := hcap.2
      have hav : I.D ≤ 2 * I.S ⟨I.G - I.M ha + idx, by have := plan.length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha := by
        have h := (I.availGuard_iff ha ⟨I.G - I.M ha + idx, by have := plan.length_le; have := I.M_le_G ha; omega⟩).mpr
          (by dsimp only; omega)
        unfold availGuard at h; rw [decide_eq_true_iff] at h; exact h
      have h9 := hcap.1
      unfold initUsed at hT_eq
      have hlen_m : (I.realizeOrdLoop ha plan m).1.length ≤ I.R := hlen_bound
      dsimp only [oneRes, used, start, stop, len, idx] at hup hcap2 hav hcnt_le hdisj_cnt hlen_m ⊢
      omega
    have hS_le_D : I.S ⟨I.G - I.M ha + idx, by have := plan.length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha ≤ I.D :=
      Nat.min_le_left _ _
    have hres_eq : I.realizeOrdLoop ha plan (m + 1) = (used ++ cols, acc ++ [cols]) := by
      unfold realizeOrdLoop; dsimp only; rw [dite_eq_left hm_lt, dite_eq_left hidx]
    have hfst : (I.realizeOrdLoop ha plan (m + 1)).1 = used ++ cols := congrArg Prod.fst hres_eq
    have hsnd : (I.realizeOrdLoop ha plan (m + 1)).2 = acc ++ [cols] := congrArg Prod.snd hres_eq
    have hget_eq : ∀ (j : Nat) (h1 : j < (I.realizeOrdLoop ha plan (m + 1)).2.length)
        (h2 : j < (acc ++ [cols]).length),
        (I.realizeOrdLoop ha plan (m + 1)).2[j]'h1 = (acc ++ [cols])[j]'h2 := by
      intro j h1 h2; revert h1; rw [hsnd]; intro _; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfst, List.nodup_append]
      exact ⟨hnd, hone.2.2.2.1.imp (fun h => Nat.ne_of_lt h), fun x hx y hy heq => (hone.2.2.1 y hy).1 (heq ▸ hx)⟩
    · rw [hfst, List.length_append, hcols_len, hstep_sum]; dsimp only [used]; omega
    · rw [hfst]; intro x hx; exact List.mem_append_left cols (hsub_init x hx)
    · rw [hfst]; intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hbd x hx
      · have hm_c := hone.2.2.1 x hx
        exact ⟨by omega, Nat.le_trans hm_c.2.2 (Nat.le_trans hlast_le_S hS_le_D)⟩
    · intro j hj
      dsimp only
      have hcol_app : (I.realizeOrdLoop ha plan (m + 1)).2[j]'(by rw [I.realizeOrdLoop_cols_len ha plan (m + 1) hm]; omega) =
          (acc ++ [cols])[j]'(by simp [hacc_len]; omega) :=
        hget_eq j _ _
      by_cases hlt : j < m
      · have hcol_eq : (I.realizeOrdLoop ha plan (m + 1)).2[j]'(by rw [I.realizeOrdLoop_cols_len ha plan (m + 1) hm]; omega) =
            (I.realizeOrdLoop ha plan m).2[j]'(by rw [I.realizeOrdLoop_cols_len ha plan m (by omega)]; omega) := by
          rw [hcol_app, List.getElem_append_left (by omega)]
        have hp := hpaths j hlt
        refine ⟨by rw [hcol_eq]; exact hp.1, by rw [hcol_eq]; exact hp.2.1, fun c hc => ?_, ?_⟩
        · rw [hcol_eq] at hc
          have hcp := hp.2.2.1 c hc
          rw [hfst]; exact ⟨List.mem_append_left cols hcp.1, hcp.2.1, hcp.2.2⟩
        · intro k hk hkc
          have hget_c : ∀ {l1 l2 : List Nat} (hl : l1 = l2) {i : Nat} (h1 : i < l1.length) (h2 : i < l2.length),
              l1[i]'h1 = l2[i]'h2 := by intro l1 l2 hl; subst hl; intro _ _ _; rfl
          have hkc' : k < ((I.realizeOrdLoop ha plan m).2[j]'(by rw [I.realizeOrdLoop_cols_len ha plan m (by omega)]; omega)).length := by
            rw [← hcol_eq]; exact hkc
          have hstep := hp.2.2.2 k hk hkc'
          rw [hget_c hcol_eq hkc hkc']
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceDIte] at hstep ⊢; exact hstep
          · simp only [hk0, ↓reduceDIte] at hstep ⊢
            rw [hget_c hcol_eq (by omega) (by omega)]; exact hstep
      · have heqj : j = m := by omega
        subst heqj
        have hcol_eq : (I.realizeOrdLoop ha plan (j + 1)).2[j]'(by rw [I.realizeOrdLoop_cols_len ha plan (j + 1) hm]; omega) =
            cols := by
          rw [hcol_app, List.getElem_append_right (by omega)]; simp [hacc_len]
        refine ⟨by rw [hcol_eq]; exact hcols_len, by rw [hcol_eq]; exact hone.2.2.2.1, ?_, ?_⟩
        · intro c hc
          rw [hcol_eq] at hc
          have hmc := hone.2.2.1 c hc
          rw [hfst]
          exact ⟨List.mem_append_right used hc, hmc.2.1, Nat.le_trans hmc.2.2 hlast_le_S⟩
        · intro k hk hkc
          have hget_c : ∀ {l1 l2 : List Nat} (hl : l1 = l2) {i : Nat} (h1 : i < l1.length) (h2 : i < l2.length),
              l1[i]'h1 = l2[i]'h2 := by intro l1 l2 hl; subst hl; intro _ _ _; rfl
          have hstep := hone.2.2.2.2.1 k hk
          rw [hget_c hcol_eq hkc (by rw [hcols_len]; exact hk)]
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceDIte] at hstep ⊢; exact hstep
          · simp only [hk0, ↓reduceDIte] at hstep ⊢
            rw [hget_c hcol_eq (by omega) (by rw [hcols_len]; dsimp only [len, start, stop, idx]; omega)]; exact hstep
    · rw [hfst]; intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases hmem_or x hx with hi | ⟨j, hj, hxj⟩
        · exact Or.inl hi
        · right; refine ⟨j, by omega, ?_⟩
          rw [hget_eq j (by rw [I.realizeOrdLoop_cols_len ha plan (m + 1) hm]; omega) (by simp [hacc_len]; omega),
              List.getElem_append_left (by omega)]
          exact hxj
      · right; refine ⟨m, by omega, ?_⟩
        rw [hget_eq m (by rw [I.realizeOrdLoop_cols_len ha plan (m + 1) hm]; omega) (by simp [hacc_len]),
            List.getElem_append_right (by omega)]; simp [hacc_len]; exact hx
    · intro j1 j2 hj1 hj2 hne_j x hx1 hx2
      rw [hget_eq j1 (by rw [I.realizeOrdLoop_cols_len ha plan (m + 1) hm]; omega) (by simp [hacc_len]; omega)] at hx1
      rw [hget_eq j2 (by rw [I.realizeOrdLoop_cols_len ha plan (m + 1) hm]; omega) (by simp [hacc_len]; omega)] at hx2
      by_cases h1 : j1 < m <;> by_cases h2 : j2 < m
      · rw [List.getElem_append_left (by omega)] at hx1
        rw [List.getElem_append_left (by omega)] at hx2
        exact hdisj_ord j1 j2 h1 h2 hne_j x hx1 hx2
      · have heq2 : j2 = m := by omega
        subst heq2
        rw [List.getElem_append_left (by omega)] at hx1
        rw [List.getElem_append_right (by omega)] at hx2; simp [hacc_len] at hx2
        exact (hone.2.2.1 x hx2).1 ((hpaths j1 h1).2.2.1 x hx1).1
      · have heq1 : j1 = m := by omega
        subst heq1
        rw [List.getElem_append_right (by omega)] at hx1; simp [hacc_len] at hx1
        rw [List.getElem_append_left (by omega)] at hx2
        exact (hone.2.2.1 x hx1).1 ((hpaths j2 h2).2.2.1 x hx2).1
      · omega
    · intro j hj x hxj hxi
      rw [hget_eq j (by rw [I.realizeOrdLoop_cols_len ha plan (m + 1) hm]; omega) (by simp [hacc_len]; omega)] at hxj
      by_cases hlt : j < m
      · rw [List.getElem_append_left (by omega)] at hxj
        exact hdisj_init j hlt x hxj hxi
      · have heqj : j = m := by omega
        subst heqj
        rw [List.getElem_append_right (by omega)] at hxj; simp [hacc_len] at hxj
        exact (hone.2.2.1 x hxj).1 (hsub_init x hxi)

/-! ### Part 2: Owner path lookup and top-level realized column definitions -/

/-- Unique path index `idx < plan.paths.length` containing positive pair `i < Ppos`. -/
def ownerPathIdx (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (i : Nat) : Nat :=
  findFirstNat (fun idx =>
    if h : idx < plan.paths.length then decide (i < plan.paths[idx].2.1) else false)
    plan.paths.length 0

theorem ownerPathIdx_spec (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (i : Nat) (hi : i < I.Ppos ha) :
    let idx := I.ownerPathIdx ha plan i
    ∃ hidx : idx < plan.paths.length,
      plan.paths[idx].1 ≤ i ∧ i < plan.paths[idx].2.1 := by
  rcases plan.covers_all with ⟨_, hp0⟩ | ⟨hpos, hlast⟩
  · omega
  · let pred : Nat → Bool := fun idx =>
      if h : idx < plan.paths.length then decide (i < plan.paths[idx].2.1) else false
    have hex : ∃ k, 0 ≤ k ∧ k ≤ plan.paths.length + 0 ∧ pred k = true := by
      refine ⟨plan.paths.length - 1, Nat.zero_le _, by omega, ?_⟩
      dsimp only [pred]; rw [dite_eq_left (by omega : plan.paths.length - 1 < plan.paths.length)]
      exact decide_eq_true (by omega)
    have h := findFirstNat_spec pred plan.paths.length 0 hex
    dsimp only [ownerPathIdx]
    change ∃ hidx : findFirstNat pred plan.paths.length 0 < plan.paths.length, _
    have ht := h.2.2.1
    let idx0 := findFirstNat pred plan.paths.length 0
    have ht' : pred idx0 = true := ht
    change ∃ hidx : idx0 < plan.paths.length, plan.paths[idx0].1 ≤ i ∧ i < plan.paths[idx0].2.1
    by_cases hlt : idx0 < plan.paths.length
    · dsimp only [pred] at ht'; rw [dite_eq_left hlt, decide_eq_true_iff] at ht'
      refine ⟨hlt, ?_, ht'⟩
      have hch := plan.chain idx0 hlt
      by_cases h0 : idx0 = 0
      · rw [ite_eq_left h0] at hch; omega
      · rw [ite_eq_right h0] at hch
        have hf : pred (idx0 - 1) = false := h.2.2.2 (idx0 - 1) (Nat.zero_le _) (by omega)
        dsimp only [pred] at hf
        rw [dite_eq_left (by omega : idx0 - 1 < plan.paths.length),
            decide_eq_false_iff_not] at hf
        omega
    · dsimp only [pred] at ht'; rw [dite_eq_right hlt] at ht'; cases ht'

theorem ownerPathIdx_unique (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {idx1 idx2 : Nat} (h1 : idx1 < plan.paths.length) (h2 : idx2 < plan.paths.length)
    {i : Nat} (hi1 : plan.paths[idx1].1 ≤ i ∧ i < plan.paths[idx1].2.1)
    (hi2 : plan.paths[idx2].1 ≤ i ∧ i < plan.paths[idx2].2.1) : idx1 = idx2 := by
  have hmono : ∀ a b : Nat, (hab : a < b) → (hb : b < plan.paths.length) →
      (plan.paths[a]'(by omega)).2.1 ≤ plan.paths[b].1 := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hch := plan.chain (b + 1) hb
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hch
      by_cases heq : a = b
      · subst heq; omega
      · have hprev := ih (by omega) (by omega)
        have hne := plan.nonempty_mem _ (List.getElem_mem (by omega : b < plan.paths.length))
        omega
  by_cases hlt : idx1 < idx2
  · have := hmono idx1 idx2 hlt h2; omega
  · by_cases hgt : idx2 < idx1
    · have := hmono idx2 idx1 hgt h1; omega
    · omega

/-- Final occupied list after all special and ordinary paths. -/
def ordFinalUsed (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  (I.realizeOrdLoop ha plan (I.ordPos ha plan).length).1

/-- List of column lists for all ordinary paths. -/
def ordFinalCols (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List (List Nat) :=
  (I.realizeOrdLoop ha plan (I.ordPos ha plan).length).2

/-- Free columns in `[1, D]` after all positive pairs are placed. -/
def freeAfterPos (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  (rangeClosed 1 I.D).filter (fun x => !(I.ordFinalUsed ha plan).contains x)

/-- Top `P - Ppos` free columns for zero pairs. -/
def zeroCols (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  (I.freeAfterPos ha plan).drop ((I.freeAfterPos ha plan).length - (I.P - I.Ppos ha))

theorem ordFinalUsed_length (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.ordFinalUsed ha plan).length = I.G + I.g + I.H + I.Ppos ha := by
  have hspec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have htot := I.plan_len_sum_eq_Ppos ha plan
  unfold ordFinalUsed; have := hspec.2.1; omega

theorem freeAfterPos_length (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.freeAfterPos ha plan).length = I.D - (I.G + I.g + I.H + I.Ppos ha) := by
  have hspec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have hcomp := length_filter_complement (rangeClosed 1 I.D) (fun x => (I.ordFinalUsed ha plan).contains x)
  have hrc : (rangeClosed 1 I.D).length = I.D := by rw [rangeClosed_length]; omega
  have hused_f := filter_rangeClosed_contains_length hspec.1 hspec.2.2.2.1
  have hulen := I.ordFinalUsed_length ha plan
  unfold freeAfterPos ordFinalUsed at *; omega

theorem zeroCols_length (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.zeroCols ha plan).length = I.P - I.Ppos ha := by
  have hfl := I.freeAfterPos_length ha plan
  have hR_le_2a : I.R ≤ 2 * I.a := by have := (I.count_identities ha).2.2.2.2.2.2.2.1; omega
  have h4a_lt_D : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
  have hPpos := I.Ppos_le_P ha
  unfold zeroCols; rw [List.length_drop]; unfold R at hR_le_2a; omega

theorem zeroCols_pairwise_lt (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.zeroCols ha plan).Pairwise (· < ·) :=
  (filter_pairwise_lt (rangeClosed_pairwise_lt 1 I.D) _).drop

theorem zeroCols_spec (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (k : Nat) (hk : k < (I.zeroCols ha plan).length) :
    I.D - I.R < (I.zeroCols ha plan)[k] ∧
    (I.zeroCols ha plan)[k] ≤ I.D ∧
    (I.zeroCols ha plan)[k] ∉ I.ordFinalUsed ha plan := by
  have hfl := I.freeAfterPos_length ha plan
  have hzl := I.zeroCols_length ha plan
  have hPpos := I.Ppos_le_P ha
  have hR_le_2a : I.R ≤ 2 * I.a := by have := (I.count_identities ha).2.2.2.2.2.2.2.1; omega
  have h4a_lt_D : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
  have hdrop : (I.zeroCols ha plan)[k] =
      (I.freeAfterPos ha plan)[(I.freeAfterPos ha plan).length - (I.P - I.Ppos ha) + k]'(by unfold R at hR_le_2a; omega) :=
    List.getElem_drop
  rw [hdrop]
  have hmem_free := List.getElem_mem (l := I.freeAfterPos ha plan)
    (n := (I.freeAfterPos ha plan).length - (I.P - I.Ppos ha) + k) (by unfold R at hR_le_2a; omega)
  have hmf := List.mem_filter.mp hmem_free
  have hrc := mem_rangeClosed.mp hmf.1
  have hnot : (I.freeAfterPos ha plan)[(I.freeAfterPos ha plan).length - (I.P - I.Ppos ha) + k]'(by unfold R at hR_le_2a; omega) ∉
      I.ordFinalUsed ha plan := by
    intro hc; have ht := List.contains_iff_mem.mpr hc
    have hf := hmf.2; rw [ht] at hf; cases hf
  have hge := strict_getElem_ge (l := I.freeAfterPos ha plan)
    (filter_pairwise_lt (rangeClosed_pairwise_lt 1 I.D) _)
    (fun x hx => (mem_rangeClosed.mp (List.mem_filter.mp hx).1).1)
    (i := (I.freeAfterPos ha plan).length - (I.P - I.Ppos ha) + k) (by unfold R at hR_le_2a; omega)
  refine ⟨by unfold R at hR_le_2a ⊢; omega, hrc.2, hnot⟩

/-- Realized column `p(i)` for pair `i : Fin P`. -/
def pCol (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (i : Fin I.P) : Nat :=
  if hi : i.val < I.Ppos ha then
    let idx := I.ownerPathIdx ha plan i.val
    if hidx : idx < plan.paths.length then
      if plan.paths[idx].2.2 then
        I.specCol ((I.specPos ha plan).idxOf idx)
      else
        let j := (I.ordPos ha plan).idxOf idx
        if hj : j < (I.ordFinalCols ha plan).length then
          let cols := (I.ordFinalCols ha plan)[j]
          let k := i.val - plan.paths[idx].1
          if hk : k < cols.length then cols[k] else 0
        else 0
    else 0
  else
    (I.zeroCols ha plan)[i.val - I.Ppos ha]'(by rw [I.zeroCols_length ha plan]; omega)

/-- Realized predecessor `y(i)` for pair `i : Fin P`. -/
def pPred (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (i : Fin I.P) : Nat :=
  if hi : i.val < I.Ppos ha then
    let idx := I.ownerPathIdx ha plan i.val
    if hidx : idx < plan.paths.length then
      let g : Fin I.G := ⟨I.G - I.M ha + idx, by have := plan.length_le; have := I.M_le_G ha; omega⟩
      if plan.paths[idx].2.2 then
        I.guardSrc ha plan g
      else
        let k := i.val - plan.paths[idx].1
        if k = 0 then
          I.guardSrc ha plan g
        else
          let j := (I.ordPos ha plan).idxOf idx
          if hj : j < (I.ordFinalCols ha plan).length then
            let cols := (I.ordFinalCols ha plan)[j]
            if hk : k - 1 < cols.length then cols[k - 1] else 0
          else 0
    else 0
  else
    I.pCol ha plan i

/-- Final row-3 offset for guard `g : Fin G`. -/
def gEnd (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (g : Fin I.G) : Nat :=
  if h1 : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + plan.paths.length then
    let idx := g.val - (I.G - I.M ha)
    if hidx : idx < plan.paths.length then
      if plan.paths[idx].2.2 then
        I.specCol ((I.specPos ha plan).idxOf idx)
      else
        let j := (I.ordPos ha plan).idxOf idx
        if hj : j < (I.ordFinalCols ha plan).length then
          let cols := (I.ordFinalCols ha plan)[j]
          if hpos : 0 < cols.length then cols[cols.length - 1] else 0
        else 0
    else I.guardSrc ha plan g
  else I.guardSrc ha plan g

/-! ### Part 3: Basic evaluation, bounds, disjointness, and injectivity of `pCol` -/

theorem pCol_spec_eq (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (i : Fin I.P) (hi : i.val < I.Ppos ha)
    (hsp : plan.paths[I.ownerPathIdx ha plan i.val]'(I.ownerPathIdx_spec ha plan i.val hi).1 |>.2.2 = true) :
    let idx := I.ownerPathIdx ha plan i.val
    let l := (I.specPos ha plan).idxOf idx
    l < (I.specPos ha plan).length ∧
    I.pCol ha plan i = I.specCol l ∧
    I.pPred ha plan i = I.guardSrc ha plan ⟨I.G - I.M ha + idx, by have := (I.ownerPathIdx_spec ha plan i.val hi).1; have := plan.length_le; have := I.M_le_G ha; omega⟩ ∧
    i.val = (plan.paths[idx]'(I.ownerPathIdx_spec ha plan i.val hi).1).1 := by
  have hown := I.ownerPathIdx_spec ha plan i.val hi
  have hidx := hown.1
  have hmem : I.ownerPathIdx ha plan i.val ∈ I.specPos ha plan :=
    (I.mem_specPos_iff ha plan _).mpr ⟨hidx, hsp⟩
  have hlen1 := plan.special_len _ hidx hsp
  refine ⟨idxOf_lt_of_mem hmem, ?_, ?_, by have := hown.2; omega⟩
  · unfold pCol; rw [dite_eq_left hi, dite_eq_left hidx]; simp only [hsp, ↓reduceIte]
  · unfold pPred; rw [dite_eq_left hi, dite_eq_left hidx]; simp only [hsp, ↓reduceIte]

theorem pCol_ord_eq (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (i : Fin I.P) (hi : i.val < I.Ppos ha)
    (hord : plan.paths[I.ownerPathIdx ha plan i.val]'(I.ownerPathIdx_spec ha plan i.val hi).1 |>.2.2 = false) :
    let idx := I.ownerPathIdx ha plan i.val
    let j := (I.ordPos ha plan).idxOf idx
    ∃ hj : j < (I.ordPos ha plan).length,
      let cols := (I.ordFinalCols ha plan)[j]'(by unfold ordFinalCols; rw [I.realizeOrdLoop_cols_len ha plan _ (Nat.le_refl _)]; exact hj)
      let k := i.val - (plan.paths[idx]'(I.ownerPathIdx_spec ha plan i.val hi).1).1
      ∃ hk : k < cols.length,
        (I.ordPos ha plan)[j] = idx ∧
        I.pCol ha plan i = cols[k] ∧
        I.pPred ha plan i =
          (if _ : k = 0 then
            I.guardSrc ha plan ⟨I.G - I.M ha + idx, by have := (I.ownerPathIdx_spec ha plan i.val hi).1; have := plan.length_le; have := I.M_le_G ha; omega⟩
           else cols[k - 1]'(by omega)) := by
  have hown := I.ownerPathIdx_spec ha plan i.val hi
  have hidx := hown.1
  have hmem : I.ownerPathIdx ha plan i.val ∈ I.ordPos ha plan :=
    (I.mem_ordPos_iff ha plan _).mpr ⟨hidx, hord⟩
  have hj_lt : (I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val) < (I.ordPos ha plan).length :=
    idxOf_lt_of_mem hmem
  have hget_ord : (I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj_lt =
      I.ownerPathIdx ha plan i.val := getElem_idxOf_of_mem hmem
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have hpj := hordSpec.2.2.2.2.1 _ hj_lt
  have hclen : ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'(by
      unfold ordFinalCols; rw [I.realizeOrdLoop_cols_len ha plan _ (Nat.le_refl _)]; exact hj_lt)).length =
      (plan.paths[I.ownerPathIdx ha plan i.val]'hidx).2.1 - (plan.paths[I.ownerPathIdx ha plan i.val]'hidx).1 := by
    have h1 := hpj.1
    have hpeq : plan.paths[(I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj_lt]'(((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj_lt)).1) =
        plan.paths[I.ownerPathIdx ha plan i.val]'hidx := by
      have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
          a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ h; subst h; rfl
      exact hcongr _ _ hget_ord
    rw [hpeq] at h1; exact h1
  have hk_lt : i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hidx).1 <
      ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'(by
        unfold ordFinalCols; rw [I.realizeOrdLoop_cols_len ha plan _ (Nat.le_refl _)]; exact hj_lt)).length := by
    have := hown.2; omega
  refine ⟨hj_lt, hk_lt, hget_ord, ?_, ?_⟩
  · unfold pCol
    rw [dite_eq_left hi, dite_eq_left hidx]
    simp only [hord, Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_left (by unfold ordFinalCols; rw [I.realizeOrdLoop_cols_len ha plan _ (Nat.le_refl _)]; exact hj_lt),
        dite_eq_left hk_lt]
  · unfold pPred
    rw [dite_eq_left hi, dite_eq_left hidx]
    simp only [hord, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hidx).1 = 0
    · simp only [h0, ↓reduceIte, ↓reduceDIte]
    · simp only [h0, ↓reduceIte, ↓reduceDIte]
      rw [dite_eq_left (by unfold ordFinalCols; rw [I.realizeOrdLoop_cols_len ha plan _ (Nat.le_refl _)]; exact hj_lt),
          dite_eq_left (by omega)]

theorem pCol_zero_eq (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (i : Fin I.P) (hi : I.Ppos ha ≤ i.val) :
    I.pCol ha plan i = (I.zeroCols ha plan)[i.val - I.Ppos ha]'(by rw [I.zeroCols_length ha plan]; omega) ∧
    I.pPred ha plan i = I.pCol ha plan i := by
  have hnot : ¬ i.val < I.Ppos ha := by omega
  exact ⟨by unfold pCol; rw [dite_eq_right hnot], by unfold pPred; rw [dite_eq_right hnot]⟩

theorem pCol_bounds (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (i : Fin I.P) :
    I.G + I.g + I.H < I.pCol ha plan i ∧ I.pCol ha plan i ≤ I.D := by
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  by_cases hi : i.val < I.Ppos ha
  · have hown := I.ownerPathIdx_spec ha plan i.val hi
    cases hsp : (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).2.2 with
    | true =>
      rcases I.pCol_spec_eq ha plan i hi hsp with ⟨hl_lt, hcol, _, _⟩
      rw [hcol]
      have hsb := I.specCol_bounds ha plan _ hl_lt
      exact ⟨I.specCol_gt_init ha _, by omega⟩
    | false =>
      rcases I.pCol_ord_eq ha plan i hi hsp with ⟨hj, hk, _, hcol, _⟩
      rw [hcol]
      have hpj := (hordSpec.2.2.2.2.1 _ hj).2.2.1 _ (List.getElem_mem hk)
      have hfb := I.forbList_props ha plan
      have hGgL := I.G_add_g_le_prefixEndL ha plan
      have hS_le : I.S ⟨I.G - I.M ha + (I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj,
          by have := ((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1; have := plan.length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha ≤ I.D :=
        Nat.min_le_left _ _
      omega
  · have hge : I.Ppos ha ≤ i.val := by omega
    rw [(I.pCol_zero_eq ha plan i hge).1]
    have hzg := I.zeroCols_spec ha plan (i.val - I.Ppos ha) (by rw [I.zeroCols_length ha plan]; omega)
    have hGgH := I.G_add_g_add_H_le_two_a ha
    have hR2a : I.R ≤ 2 * I.a := by have := (I.count_identities ha).2.2.2.2.2.2.2.1; omega
    have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
    omega

theorem pCol_ne_initBase (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (i : Fin I.P) :
    (∀ r < I.G + I.g, I.pCol ha plan i ≠ I.skipCross ha r) ∧
    (∀ j : Fin I.H, I.pCol ha plan i ≠ I.crossX ha j) := by
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have hmem_skip : ∀ r < I.G + I.g, I.skipCross ha r ∈ I.initUsedList ha plan := fun r hr =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩))
  have hmem_cross : ∀ j : Fin I.H, I.crossX ha j ∈ I.initUsedList ha plan := fun j =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  by_cases hi : i.val < I.Ppos ha
  · have hown := I.ownerPathIdx_spec ha plan i.val hi
    cases hsp : (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).2.2 with
    | true =>
      rcases I.pCol_spec_eq ha plan i hi hsp with ⟨_, hcol, _, _⟩
      rw [hcol]
      refine ⟨fun r hr heq => ?_, fun j heq => ?_⟩
      · have := (I.skipCross_bounds ha r).2
        have := I.specCol_gt_init ha ((I.specPos ha plan).idxOf (I.ownerPathIdx ha plan i.val))
        omega
      · have := I.specCol_gt_cross ha ((I.specPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)) j; omega
    | false =>
      rcases I.pCol_ord_eq ha plan i hi hsp with ⟨hj, hk, _, hcol, _⟩
      rw [hcol]
      have hnot := hordSpec.2.2.2.2.2.2.2 _ hj _ (List.getElem_mem hk)
      exact ⟨fun r hr heq => hnot (heq ▸ hmem_skip r hr), fun j heq => hnot (heq ▸ hmem_cross j)⟩
  · have hge : I.Ppos ha ≤ i.val := by omega
    rw [(I.pCol_zero_eq ha plan i hge).1]
    have hnot := (I.zeroCols_spec ha plan (i.val - I.Ppos ha) (by rw [I.zeroCols_length ha plan]; omega)).2.2
    exact ⟨fun r hr heq => hnot (hordSpec.2.2.1 _ (heq ▸ hmem_skip r hr)),
           fun j heq => hnot (hordSpec.2.2.1 _ (heq ▸ hmem_cross j))⟩

theorem pCol_mem_ordFinalUsed (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (i : Fin I.P) (hi : i.val < I.Ppos ha) : I.pCol ha plan i ∈ I.ordFinalUsed ha plan := by
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have hown := I.ownerPathIdx_spec ha plan i.val hi
  cases hsp : (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).2.2 with
  | true =>
    rcases I.pCol_spec_eq ha plan i hi hsp with ⟨hl, hc, _, _⟩
    rw [hc]; exact hordSpec.2.2.1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hl, rfl⟩))
  | false =>
    rcases I.pCol_ord_eq ha plan i hi hsp with ⟨hj, hk, _, hc, _⟩
    rw [hc]; exact ((hordSpec.2.2.2.2.1 _ hj).2.2.1 _ (List.getElem_mem hk)).1

theorem pCol_inj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {i1 i2 : Fin I.P} (heq : I.pCol ha plan i1 = I.pCol ha plan i2) : i1 = i2 := by
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have hclen : (I.ordFinalCols ha plan).length = (I.ordPos ha plan).length :=
    I.realizeOrdLoop_cols_len ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  by_cases h1 : i1.val < I.Ppos ha <;> by_cases h2 : i2.val < I.Ppos ha
  · have ho1 := I.ownerPathIdx_spec ha plan i1.val h1
    have ho2 := I.ownerPathIdx_spec ha plan i2.val h2
    cases hs1 : (plan.paths[I.ownerPathIdx ha plan i1.val]'ho1.1).2.2 <;>
    cases hs2 : (plan.paths[I.ownerPathIdx ha plan i2.val]'ho2.1).2.2
    · rcases I.pCol_ord_eq ha plan i1 h1 hs1 with ⟨hj1, hk1, hgo1, hc1, _⟩
      rcases I.pCol_ord_eq ha plan i2 h2 hs2 with ⟨hj2, hk2, hgo2, hc2, _⟩
      rw [hc1, hc2] at heq
      have hj_eq : (I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i1.val) =
          (I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i2.val) := by
        by_cases hne : (I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i1.val) ≠
            (I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i2.val)
        · exfalso
          have := hordSpec.2.2.2.2.2.2.1 _ _ hj1 hj2 hne _ (List.getElem_mem hk1)
          rw [heq] at this; exact this (List.getElem_mem hk2)
        · omega
      have hidx_eq : I.ownerPathIdx ha plan i1.val = I.ownerPathIdx ha plan i2.val := by
        rw [← hgo1, ← hgo2]; congr 1
      have hpw : ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i1.val)]'(by omega)).Pairwise (· < ·) :=
        (hordSpec.2.2.2.2.1 _ hj1).2.1
      have hget2 : (I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i2.val)]'(by omega) =
          (I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i1.val)]'(by omega) := by
        congr 1; exact hj_eq.symm
      have hk2' : i2.val - (plan.paths[I.ownerPathIdx ha plan i2.val]'ho2.1).1 <
          ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i1.val)]'(by omega)).length := by
        rw [← hget2]; exact hk2
      have hget_elem : ∀ {l1 l2 : List Nat} (hl : l1 = l2) {k : Nat} (h1' : k < l1.length) (h2' : k < l2.length),
          l1[k]'h1' = l2[k]'h2' := by intro l1 l2 hl; subst hl; intro _ _ _; rfl
      have heq' : ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i1.val)]'(by omega))[i1.val - (plan.paths[I.ownerPathIdx ha plan i1.val]'ho1.1).1]'hk1 =
          ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i1.val)]'(by omega))[i2.val - (plan.paths[I.ownerPathIdx ha plan i2.val]'ho2.1).1]'hk2' := by
        rw [heq]; exact hget_elem hget2 hk2 hk2'
      have hk_eq : i1.val - (plan.paths[I.ownerPathIdx ha plan i1.val]'ho1.1).1 =
          i2.val - (plan.paths[I.ownerPathIdx ha plan i2.val]'ho2.1).1 := by
        by_cases hlt : i1.val - (plan.paths[I.ownerPathIdx ha plan i1.val]'ho1.1).1 <
            i2.val - (plan.paths[I.ownerPathIdx ha plan i2.val]'ho2.1).1
        · have := pairwise_lt_getElem hpw hk1 hk2' hlt; omega
        · by_cases hgt : i2.val - (plan.paths[I.ownerPathIdx ha plan i2.val]'ho2.1).1 <
              i1.val - (plan.paths[I.ownerPathIdx ha plan i1.val]'ho1.1).1
          · have := pairwise_lt_getElem hpw hk2' hk1 hgt; omega
          · omega
      have hcongr_p : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
          a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ h; subst h; rfl
      have hp_eq : (plan.paths[I.ownerPathIdx ha plan i1.val]'ho1.1).1 =
          (plan.paths[I.ownerPathIdx ha plan i2.val]'ho2.1).1 :=
        congrArg Prod.fst (hcongr_p ho1.1 ho2.1 hidx_eq)
      have := ho1.2; have := ho2.2
      exact Fin.ext (by omega)
    · rcases I.pCol_ord_eq ha plan i1 h1 hs1 with ⟨hj1, hk1, _, hc1, _⟩
      rcases I.pCol_spec_eq ha plan i2 h2 hs2 with ⟨hl2, hc2, _, _⟩
      rw [hc1, hc2] at heq; exfalso
      have hmem_sp : I.specCol ((I.specPos ha plan).idxOf (I.ownerPathIdx ha plan i2.val)) ∈ I.initUsedList ha plan :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hl2, rfl⟩)
      exact hordSpec.2.2.2.2.2.2.2 _ hj1 _ (List.getElem_mem hk1) (heq ▸ hmem_sp)
    · rcases I.pCol_spec_eq ha plan i1 h1 hs1 with ⟨hl1, hc1, _, _⟩
      rcases I.pCol_ord_eq ha plan i2 h2 hs2 with ⟨hj2, hk2, _, hc2, _⟩
      rw [hc1, hc2] at heq; exfalso
      have hmem_sp : I.specCol ((I.specPos ha plan).idxOf (I.ownerPathIdx ha plan i1.val)) ∈ I.initUsedList ha plan :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hl1, rfl⟩)
      exact hordSpec.2.2.2.2.2.2.2 _ hj2 _ (List.getElem_mem hk2) (heq.symm ▸ hmem_sp)
    · rcases I.pCol_spec_eq ha plan i1 h1 hs1 with ⟨_, hc1, _, hi1_eq⟩
      rcases I.pCol_spec_eq ha plan i2 h2 hs2 with ⟨_, hc2, _, hi2_eq⟩
      rw [hc1, hc2] at heq; unfold specCol at heq
      have hidx_eq : I.ownerPathIdx ha plan i1.val = I.ownerPathIdx ha plan i2.val := by
        have hm1 := (I.mem_specPos_iff ha plan _).mpr ⟨ho1.1, hs1⟩
        have hm2 := (I.mem_specPos_iff ha plan _).mpr ⟨ho2.1, hs2⟩
        rw [← getElem_idxOf_of_mem hm1, ← getElem_idxOf_of_mem hm2]
        congr 1; omega
      have hcongr_p : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
          a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ h; subst h; rfl
      have hp_eq : (plan.paths[I.ownerPathIdx ha plan i1.val]'ho1.1).1 =
          (plan.paths[I.ownerPathIdx ha plan i2.val]'ho2.1).1 :=
        congrArg Prod.fst (hcongr_p ho1.1 ho2.1 hidx_eq)
      exact Fin.ext (by omega)
  · exfalso
    have hge2 : I.Ppos ha ≤ i2.val := by omega
    rw [(I.pCol_zero_eq ha plan i2 hge2).1] at heq
    exact (I.zeroCols_spec ha plan (i2.val - I.Ppos ha) (by rw [I.zeroCols_length ha plan]; omega)).2.2
      (heq ▸ I.pCol_mem_ordFinalUsed ha plan i1 h1)
  · exfalso
    have hge1 : I.Ppos ha ≤ i1.val := by omega
    rw [(I.pCol_zero_eq ha plan i1 hge1).1] at heq
    exact (I.zeroCols_spec ha plan (i1.val - I.Ppos ha) (by rw [I.zeroCols_length ha plan]; omega)).2.2
      (heq.symm ▸ I.pCol_mem_ordFinalUsed ha plan i2 h2)
  · have hge1 : I.Ppos ha ≤ i1.val := by omega
    have hge2 : I.Ppos ha ≤ i2.val := by omega
    rw [(I.pCol_zero_eq ha plan i1 hge1).1, (I.pCol_zero_eq ha plan i2 hge2).1] at heq
    have hzl := I.zeroCols_length ha plan
    by_cases hlt : i1.val - I.Ppos ha < i2.val - I.Ppos ha
    · have := pairwise_lt_getElem (I.zeroCols_pairwise_lt ha plan) (by omega) (by omega) hlt; omega
    · by_cases hgt : i2.val - I.Ppos ha < i1.val - I.Ppos ha
      · have := pairwise_lt_getElem (I.zeroCols_pairwise_lt ha plan) (by omega) (by omega) hgt; omega
      · exact Fin.ext (by omega)

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
