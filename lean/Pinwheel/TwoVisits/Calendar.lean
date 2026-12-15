import Pinwheel.Basic
import Pinwheel.Density
import Pinwheel.Schedule

namespace Pinwheel.TwoVisits

/-! ## Compact schedule bound & trailing task reduction -/

/-- Total number of visits required by a mixed schedule. -/
def totalQuota {ds : List Nat} (q : Fin ds.length → Nat) : Nat :=
  ((List.finRange ds.length).map q).sum

/-- In a compact schedule, every used day is at most `totalQuota q`. -/
theorem compact_visit_le_totalQuota {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (hcomp : S.IsCompact)
    (i : Fin ds.length) (t : Nat) (ht : t ∈ S.visits i) :
    t ≤ totalQuota q := by
  -- Every day `1 ≤ g ≤ t` is used by some task, giving an injection `Fin t → Σ j, Fin (q j)`.
  -- Equivalently, the flattened list of all visits has length `totalQuota q` and contains `1, ..., t`.
  let allVisits : List Nat := (List.finRange ds.length).flatMap S.visits
  have hlen_all : allVisits.length = totalQuota q := by
    unfold allVisits totalQuota
    have : ∀ (l : List (Fin ds.length)),
        (l.flatMap S.visits).length = (l.map q).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
                   S.length_eq x, ih]
    exact this (List.finRange ds.length)
  have hsub : ∀ g, 1 ≤ g → g ≤ t → g ∈ allVisits := by
    intro g hg1 hgt
    have hused : S.UsedDay g := by
      by_cases hlt : g < t
      · exact hcomp t ⟨i, ht⟩ g (by omega) hlt
      · have heq : g = t := by omega
        exact heq ▸ ⟨i, ht⟩
    rcases hused with ⟨j, hj⟩
    unfold allVisits
    rw [List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, hj⟩
  -- Every element of `[1, ..., t]` belongs to `allVisits`, so `t ≤ allVisits.length`.
  have hrange_le : ∀ (m : Nat) (l : List Nat),
      (∀ g, 1 ≤ g → g ≤ m → g ∈ l) → m ≤ l.length := by
    intro m
    induction m with
    | zero => intro _ _; exact Nat.zero_le _
    | succ m ih =>
      intro l hl
      have hmem : m + 1 ∈ l := hl (m + 1) (by omega) (Nat.le_refl _)
      let l' := l.erase (m + 1)
      have hl'_len : l'.length + 1 = l.length := by
        have hpos : 0 < l.length := List.length_pos_of_mem hmem
        dsimp only [l']
        rw [List.length_erase_of_mem hmem]
        omega
      have hl' : ∀ g, 1 ≤ g → g ≤ m → g ∈ l' := by
        intro g hg1 hgm
        have hgm' : g ∈ l := hl g hg1 (by omega)
        have hne : g ≠ m + 1 := by omega
        exact (List.mem_erase_of_ne hne).mpr hgm'
      have hrec := ih l' hl'
      omega
  rw [← hlen_all]
  exact hrange_le t allVisits hsub

/-- Trailing task reduction: if `2 * init.length + 1 ≤ d` and `init` admits a 2-visit schedule,
then `init ++ [d]` also admits a 2-visit schedule (by compacting `init` into `[1, 2n]`
and placing `d` on days `2n + 1, 2n + 2`). -/
theorem feasible_append_trailing {init : List Nat} {d : Nat}
    (hd : 2 * init.length + 1 ≤ d) (hinit : Feasible 2 init) :
    Feasible 2 (init ++ [d]) := by
  rcases hinit with ⟨S₀⟩
  rcases exists_compact_schedule S₀ with ⟨S, hcomp⟩
  have htot : totalQuota (ds := init) (fun _ => 2) = 2 * init.length := by
    unfold totalQuota
    have : ∀ (l : List (Fin init.length)), (l.map (fun _ => 2)).sum = 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [this, List.length_finRange]
  have hbound : ∀ (i : Fin init.length) (t : Nat), t ∈ S.visits i → t ≤ 2 * init.length := by
    intro i t ht
    have := compact_visit_le_totalQuota S hcomp i t ht
    omega
  refine ⟨{
    visits := fun i =>
      if hi : i.val < init.length then S.visits ⟨i.val, hi⟩
      else [2 * init.length + 1, 2 * init.length + 2]
    length_eq := fun i => by
      split
      · exact S.length_eq _
      · rfl
    valid := fun i => by
      split
      · rename_i hi
        have hget : (init ++ [d])[i] = init[i.val]'hi := by
          exact List.getElem_append_left hi
        rw [hget]
        exact S.valid ⟨i.val, hi⟩
      · rename_i hi
        have hilen : i.val = init.length := by
          have := i.isLt
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega
        have hget : (init ++ [d])[i] = d := by
          have h1 : (init ++ [d])[i] = (init ++ [d])[i.val]'i.isLt := rfl
          rw [h1, List.getElem_append_right (by omega)]
          simp [hilen]
        rw [hget, validVisits_two_iff]
        omega
    disjoint := fun i j t hi hj => by
      split at hi <;> split at hj
      · rename_i hi' hj'
        have := S.disjoint ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ t hi hj
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · rename_i hi' hj'
        have h1 := hbound ⟨i.val, hi'⟩ t hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        omega
      · rename_i hi' hj'
        have h1 := hbound ⟨j.val, hj'⟩ t hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        omega
      · rename_i hi' hj'
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        simp only [List.length_append, List.length_cons, List.length_nil] at hi_lt hj_lt
        exact Fin.ext (by omega)
  }⟩

/-! ## Reserved-day representation and EDF calendar matching -/

/-- Count of reserved days `≤ u` in a reservation list `res` of `(reservedDay, deadline)` pairs. -/
def countReserved (res : List (Nat × Nat)) (u : Nat) : Nat :=
  res.countP (fun pd => decide (pd.1 ≤ u))

/-- Count of tasks whose due date `p + d` is `≤ u`. -/
def countDue (res : List (Nat × Nat)) (u : Nat) : Nat :=
  res.countP (fun pd => decide (pd.1 + pd.2 ≤ u))

theorem countReserved_append (r₁ r₂ : List (Nat × Nat)) (u : Nat) :
    countReserved (r₁ ++ r₂) u = countReserved r₁ u + countReserved r₂ u :=
  List.countP_append

theorem countDue_append (r₁ r₂ : List (Nat × Nat)) (u : Nat) :
    countDue (r₁ ++ r₂) u = countDue r₁ u + countDue r₂ u :=
  List.countP_append

theorem countReserved_perm {r₁ r₂ : List (Nat × Nat)} (hp : r₁.Perm r₂) (u : Nat) :
    countReserved r₁ u = countReserved r₂ u :=
  hp.countP_eq _

theorem countDue_perm {r₁ r₂ : List (Nat × Nat)} (hp : r₁.Perm r₂) (u : Nat) :
    countDue r₁ u = countDue r₂ u :=
  hp.countP_eq _

/-- Insertion sort by due date `p + d` (simple, total, and trivial to prove `Perm` and `Pairwise`). -/
private def insertByDue (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys =>
    if x.1 + x.2 ≤ y.1 + y.2 then x :: y :: ys else y :: insertByDue x ys

private def sortByDue : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertByDue x (sortByDue xs)

private theorem insertByDue_perm (x : Nat × Nat) (l : List (Nat × Nat)) :
    (insertByDue x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertByDue
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem sortByDue_perm (l : List (Nat × Nat)) : (sortByDue l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    exact (insertByDue_perm x (sortByDue xs)).trans (List.Perm.cons x ih)

private theorem insertByDue_pairwise (x : Nat × Nat) {l : List (Nat × Nat)}
    (hl : l.Pairwise (fun a b => a.1 + a.2 ≤ b.1 + b.2)) :
    (insertByDue x l).Pairwise (fun a b => a.1 + a.2 ≤ b.1 + b.2) := by
  induction l with
  | nil => simp [insertByDue]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    unfold insertByDue
    split
    · rename_i hle
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hle
      · exact Nat.le_trans hle (hl.1 z hz)
    · rename_i hgt
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      have hmem := (insertByDue_perm x ys).mem_iff.mp hz
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · omega
      · exact hl.1 z hmem

private theorem sortByDue_pairwise (l : List (Nat × Nat)) :
    (sortByDue l).Pairwise (fun a b => a.1 + a.2 ≤ b.1 + b.2) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertByDue_pairwise x ih

/-- The free slots in `1, ..., N` not in `reserved`. -/
private def freeSlots (N : Nat) (reserved : List Nat) : List Nat :=
  ((List.range N).map (· + 1)).filter (fun t => decide (t ∉ reserved))

private theorem range_map_succ_nodup (N : Nat) :
    ((List.range N).map (· + 1)).Nodup := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb heq
    rw [List.mem_map] at ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases ha with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega

private theorem range_map_succ_pairwise_lt (N : Nat) :
    ((List.range N).map (· + 1)).Pairwise (· < ·) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_map] at ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases ha with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega

private theorem range_map_succ_mem {N x : Nat} :
    x ∈ (List.range N).map (· + 1) ↔ 1 ≤ x ∧ x ≤ N := by
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩

private theorem countP_range_le_add (u N : Nat) (reserved : List Nat)
    (hres_nodup : reserved.Nodup) (hres_bounds : ∀ p ∈ reserved, 1 ≤ p ∧ p ≤ N)
    (hu : u ≤ N) :
    (freeSlots N reserved).countP (fun t => decide (t ≤ u)) +
    reserved.countP (fun p => decide (p ≤ u)) = u := by
  -- Induction on `u`: day `u + 1` belongs to either `reserved` or `freeSlots N reserved` (exclusively).
  induction u with
  | zero =>
    have h1 : (freeSlots N reserved).countP (fun t => decide (t ≤ 0)) = 0 := by
      rw [List.countP_eq_zero]
      intro t ht
      unfold freeSlots at ht
      rw [List.mem_filter, range_map_succ_mem] at ht
      simp only [decide_eq_true_iff]
      omega
    have h2 : reserved.countP (fun p => decide (p ≤ 0)) = 0 := by
      rw [List.countP_eq_zero]
      intro p hp
      have := hres_bounds p hp
      simp only [decide_eq_true_iff]
      omega
    omega
  | succ u ih =>
    have countP_step : ∀ (l : List Nat), l.Nodup →
        l.countP (fun t => decide (t ≤ u + 1)) =
        l.countP (fun t => decide (t ≤ u)) + (if u + 1 ∈ l then 1 else 0) := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ihs =>
        rw [List.nodup_cons] at hl
        simp only [List.countP_cons, List.mem_cons, ihs hl.2]
        by_cases hxu : x = u + 1
        · subst hxu
          have h2 : decide (u + 1 ≤ u) = false := decide_eq_false (by omega)
          simp [h2, hl.1]
        · have hiff : (x ≤ u + 1) ↔ (x ≤ u) := by omega
          have hdec : decide (x ≤ u + 1) = decide (x ≤ u) := by
            by_cases h : x ≤ u
            · simp [h, hiff.mpr h]
            · have h' : ¬ x ≤ u + 1 := fun h1 => h (hiff.mp h1)
              simp [h, h']
          have hne : u + 1 ≠ x := fun h => hxu h.symm
          simp [hdec, hne]
          omega
    have hfs_nodup : (freeSlots N reserved).Nodup := (range_map_succ_nodup N).filter _
    rw [countP_step _ hfs_nodup, countP_step _ hres_nodup]
    have hrec := ih (by omega)
    have hmem_fs : u + 1 ∈ freeSlots N reserved ↔ u + 1 ∉ reserved := by
      unfold freeSlots
      rw [List.mem_filter, range_map_succ_mem, decide_eq_true_iff]
      exact ⟨fun h => h.2, fun h => ⟨⟨by omega, hu⟩, h⟩⟩
    by_cases h : u + 1 ∈ reserved
    · have hnot : u + 1 ∉ freeSlots N reserved := fun h' => hmem_fs.mp h' h
      simp [h, hnot]
      omega
    · have hyes : u + 1 ∈ freeSlots N reserved := hmem_fs.mpr h
      simp [h, hyes]
      omega

private theorem pairwise_le_getElem {l : List (Nat × Nat)}
    (hp : l.Pairwise (fun a b => a.1 + a.2 ≤ b.1 + b.2))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i].1 + l[i].2 ≤ l[j].1 + l[j].2 := by
  by_cases heq : i = j
  · subst heq; exact Nat.le_refl _
  · exact List.pairwise_iff_getElem.mp hp i j hi hj (by omega)

private theorem pairwise_lt_getElem {l : List Nat}
    (hp : l.Pairwise (· < ·)) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (hij : i < j) : l[i] < l[j] :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

/-- If a strictly increasing list `slots` has at least `j + 1` elements `≤ u`, then `slots[j] ≤ u`. -/
private theorem getElem_le_of_countP_ge {slots : List Nat}
    (hp : slots.Pairwise (· < ·)) {j u : Nat} (hj : j < slots.length)
    (hcnt : j + 1 ≤ slots.countP (fun t => decide (t ≤ u))) :
    slots[j] ≤ u := by
  apply Classical.byContradiction
  intro hgt
  -- Every element at index `k ≥ j` is `≥ slots[j] > u`, so at most `j` elements are `≤ u`.
  have hle : slots.countP (fun t => decide (t ≤ u)) ≤ j := by
    have hsplit : slots = slots.take j ++ slots.drop j := (List.take_append_drop j slots).symm
    rw [hsplit, List.countP_append]
    have htake : (slots.take j).countP (fun t => decide (t ≤ u)) ≤ j := by
      have := List.countP_le_length (p := fun t => decide (t ≤ u)) (l := slots.take j)
      rw [List.length_take] at this
      omega
    have hdrop : (slots.drop j).countP (fun t => decide (t ≤ u)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
      rw [List.getElem_drop]
      simp only [decide_eq_true_iff]
      have hjk : j + k < slots.length := by
        rw [List.length_drop] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; simp only [Nat.add_zero]; omega
      · have := pairwise_lt_getElem hp hj hjk (by omega)
        omega
    omega
  omega

/-- If `res` is sorted by due date `p + d`, then `j + 1 ≤ countDue res (res[j].1 + res[j].2)`. -/
private theorem succ_le_countDue_of_sorted {res : List (Nat × Nat)}
    (hp : res.Pairwise (fun a b => a.1 + a.2 ≤ b.1 + b.2))
    {j : Nat} (hj : j < res.length) :
    j + 1 ≤ countDue res (res[j].1 + res[j].2) := by
  let u := res[j].1 + res[j].2
  change j + 1 ≤ countDue res u
  unfold countDue
  have hsplit : res = res.take (j + 1) ++ res.drop (j + 1) :=
    (List.take_append_drop (j + 1) res).symm
  have hcnt : res.countP (fun pd => decide (pd.1 + pd.2 ≤ u)) =
      (res.take (j + 1) ++ res.drop (j + 1)).countP (fun pd => decide (pd.1 + pd.2 ≤ u)) :=
    congrArg _ hsplit
  rw [hcnt, List.countP_append]
  have htake : (res.take (j + 1)).countP (fun pd => decide (pd.1 + pd.2 ≤ u)) =
      (res.take (j + 1)).length := by
    rw [List.countP_eq_length]
    intro x hx
    rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
    rw [List.getElem_take, decide_eq_true_iff]
    rw [List.length_take] at hk
    exact pairwise_le_getElem hp (by omega) hj (by omega)
  rw [htake, List.length_take]
  omega

private theorem nodup_getElem_inj {l : List Nat} (hl : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) :
    i = j := by
  by_cases hlt : i < j
  · exact absurd heq (List.pairwise_iff_getElem.mp hl i j hi hj hlt)
  · by_cases hgt : j < i
    · exact absurd heq.symm (List.pairwise_iff_getElem.mp hl j i hj hi hgt)
    · omega

/-- **EDF / Hall Calendar Matching Theorem (Section 1 of `density_one.md`)**:
Given a valid reservation `res` of `(p_i, d_i)` pairs with `1 ≤ p_i ≤ d_i`, distinct `p_i ≤ 2n`,
and `A(u) + L(u) ≤ u` for all `u ≤ 2n`, the task list `res.map Prod.snd` admits a 2-visit schedule. -/
theorem schedule_of_calendar_condition (res : List (Nat × Nat))
    (hvalid : ∀ pd ∈ res, 1 ≤ pd.1 ∧ pd.1 ≤ pd.2 ∧ pd.1 ≤ 2 * res.length)
    (hnodup : (res.map Prod.fst).Nodup)
    (hcal : ∀ u, u ≤ 2 * res.length → countReserved res u + countDue res u ≤ u) :
    Feasible 2 (res.map Prod.snd) := by
  let n := res.length
  let sres := sortByDue res
  have hperm : sres.Perm res := sortByDue_perm res
  have hsres_len : sres.length = n := hperm.length_eq
  have hsres_pw : sres.Pairwise (fun a b => a.1 + a.2 ≤ b.1 + b.2) := sortByDue_pairwise res
  have hres_perm_fst : (sres.map Prod.fst).Perm (res.map Prod.fst) := hperm.map Prod.fst
  have hsres_nodup : (sres.map Prod.fst).Nodup := hres_perm_fst.nodup_iff.mpr hnodup
  have hsres_valid : ∀ pd ∈ sres, 1 ≤ pd.1 ∧ pd.1 ≤ pd.2 ∧ pd.1 ≤ 2 * n := by
    intro pd hpd
    exact hvalid pd (hperm.mem_iff.mp hpd)
  let slots := freeSlots (2 * n) (sres.map Prod.fst)
  have hslots_pw : slots.Pairwise (· < ·) := (range_map_succ_pairwise_lt (2 * n)).filter _
  have hslots_nodup : slots.Nodup := hslots_pw.imp Nat.ne_of_lt
  have hcount_eq : ∀ u, u ≤ 2 * n →
      slots.countP (fun t => decide (t ≤ u)) + countReserved sres u = u := by
    intro u hu
    have h1 := countP_range_le_add u (2 * n) (sres.map Prod.fst) hsres_nodup (by
      intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨pd, hpd, rfl⟩
      have hv := hsres_valid pd hpd
      exact ⟨hv.1, hv.2.2⟩) hu
    have h2 : (sres.map Prod.fst).countP (fun p => decide (p ≤ u)) = countReserved sres u := by
      unfold countReserved
      rw [List.countP_map]
      rfl
    change slots.countP (fun t => decide (t ≤ u)) +
        (sres.map Prod.fst).countP (fun p => decide (p ≤ u)) = u at h1
    omega
  have hslots_len : slots.length = n := by
    have h1 := hcount_eq (2 * n) (Nat.le_refl _)
    have hfs_all : slots.countP (fun t => decide (t ≤ 2 * n)) = slots.length := by
      rw [List.countP_eq_length]
      intro t ht
      unfold slots freeSlots at ht
      rw [List.mem_filter, range_map_succ_mem] at ht
      exact decide_eq_true ht.1.2
    have hres_all : countReserved sres (2 * n) = n := by
      unfold countReserved
      rw [List.countP_eq_length.mpr (fun pd hpd => decide_eq_true (hsres_valid pd hpd).2.2),
          hsres_len]
    omega
  -- Construct a schedule for `sres.map Prod.snd`, then transport via `feasible_perm`.
  have hsched_sres : Feasible 2 (sres.map Prod.snd) := by
    have hlen_snd : (sres.map Prod.snd).length = n := by rw [List.length_map, hsres_len]
    refine ⟨{
      visits := fun i =>
        let pd := sres[i.val]'(by rw [hsres_len, ← hlen_snd]; exact i.isLt)
        let t := slots[i.val]'(by rw [hslots_len, ← hlen_snd]; exact i.isLt)
        if pd.1 < t then [pd.1, t] else [t, pd.1]
      length_eq := fun i => by dsimp only; split <;> rfl
      valid := fun i => by
        dsimp only
        have hi_sres : i.val < sres.length := by rw [hsres_len, ← hlen_snd]; exact i.isLt
        have hi_slots : i.val < slots.length := by rw [hslots_len, ← hlen_snd]; exact i.isLt
        let pd := sres[i.val]'hi_sres
        let t := slots[i.val]'hi_slots
        have hv : 1 ≤ pd.1 ∧ pd.1 ≤ pd.2 ∧ pd.1 ≤ 2 * n :=
          hsres_valid pd (List.getElem_mem hi_sres)
        have ht_mem : t ∈ slots := List.getElem_mem hi_slots
        have ht_bounds : 1 ≤ t ∧ t ≤ 2 * n ∧ t ∉ sres.map Prod.fst := by
          unfold slots freeSlots at ht_mem
          rw [List.mem_filter, range_map_succ_mem, decide_eq_true_iff] at ht_mem
          exact ⟨ht_mem.1.1, ht_mem.1.2, ht_mem.2⟩
        have hne : pd.1 ≠ t := by
          intro heq
          apply ht_bounds.2.2
          rw [← heq]
          exact List.mem_map.mpr ⟨pd, List.getElem_mem hi_sres, rfl⟩
        have ht_le_due : t ≤ pd.1 + pd.2 := by
          by_cases hdue : pd.1 + pd.2 ≤ 2 * n
          · have h1 : i.val + 1 ≤ countDue sres (pd.1 + pd.2) :=
              succ_le_countDue_of_sorted hsres_pw hi_sres
            have h2 := hcal (pd.1 + pd.2) hdue
            rw [← countReserved_perm hperm, ← countDue_perm hperm] at h2
            have h3 := hcount_eq (pd.1 + pd.2) hdue
            exact getElem_le_of_countP_ge hslots_pw hi_slots (by omega)
          · omega
        have hget_snd : (sres.map Prod.snd)[i] = pd.2 := by
          simp [pd]
        rw [hget_snd]
        change ValidVisits pd.2 (if pd.1 < t then [pd.1, t] else [t, pd.1])
        split
        · rw [validVisits_two_iff]; omega
        · rw [validVisits_two_iff]; omega
      disjoint := fun i j day hi hj => by
        dsimp only at hi hj
        have hi_sres : i.val < sres.length := by rw [hsres_len, ← hlen_snd]; exact i.isLt
        have hj_sres : j.val < sres.length := by rw [hsres_len, ← hlen_snd]; exact j.isLt
        have hi_slots : i.val < slots.length := by rw [hslots_len, ← hlen_snd]; exact i.isLt
        have hj_slots : j.val < slots.length := by rw [hslots_len, ← hlen_snd]; exact j.isLt
        have hmem_of_ite : ∀ (a b : Nat), day ∈ (if a < b then [a, b] else [b, a]) →
            day = a ∨ day = b := by
          intro a b h
          split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
            rcases h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hdi := hmem_of_ite _ _ hi
        have hdj := hmem_of_ite _ _ hj
        have hslot_not_res : ∀ (k : Nat) (hk : k < slots.length),
            slots[k]'hk ∉ sres.map Prod.fst := by
          intro k hk
          have hmem : slots[k]'hk ∈ slots := List.getElem_mem hk
          unfold slots freeSlots at hmem
          rw [List.mem_filter, decide_eq_true_iff] at hmem
          exact hmem.2
        rcases hdi with hpi | hti <;> rcases hdj with hpj | htj
        · have hi_m : i.val < (sres.map Prod.fst).length := by
            simpa [List.length_map] using hi_sres
          have hj_m : j.val < (sres.map Prod.fst).length := by
            simpa [List.length_map] using hj_sres
          have heq : (sres.map Prod.fst)[i.val]'hi_m = (sres.map Prod.fst)[j.val]'hj_m := by
            simp [← hpi, ← hpj]
          exact Fin.ext (nodup_getElem_inj hsres_nodup hi_m hj_m heq)
        · exfalso
          apply hslot_not_res j.val hj_slots
          rw [← htj, hpi]
          exact List.mem_map.mpr ⟨sres[i.val]'hi_sres, List.getElem_mem hi_sres, rfl⟩
        · exfalso
          apply hslot_not_res i.val hi_slots
          rw [← hti, hpj]
          exact List.mem_map.mpr ⟨sres[j.val]'hj_sres, List.getElem_mem hj_sres, rfl⟩
        · have heq : slots[i.val]'hi_slots = slots[j.val]'hj_slots := by rw [← hti, ← htj]
          exact Fin.ext (nodup_getElem_inj hslots_nodup hi_slots hj_slots heq)
    }⟩
  exact (feasible_perm (hperm.map Prod.snd)).mp hsched_sres

end Pinwheel.TwoVisits
