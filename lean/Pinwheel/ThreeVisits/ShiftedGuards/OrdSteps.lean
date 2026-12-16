import Pinwheel.ThreeVisits.ShiftedGuards.Paths
import Pinwheel.ThreeVisits.ShiftedGuards.ListHelpers

/-!
# Ordinary-Path Step Placement Engine

Reusable pure-`List Nat` engine for placing ordinary paths sequentially starting from a
virtual predecessor `vStart`, avoiding a base list of blocked columns and all previously
placed ordinary columns (`shifted_guards.md`, Section 7, "Step positions").

1. Single-path greedy placement `placePathCols`, with length, strict monotonicity,
   disjointness from `blocked`, step lower bounds, and telescoping delay bounds.
2. Multi-path sequential placement `placeManyPaths`, with `Nodup`, disjointness from
   `baseBlocked`, pairwise path disjointness, step lower bounds, and the master endpoint bound.
3. Bridge `pathDisps` connecting `GuardPath` / `PathPlan` to `placeManyPaths`.
-/

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-! ## Private `countLe` and `List` helpers -/

private theorem countLe_eq_zero_of_all_gt {l : List Nat} {M : Nat}
    (hgt : ∀ x ∈ l, M < x) :
    OuterPressure.countLe l M = 0 := by
  unfold OuterPressure.countLe
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.countP_cons]
    have ha : M < a := hgt a (by simp)
    have hnot : ¬(a ≤ M) := by omega
    rw [decide_eq_false hnot]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih (fun x hx => hgt x (by simp [hx]))

private theorem countLe_add_filter_open_eq {l : List Nat} {lo hi : Nat}
    (hle : lo ≤ hi) (hnot : hi ∉ l) :
    OuterPressure.countLe l lo + (l.filter (fun x => decide (lo < x ∧ x < hi))).length =
      OuterPressure.countLe l hi := by
  unfold OuterPressure.countLe
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha_ne : a ≠ hi := fun h => hnot (by simp [h])
    have has_not : hi ∉ as := fun h => hnot (by simp [h])
    have ih' := ih has_not
    rw [List.countP_cons, List.countP_cons, List.filter_cons]
    by_cases h1 : a ≤ lo
    · have h2 : ¬(lo < a ∧ a < hi) := by omega
      have h3 : a ≤ hi := by omega
      simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3,
        Bool.false_eq_true, ↓reduceIte]
      omega
    · by_cases h2 : lo < a ∧ a < hi
      · have h3 : a ≤ hi := by omega
        simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have h3 : ¬(a ≤ hi) := by omega
        simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
          Bool.false_eq_true, ↓reduceIte]
        omega

private theorem length_getElem_le_length_flatten {α : Type} (ll : List (List α))
    (k : Nat) (hk : k < ll.length) :
    (ll[k]'hk).length ≤ ll.flatten.length := by
  induction ll generalizing k with
  | nil => simp at hk
  | cons l ls ih =>
    rw [List.flatten_cons, List.length_append]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      omega
    | succ k' =>
      simp only [List.getElem_cons_succ]
      have hk' : k' < ls.length := by simp at hk; omega
      have hrec := ih k' hk'
      omega

private theorem mem_flatten_of_mem_getElem {α : Type} {ll : List (List α)}
    {k : Nat} (hk : k < ll.length) {x : α} (hx : x ∈ ll[k]'hk) :
    x ∈ ll.flatten :=
  List.mem_flatten.mpr ⟨ll[k]'hk, List.getElem_mem hk, hx⟩

/-! ## 1. Single ordinary path placement -/

/-- Greedily places a single ordinary path starting from virtual predecessor `vStart`
with displacements `disps`, avoiding columns in `blocked`. -/
def placePathCols (blocked : List Nat) (vStart : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds =>
    let c := leastFree blocked (vStart + d)
    c :: placePathCols blocked c ds

theorem placePathCols_length (blocked : List Nat) (vStart : Nat) (disps : List Nat) :
    (placePathCols blocked vStart disps).length = disps.length := by
  induction disps generalizing vStart with
  | nil => rfl
  | cons d ds ih =>
    simp only [placePathCols, List.length_cons]
    rw [ih]

theorem placePathCols_all_gt (blocked : List Nat) (vStart : Nat) (disps : List Nat)
    (hpos : ∀ d ∈ disps, 0 < d) :
    ∀ c ∈ placePathCols blocked vStart disps, vStart < c := by
  induction disps generalizing vStart with
  | nil =>
    intro c hc
    simp [placePathCols] at hc
  | cons d ds ih =>
    intro c hc
    have hd : 0 < d := hpos d (by simp)
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (by simp [hx])
    have hc0_ge : vStart + d ≤ leastFree blocked (vStart + d) :=
      leastFree_ge blocked (vStart + d)
    simp only [placePathCols, List.mem_cons] at hc
    rcases hc with rfl | htail
    · omega
    · have hgt := ih (leastFree blocked (vStart + d)) hds c htail
      omega

theorem placePathCols_pairwise_lt (blocked : List Nat) (vStart : Nat) (disps : List Nat)
    (hpos : ∀ d ∈ disps, 0 < d) :
    (placePathCols blocked vStart disps).Pairwise (· < ·) := by
  induction disps generalizing vStart with
  | nil => exact List.Pairwise.nil
  | cons d ds ih =>
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (by simp [hx])
    simp only [placePathCols]
    refine List.Pairwise.cons ?_ (ih (leastFree blocked (vStart + d)) hds)
    exact placePathCols_all_gt blocked (leastFree blocked (vStart + d)) ds hds

theorem placePathCols_nodup (blocked : List Nat) (vStart : Nat) (disps : List Nat)
    (hpos : ∀ d ∈ disps, 0 < d) :
    (placePathCols blocked vStart disps).Nodup :=
  pairwise_lt_nodup (placePathCols_pairwise_lt blocked vStart disps hpos)

theorem placePathCols_disjoint (blocked : List Nat) (vStart : Nat) (disps : List Nat) :
    ∀ c ∈ placePathCols blocked vStart disps, c ∉ blocked := by
  induction disps generalizing vStart with
  | nil =>
    intro c hc
    simp [placePathCols] at hc
  | cons d ds ih =>
    intro c hc
    simp only [placePathCols, List.mem_cons] at hc
    rcases hc with rfl | htail
    · exact leastFree_not_mem blocked (vStart + d)
    · exact ih (leastFree blocked (vStart + d)) c htail

theorem placePathCols_head_ge (blocked : List Nat) (vStart : Nat) (disps : List Nat)
    (h0 : 0 < disps.length) :
    vStart + disps[0]'h0 ≤
      (placePathCols blocked vStart disps)[0]'(by rw [placePathCols_length]; exact h0) := by
  cases disps with
  | nil => simp at h0
  | cons d ds =>
    simp only [placePathCols, List.getElem_cons_zero]
    exact leastFree_ge blocked (vStart + d)

theorem placePathCols_succ_ge (blocked : List Nat) (vStart : Nat) (disps : List Nat)
    (k : Nat) (hk : k + 1 < disps.length) :
    (placePathCols blocked vStart disps)[k]'(by rw [placePathCols_length]; omega) +
      disps[k + 1]'hk ≤
      (placePathCols blocked vStart disps)[k + 1]'(by rw [placePathCols_length]; exact hk) := by
  induction disps generalizing vStart k with
  | nil => simp at hk
  | cons d ds ih =>
    cases k with
    | zero =>
      cases ds with
      | nil => simp at hk
      | cons d' ds' =>
        simp only [placePathCols, List.getElem_cons_zero, List.getElem_cons_succ]
        exact leastFree_ge blocked (leastFree blocked (vStart + d) + d')
    | succ k' =>
      simp only [placePathCols, List.getElem_cons_succ]
      exact ih (leastFree blocked (vStart + d)) k' (by simp at hk; omega)

theorem placePathCols_step_ge (blocked : List Nat) (vStart : Nat) (disps : List Nat) :
    (∀ (h0 : 0 < disps.length),
      vStart + disps[0]'h0 ≤
        (placePathCols blocked vStart disps)[0]'(by rw [placePathCols_length]; exact h0)) ∧
    (∀ k (hk : k + 1 < disps.length),
      (placePathCols blocked vStart disps)[k]'(by rw [placePathCols_length]; omega) +
        disps[k + 1]'hk ≤
        (placePathCols blocked vStart disps)[k + 1]'(by rw [placePathCols_length]; exact hk)) :=
  ⟨placePathCols_head_ge blocked vStart disps, placePathCols_succ_ge blocked vStart disps⟩

theorem placePathCols_mem_le_countLe (blocked : List Nat) (vStart : Nat) (disps : List Nat)
    (hpos : ∀ d ∈ disps, 0 < d) :
    ∀ c ∈ placePathCols blocked vStart disps,
      c + OuterPressure.countLe blocked vStart ≤
        vStart + disps.sum + OuterPressure.countLe blocked c := by
  induction disps generalizing vStart with
  | nil =>
    intro c hc
    simp [placePathCols] at hc
  | cons d ds ih =>
    intro c hc
    have hd : 0 < d := hpos d (by simp)
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (by simp [hx])
    have hc0_step :
        leastFree blocked (vStart + d) ≤
          vStart + d + OuterPressure.countLe blocked (leastFree blocked (vStart + d)) -
            OuterPressure.countLe blocked (vStart + d - 1) :=
      leastFree_le_add_countLe blocked (start := vStart + d) (by omega)
    have hc0_ge : vStart + d ≤ leastFree blocked (vStart + d) := leastFree_ge blocked (vStart + d)
    have hmono1 : OuterPressure.countLe blocked vStart ≤
        OuterPressure.countLe blocked (vStart + d - 1) :=
      countLe_mono_M blocked (by omega)
    have hmono2 : OuterPressure.countLe blocked (vStart + d - 1) ≤
        OuterPressure.countLe blocked (leastFree blocked (vStart + d)) :=
      countLe_mono_M blocked (by omega)
    have hc0_bound :
        leastFree blocked (vStart + d) + OuterPressure.countLe blocked vStart ≤
          vStart + d + OuterPressure.countLe blocked (leastFree blocked (vStart + d)) := by omega
    simp only [placePathCols, List.mem_cons] at hc
    simp only [List.sum_cons]
    rcases hc with rfl | htail
    · omega
    · have hrec := ih (leastFree blocked (vStart + d)) hds c htail
      omega

theorem placePathCols_mem_le (blocked : List Nat) (vStart : Nat) (disps : List Nat)
    (hpos : ∀ d ∈ disps, 0 < d) :
    ∀ c ∈ placePathCols blocked vStart disps,
      c ≤ vStart + disps.sum +
        (blocked.filter (fun x => decide (vStart < x ∧ x < c))).length := by
  intro c hc
  have hcnt := placePathCols_mem_le_countLe blocked vStart disps hpos c hc
  have hgt := placePathCols_all_gt blocked vStart disps hpos c hc
  have hnot := placePathCols_disjoint blocked vStart disps c hc
  have heq := countLe_add_filter_open_eq (l := blocked) (lo := vStart) (hi := c) (by omega) hnot
  omega

theorem placePathCols_last_le_countLe (blocked : List Nat) (vStart : Nat) (disps : List Nat)
    (hne : 0 < disps.length) (hpos : ∀ d ∈ disps, 0 < d) :
    (placePathCols blocked vStart disps)[disps.length - 1]'(by rw [placePathCols_length]; omega) ≤
      vStart + disps.sum +
        OuterPressure.countLe blocked
          ((placePathCols blocked vStart disps)[disps.length - 1]'(by
            rw [placePathCols_length]; omega)) -
        OuterPressure.countLe blocked vStart := by
  have hidx : disps.length - 1 < (placePathCols blocked vStart disps).length := by
    rw [placePathCols_length]; omega
  have hmem : (placePathCols blocked vStart disps)[disps.length - 1]'hidx ∈
      placePathCols blocked vStart disps := List.getElem_mem hidx
  have hcnt := placePathCols_mem_le_countLe blocked vStart disps hpos _ hmem
  have hgt := placePathCols_all_gt blocked vStart disps hpos _ hmem
  have hmono : OuterPressure.countLe blocked vStart ≤
      OuterPressure.countLe blocked ((placePathCols blocked vStart disps)[disps.length - 1]'hidx) :=
    countLe_mono_M blocked (by omega)
  omega

theorem placePathCols_last_le (blocked : List Nat) (vStart : Nat) (disps : List Nat)
    (hne : 0 < disps.length) (hpos : ∀ d ∈ disps, 0 < d) :
    (placePathCols blocked vStart disps)[disps.length - 1]'(by rw [placePathCols_length]; omega) ≤
      vStart + disps.sum +
        (blocked.filter (fun x =>
          decide (vStart < x ∧
            x < (placePathCols blocked vStart disps)[disps.length - 1]'(by
              rw [placePathCols_length]; omega)))).length := by
  have hidx : disps.length - 1 < (placePathCols blocked vStart disps).length := by
    rw [placePathCols_length]; omega
  have hmem : (placePathCols blocked vStart disps)[disps.length - 1]'hidx ∈
      placePathCols blocked vStart disps := List.getElem_mem hidx
  exact placePathCols_mem_le blocked vStart disps hpos _ hmem

/-! ## 2. Sequential multi-path placement -/

/-- Places a list of ordinary paths sequentially starting from virtual predecessor
`vStart`, accumulating previously placed columns into `blocked`.
Returns `(allCols, perPathCols)`. -/
def placeManyPaths (baseBlocked : List Nat) (vStart : Nat) :
    List (List Nat) → List Nat × List (List Nat)
  | [] => ([], [])
  | disps :: rest =>
    let cols := placePathCols baseBlocked vStart disps
    let (restCols, restList) := placeManyPaths (baseBlocked ++ cols) vStart rest
    (cols ++ restCols, cols :: restList)

theorem placeManyPaths_flatten (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat)) :
    (placeManyPaths baseBlocked vStart pathsDisps).1 =
      (placeManyPaths baseBlocked vStart pathsDisps).2.flatten := by
  induction pathsDisps generalizing baseBlocked with
  | nil => rfl
  | cons disps rest ih =>
    simp only [placeManyPaths, List.flatten_cons]
    rw [ih (baseBlocked ++ placePathCols baseBlocked vStart disps)]

theorem placeManyPaths_perPath_length (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat)) :
    (placeManyPaths baseBlocked vStart pathsDisps).2.length = pathsDisps.length := by
  induction pathsDisps generalizing baseBlocked with
  | nil => rfl
  | cons disps rest ih =>
    simp only [placeManyPaths, List.length_cons]
    rw [ih (baseBlocked ++ placePathCols baseBlocked vStart disps)]

theorem placeManyPaths_getElem_length (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat)) (k : Nat) (hk : k < pathsDisps.length) :
    ((placeManyPaths baseBlocked vStart pathsDisps).2[k]'(by
      rw [placeManyPaths_perPath_length]; exact hk)).length = (pathsDisps[k]'hk).length := by
  induction pathsDisps generalizing baseBlocked k with
  | nil => simp at hk
  | cons disps rest ih =>
    cases k with
    | zero =>
      simp only [placeManyPaths, List.getElem_cons_zero]
      exact placePathCols_length baseBlocked vStart disps
    | succ k' =>
      simp only [placeManyPaths, List.getElem_cons_succ]
      exact ih (baseBlocked ++ placePathCols baseBlocked vStart disps) k' (by simp at hk; omega)

theorem placeManyPaths_allCols_length (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat)) :
    (placeManyPaths baseBlocked vStart pathsDisps).1.length =
      (pathsDisps.map List.length).sum := by
  induction pathsDisps generalizing baseBlocked with
  | nil => rfl
  | cons disps rest ih =>
    simp only [placeManyPaths, List.length_append, List.map_cons, List.sum_cons]
    rw [placePathCols_length, ih (baseBlocked ++ placePathCols baseBlocked vStart disps)]

theorem placeManyPaths_len_eq (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat)) :
    (placeManyPaths baseBlocked vStart pathsDisps).2.length = pathsDisps.length ∧
    (∀ k (hk : k < pathsDisps.length),
      ((placeManyPaths baseBlocked vStart pathsDisps).2[k]'(by
        rw [placeManyPaths_perPath_length]; exact hk)).length =
        (pathsDisps[k]'hk).length) ∧
    (placeManyPaths baseBlocked vStart pathsDisps).1.length = (pathsDisps.map List.length).sum ∧
    (placeManyPaths baseBlocked vStart pathsDisps).1 =
      (placeManyPaths baseBlocked vStart pathsDisps).2.flatten :=
  ⟨placeManyPaths_perPath_length baseBlocked vStart pathsDisps,
   placeManyPaths_getElem_length baseBlocked vStart pathsDisps,
   placeManyPaths_allCols_length baseBlocked vStart pathsDisps,
   placeManyPaths_flatten baseBlocked vStart pathsDisps⟩

theorem placeManyPaths_mem_allCols (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat)) (k : Nat)
    (hk : k < (placeManyPaths baseBlocked vStart pathsDisps).2.length)
    (c : Nat) (hc : c ∈ (placeManyPaths baseBlocked vStart pathsDisps).2[k]'hk) :
    c ∈ (placeManyPaths baseBlocked vStart pathsDisps).1 := by
  rw [placeManyPaths_flatten]
  exact mem_flatten_of_mem_getElem hk hc

theorem placeManyPaths_disjoint_base (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat)) :
    ∀ x ∈ (placeManyPaths baseBlocked vStart pathsDisps).1, x ∉ baseBlocked := by
  induction pathsDisps generalizing baseBlocked with
  | nil =>
    intro x hx
    simp [placeManyPaths] at hx
  | cons disps rest ih =>
    intro x hx
    simp only [placeManyPaths, List.mem_append] at hx
    rcases hx with hhead | htail
    · exact placePathCols_disjoint baseBlocked vStart disps x hhead
    · have hnot := ih (baseBlocked ++ placePathCols baseBlocked vStart disps) x htail
      exact fun hmem => hnot (List.mem_append.mpr (Or.inl hmem))

theorem placeManyPaths_nodup (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat))
    (hpos : ∀ disps ∈ pathsDisps, ∀ d ∈ disps, 0 < d) :
    (placeManyPaths baseBlocked vStart pathsDisps).1.Nodup ∧
    (∀ x ∈ (placeManyPaths baseBlocked vStart pathsDisps).1, x ∉ baseBlocked) := by
  refine ⟨?_, placeManyPaths_disjoint_base baseBlocked vStart pathsDisps⟩
  induction pathsDisps generalizing baseBlocked with
  | nil => exact List.nodup_nil
  | cons disps rest ih =>
    have hdisps : ∀ d ∈ disps, 0 < d := hpos disps (by simp)
    have hrest : ∀ l ∈ rest, ∀ d ∈ l, 0 < d := fun l hl => hpos l (by simp [hl])
    let cols := placePathCols baseBlocked vStart disps
    have hnd_cols : cols.Nodup := placePathCols_nodup baseBlocked vStart disps hdisps
    have hnd_rest : (placeManyPaths (baseBlocked ++ cols) vStart rest).1.Nodup :=
      ih (baseBlocked ++ cols) hrest
    simp only [placeManyPaths]
    rw [List.nodup_append]
    refine ⟨hnd_cols, hnd_rest, ?_⟩
    intro a ha b hb heq
    have hnot := placeManyPaths_disjoint_base (baseBlocked ++ cols) vStart rest b hb
    exact hnot (List.mem_append.mpr (Or.inr (heq ▸ ha)))

theorem placeManyPaths_all_gt (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat))
    (hpos : ∀ disps ∈ pathsDisps, ∀ d ∈ disps, 0 < d) :
    ∀ c ∈ (placeManyPaths baseBlocked vStart pathsDisps).1, vStart < c := by
  induction pathsDisps generalizing baseBlocked with
  | nil =>
    intro c hc
    simp [placeManyPaths] at hc
  | cons disps rest ih =>
    intro c hc
    have hdisps : ∀ d ∈ disps, 0 < d := hpos disps (by simp)
    have hrest : ∀ l ∈ rest, ∀ d ∈ l, 0 < d := fun l hl => hpos l (by simp [hl])
    simp only [placeManyPaths, List.mem_append] at hc
    rcases hc with hhead | htail
    · exact placePathCols_all_gt baseBlocked vStart disps hdisps c hhead
    · exact ih (baseBlocked ++ placePathCols baseBlocked vStart disps) hrest c htail

theorem placeManyPaths_pairwise_lt (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat))
    (hpos : ∀ disps ∈ pathsDisps, ∀ d ∈ disps, 0 < d) :
    ∀ k (hk : k < (placeManyPaths baseBlocked vStart pathsDisps).2.length),
      ((placeManyPaths baseBlocked vStart pathsDisps).2[k]'hk).Pairwise (· < ·) := by
  induction pathsDisps generalizing baseBlocked with
  | nil =>
    intro k hk
    simp [placeManyPaths] at hk
  | cons disps rest ih =>
    intro k hk
    have hdisps : ∀ d ∈ disps, 0 < d := hpos disps (by simp)
    have hrest : ∀ l ∈ rest, ∀ d ∈ l, 0 < d := fun l hl => hpos l (by simp [hl])
    cases k with
    | zero =>
      simp only [placeManyPaths, List.getElem_cons_zero]
      exact placePathCols_pairwise_lt baseBlocked vStart disps hdisps
    | succ k' =>
      simp only [placeManyPaths, List.getElem_cons_succ]
      exact ih (baseBlocked ++ placePathCols baseBlocked vStart disps) hrest k' (by
        simp [placeManyPaths] at hk; omega)

theorem placeManyPaths_disjoint_paths (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat)) :
    ∀ k₁ k₂
      (hk₁ : k₁ < (placeManyPaths baseBlocked vStart pathsDisps).2.length)
      (hk₂ : k₂ < (placeManyPaths baseBlocked vStart pathsDisps).2.length),
      k₁ ≠ k₂ →
      ∀ c ∈ (placeManyPaths baseBlocked vStart pathsDisps).2[k₁]'hk₁,
        c ∉ (placeManyPaths baseBlocked vStart pathsDisps).2[k₂]'hk₂ := by
  induction pathsDisps generalizing baseBlocked with
  | nil =>
    intro k₁ _ hk₁
    simp [placeManyPaths] at hk₁
  | cons disps rest ih =>
    intro k₁ k₂ hk₁ hk₂ hne c hc₁ hc₂
    let cols := placePathCols baseBlocked vStart disps
    cases k₁ with
    | zero =>
      cases k₂ with
      | zero => exact hne rfl
      | succ k₂' =>
        simp only [placeManyPaths, List.getElem_cons_zero] at hc₁
        simp only [placeManyPaths, List.getElem_cons_succ] at hc₂
        have hk₂' : k₂' < (placeManyPaths (baseBlocked ++ cols) vStart rest).2.length := by
          simp [placeManyPaths] at hk₂; omega
        have hmem_all := placeManyPaths_mem_allCols (baseBlocked ++ cols) vStart rest k₂' hk₂' c hc₂
        have hnot := placeManyPaths_disjoint_base (baseBlocked ++ cols) vStart rest c hmem_all
        exact hnot (List.mem_append.mpr (Or.inr hc₁))
    | succ k₁' =>
      cases k₂ with
      | zero =>
        simp only [placeManyPaths, List.getElem_cons_succ] at hc₁
        simp only [placeManyPaths, List.getElem_cons_zero] at hc₂
        have hk₁' : k₁' < (placeManyPaths (baseBlocked ++ cols) vStart rest).2.length := by
          simp [placeManyPaths] at hk₁; omega
        have hmem_all := placeManyPaths_mem_allCols (baseBlocked ++ cols) vStart rest k₁' hk₁' c hc₁
        have hnot := placeManyPaths_disjoint_base (baseBlocked ++ cols) vStart rest c hmem_all
        exact hnot (List.mem_append.mpr (Or.inr hc₂))
      | succ k₂' =>
        simp only [placeManyPaths, List.getElem_cons_succ] at hc₁ hc₂
        have hk₁' : k₁' < (placeManyPaths (baseBlocked ++ cols) vStart rest).2.length := by
          simp [placeManyPaths] at hk₁; omega
        have hk₂' : k₂' < (placeManyPaths (baseBlocked ++ cols) vStart rest).2.length := by
          simp [placeManyPaths] at hk₂; omega
        exact ih (baseBlocked ++ cols) k₁' k₂' hk₁' hk₂' (by omega) c hc₁ hc₂

theorem placeManyPaths_step_ge (baseBlocked : List Nat) (vStart : Nat)
    (pathsDisps : List (List Nat)) (k : Nat) (hk : k < pathsDisps.length) :
    (∀ (h0 : 0 < (pathsDisps[k]'hk).length),
      vStart + (pathsDisps[k]'hk)[0]'h0 ≤
        ((placeManyPaths baseBlocked vStart pathsDisps).2[k]'(by
          rw [placeManyPaths_perPath_length]; exact hk))[0]'(by
          rw [placeManyPaths_getElem_length baseBlocked vStart pathsDisps k hk]; exact h0)) ∧
    (∀ j (hj : j + 1 < (pathsDisps[k]'hk).length),
      ((placeManyPaths baseBlocked vStart pathsDisps).2[k]'(by
          rw [placeManyPaths_perPath_length]; exact hk))[j]'(by
          rw [placeManyPaths_getElem_length baseBlocked vStart pathsDisps k hk]; omega) +
        (pathsDisps[k]'hk)[j + 1]'hj ≤
        ((placeManyPaths baseBlocked vStart pathsDisps).2[k]'(by
          rw [placeManyPaths_perPath_length]; exact hk))[j + 1]'(by
          rw [placeManyPaths_getElem_length baseBlocked vStart pathsDisps k hk]; exact hj)) := by
  induction pathsDisps generalizing baseBlocked k with
  | nil => simp at hk
  | cons disps rest ih =>
    cases k with
    | zero =>
      simp only [placeManyPaths, List.getElem_cons_zero]
      exact placePathCols_step_ge baseBlocked vStart disps
    | succ k' =>
      simp only [placeManyPaths, List.getElem_cons_succ]
      exact ih (baseBlocked ++ placePathCols baseBlocked vStart disps) k' (by simp at hk; omega)

/-- Master endpoint bound for sequential multi-path placement:
whenever `vStart ≤ skipCnt + OuterPressure.countLe baseBlocked vStart`, every placed column `c`
of path `k` satisfies
`c ≤ skipCnt + disps.sum + baseBlocked.length + (allCols.length - cols.length)`. -/
theorem placeManyPaths_endpoint_le (baseBlocked : List Nat) (vStart skipCnt : Nat)
    (pathsDisps : List (List Nat))
    (hpos : ∀ disps ∈ pathsDisps, ∀ d ∈ disps, 0 < d)
    (hskip : vStart ≤ skipCnt + OuterPressure.countLe baseBlocked vStart)
    (k : Nat) (hk : k < pathsDisps.length) :
    ∀ c ∈ (placeManyPaths baseBlocked vStart pathsDisps).2[k]'(by
        rw [placeManyPaths_perPath_length]; exact hk),
      c ≤ skipCnt + (pathsDisps[k]'hk).sum + baseBlocked.length +
        ((placeManyPaths baseBlocked vStart pathsDisps).1.length -
          ((placeManyPaths baseBlocked vStart pathsDisps).2[k]'(by
            rw [placeManyPaths_perPath_length]; exact hk)).length) := by
  induction pathsDisps generalizing baseBlocked k with
  | nil => simp at hk
  | cons disps rest ih =>
    have hdisps : ∀ d ∈ disps, 0 < d := hpos disps (by simp)
    have hrest : ∀ l ∈ rest, ∀ d ∈ l, 0 < d := fun l hl => hpos l (by simp [hl])
    let cols := placePathCols baseBlocked vStart disps
    cases k with
    | zero =>
      intro c hc
      simp only [placeManyPaths, List.getElem_cons_zero] at hc ⊢
      have hcnt := placePathCols_mem_le_countLe baseBlocked vStart disps hdisps c hc
      have hlen := countLe_le_length baseBlocked c
      simp only [List.length_append]
      omega
    | succ k' =>
      intro c hc
      have hk' : k' < rest.length := by simp at hk; omega
      have hgt : ∀ x ∈ cols, vStart < x := placePathCols_all_gt baseBlocked vStart disps hdisps
      have hcnt0 : OuterPressure.countLe cols vStart = 0 := countLe_eq_zero_of_all_gt hgt
      have hskip' : vStart ≤ skipCnt + OuterPressure.countLe (baseBlocked ++ cols) vStart := by
        rw [countLe_append, hcnt0, Nat.add_zero]
        exact hskip
      simp only [placeManyPaths, List.getElem_cons_succ] at hc ⊢
      have hrec := ih (baseBlocked ++ cols) hrest hskip' k' hk' c hc
      have hk'_res : k' < (placeManyPaths (baseBlocked ++ cols) vStart rest).2.length := by
        rw [placeManyPaths_perPath_length]; exact hk'
      have hle_flat :
          ((placeManyPaths (baseBlocked ++ cols) vStart rest).2[k']'hk'_res).length ≤
            (placeManyPaths (baseBlocked ++ cols) vStart rest).1.length := by
        rw [placeManyPaths_flatten]
        exact length_getElem_le_length_flatten _ k' hk'_res
      simp only [List.length_append] at hrec ⊢
      dsimp only [cols] at hrec hle_flat
      omega

/-- Simplified corollary of `placeManyPaths_endpoint_le` dropping the `- cols.length` term. -/
theorem placeManyPaths_endpoint_le_total (baseBlocked : List Nat) (vStart skipCnt : Nat)
    (pathsDisps : List (List Nat))
    (hpos : ∀ disps ∈ pathsDisps, ∀ d ∈ disps, 0 < d)
    (hskip : vStart ≤ skipCnt + OuterPressure.countLe baseBlocked vStart)
    (k : Nat) (hk : k < pathsDisps.length) :
    ∀ c ∈ (placeManyPaths baseBlocked vStart pathsDisps).2[k]'(by
        rw [placeManyPaths_perPath_length]; exact hk),
      c ≤ skipCnt + (pathsDisps[k]'hk).sum + baseBlocked.length +
        (placeManyPaths baseBlocked vStart pathsDisps).1.length := by
  intro c hc
  have h := placeManyPaths_endpoint_le baseBlocked vStart skipCnt pathsDisps hpos hskip k hk c hc
  omega

/-! ## 3. Bridge to `GuardPath` and `PathPlan` -/

/-- List of displacements `I.pairA (p.startPair + k)` for `0 ≤ k < p.len`. -/
def pathDisps (I : ReducedInput) (p : GuardPath) : List Nat :=
  (List.range p.len).map (fun k => I.pairA (p.startPair + k))

theorem pathDisps_length (I : ReducedInput) (p : GuardPath) :
    (pathDisps I p).length = p.len := by
  unfold pathDisps
  rw [List.length_map, List.length_range]

theorem pathDisps_getElem (I : ReducedInput) (p : GuardPath) (k : Nat)
    (hk : k < (pathDisps I p).length) :
    (pathDisps I p)[k]'hk = I.pairA (p.startPair + k) := by
  have hkp : k < p.len := by rw [pathDisps_length] at hk; exact hk
  simp [pathDisps, List.getElem_map, List.getElem_range]

theorem pathDisps_sum (I : ReducedInput) (p : GuardPath) :
    (pathDisps I p).sum = I.sumPairA p.startPair p.len := rfl

theorem pathDisps_pos (I : ReducedInput) (p : GuardPath) (hend : p.startPair + p.len ≤ I.pPos) :
    ∀ d ∈ pathDisps I p, 0 < d := by
  intro d hd
  unfold pathDisps at hd
  rw [List.mem_map] at hd
  rcases hd with ⟨k, hk, rfl⟩
  rw [List.mem_range] at hk
  have hpPos_le := I.pPos_le_P
  exact (I.pairA_pos_iff (p.startPair + k) (by omega)).mpr (by omega)

theorem pathDisps_of_plan_pos {I : ReducedInput} (plan : PathPlan I)
    (p : GuardPath) (hp : p ∈ plan.paths) :
    ∀ d ∈ pathDisps I p, 0 < d :=
  pathDisps_pos I p (plan.end_le_pPos p hp)

end Pinwheel.ThreeVisits.ShiftedGuards
