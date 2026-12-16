import Pinwheel.ThreeVisits.ShiftedGuards.StepLayout

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Step Placement, Guard Assignment, and Key-Rank Bounds (`shifted_guards.md`, Sections 7–8)

Constructs a `StepLayout I` for every `ReducedInput I` with `I.a < 2 * I.t`:
1. Partitions `plan.paths` into special and ordinary paths and reorders the `L` promoted guards.
2. Places special step columns at `⌊(D + U)/2⌋ + l`, ordinary step columns via `placeManyPaths`
   after skipping the first `J + q + H` unblocked columns, and zero-pair step columns via
   `largestFree`.
3. Defines `Z` as the first `G + g` columns outside `crossCols ++ stepCols`, assigns the row-3
   initial order (`guardInitKey`, `longFirst`), performs cyclic path key exchanges (`guardFinalKey`,
   `pairKey`), and assigns row-2 guard firsts (`guardFirst`).
4. Verifies all wait, deadline, disjointness, permutation, and key-rank bounds.
-/

/-! ## Section 1: Pure `List` and `countLe` helpers -/

private def indexOf {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, a => if x = a then 0 else indexOf xs a + 1

private theorem indexOf_lt_of_mem {α : Type} [DecidableEq α] {l : List α} {a : α} (h : a ∈ l) :
    indexOf l a < l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    unfold indexOf
    by_cases hxa : x = a
    · rw [ite_eq_left hxa]; simp
    · rw [ite_eq_right hxa]
      simp only [List.mem_cons] at h
      rcases h with rfl | hxs
      · exact absurd rfl hxa
      · have := ih hxs; simp; omega

private theorem getElem_indexOf {α : Type} [DecidableEq α] {l : List α} {a : α} (h : a ∈ l) :
    l[indexOf l a]'(indexOf_lt_of_mem h) = a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    unfold indexOf
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte, List.getElem_cons_zero]
    · simp only [hxa, ↓reduceIte, List.getElem_cons_succ]
      simp only [List.mem_cons] at h
      rcases h with rfl | hxs
      · exact absurd rfl hxa
      · exact ih hxs

private theorem indexOf_getElem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {i : Nat} (hi : i < l.length) : indexOf l (l[i]'hi) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp [indexOf]
    | succ i' =>
      have hi' : i' < xs.length := by simp at hi; omega
      have hne : x ≠ xs[i']'hi' := fun heq => hnd.1 (heq ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, indexOf, ite_eq_right hne]
      rw [ih hnd.2 hi']

private theorem pairwise_lt_getElem_add_le {l : List Nat} (hp : l.Pairwise (· < ·))
    {i j : Nat} (hij : i ≤ j) (hj : j < l.length) :
    l[i]'(by omega) + (j - i) ≤ l[j]'hj := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; omega
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; omega
    · have hij' : i ≤ j := by omega
      have hj' : j < l.length := by omega
      have hrec := ih hij' hj'
      have hlt : l[j]'hj' < l[j + 1]'hj := pairwise_lt_getElem hp hj' hj (by omega)
      omega

private theorem pairwise_lt_getElem_ge_index {l : List Nat} (hp : l.Pairwise (· < ·))
    {i : Nat} (hi : i < l.length) : i ≤ l[i]'hi := by
  have h0 := pairwise_lt_getElem_add_le hp (Nat.zero_le i) hi
  omega

private theorem pairwise_lt_inj {l : List Nat} (hp : l.Pairwise (· < ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) :
    i = j := by
  by_cases hlt : i < j
  · have := pairwise_lt_getElem hp hi hj hlt; omega
  · by_cases hgt : j < i
    · have := pairwise_lt_getElem hp hj hi hgt; omega
    · omega

private theorem perm_filter_append_filter_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p ++ l.filter (fun x => !p x)).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih =>
    cases hpa : p a with
    | true =>
      simp only [List.filter_cons, hpa, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a
    | false =>
      simp only [List.filter_cons, hpa, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact List.perm_middle.trans (ih.cons a)

private theorem perm_flatten_of_perm {α : Type} {l₁ l₂ : List (List α)} (h : l₁.Perm l₂) :
    l₁.flatten.Perm l₂.flatten := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    simp only [List.flatten_cons]
    exact ih.append_left x
  | swap x y l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right l.flatten
  | trans _ _ ih1 ih2 =>
    exact ih1.trans ih2

private theorem range_append_shift {a b : Nat} (h : a ≤ b) :
    List.range a ++ (List.range (b - a)).map (· + a) = List.range b := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    rw [List.getElem_append]
    split
    · rename_i hia
      simp [List.getElem_range]
    · rename_i hnia
      simp only [List.length_range] at hnia
      simp [List.getElem_map, List.getElem_range]
      omega

private theorem take_filter_eq_take_of_all {α : Type} (l : List α) (p : α → Bool) (k : Nat)
    (hall : ∀ x ∈ l.take k, p x = true) :
    (l.filter p).take k = l.take k := by
  have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  conv => lhs; rw [hsplit]
  rw [List.filter_append]
  have hself : (l.take k).filter p = l.take k := List.filter_eq_self.mpr hall
  rw [hself, List.take_append]
  have hlen : (l.take k).length ≤ k := List.length_take_le k l
  by_cases hkl : k ≤ l.length
  · have htk : (l.take k).length = k := by rw [List.length_take]; omega
    rw [List.take_of_length_le hlen, htk, Nat.sub_self, List.take_zero, List.append_nil]
  · have hdrop : l.drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.filter_nil, List.take_nil, List.append_nil, List.take_of_length_le hlen]

private theorem freeRange_append_eq_filter (D : Nat) (b₁ b₂ : List Nat) :
    freeRange D (b₁ ++ b₂) = (freeRange D b₁).filter (fun x => !b₂.contains x) := by
  unfold freeRange
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  simp only [List.contains_append, Bool.not_or, Bool.and_comm]

private theorem freeRange_take_append_eq (D : Nat) (b₁ b₂ : List Nat) (k : Nat)
    (hall : ∀ x ∈ (freeRange D b₁).take k, ∀ y ∈ b₂, x < y) :
    (freeRange D (b₁ ++ b₂)).take k = (freeRange D b₁).take k := by
  rw [freeRange_append_eq_filter]
  apply take_filter_eq_take_of_all
  intro x hx
  simp only [Bool.not_eq_true']
  cases hc : b₂.contains x with
  | false => rfl
  | true =>
    exfalso
    have hmem := List.contains_iff_mem.mp hc
    have hlt := hall x hx x hmem
    omega

private theorem countLe_eq_zero_of_all_gt {l : List Nat} {M : Nat}
    (hgt : ∀ x ∈ l, M < x) : OuterPressure.countLe l M = 0 := by
  unfold OuterPressure.countLe
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.countP_cons]
    have ha : M < a := hgt a (by simp)
    have hnot : ¬ (a ≤ M) := by omega
    rw [decide_eq_false hnot]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih (fun x hx => hgt x (by simp [hx]))

private theorem countLe_eq_length_of_all_le {l : List Nat} {M : Nat}
    (hle : ∀ x ∈ l, x ≤ M) : OuterPressure.countLe l M = l.length := by
  unfold OuterPressure.countLe
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.countP_cons, decide_eq_true (hle a (by simp))]
    simp only [↓reduceIte, List.length_cons]
    rw [ih (fun x hx => hle x (by simp [hx]))]

private theorem nodup_length_le_of_subset_aux {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha_in : a ∈ l₂ := hsub a (by simp)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hrec := ih hnd.2 hsub'
    have hlen : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha_in
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha_in
    simp only [List.length_cons]
    omega

private theorem countLe_le_length_of_filter_subset {l₁ l₂ : List Nat} {M : Nat}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ≤ M → x ∈ l₂) :
    OuterPressure.countLe l₁ M ≤ l₂.length := by
  unfold OuterPressure.countLe
  rw [List.countP_eq_length_filter]
  apply nodup_length_le_of_subset_aux (hnd.filter _)
  intro x hx
  rw [List.mem_filter, decide_eq_true_eq] at hx
  exact hsub x hx.1 hx.2

private theorem nodup_map_finRange {n : Nat} {f : Fin n → Nat}
    (hinj : ∀ i j, f i = f j → i = j) :
    ((List.finRange n).map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact (List.nodup_finRange n).imp (fun hne heq => hne (hinj _ _ heq))

private theorem map_finRange_eq_of_getElem {n : Nat} (l : List Nat) (hlen : l.length = n) :
    (List.finRange n).map (fun i : Fin n => l[i.val]'(by omega)) = l := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp

/-! ## Section 2: `ReducedInput` arithmetic helpers -/

private theorem g_add_P_add_two_w_eq_a (I : ReducedInput) (ha : I.a < 2 * I.t) :
    I.g + I.P + 2 * I.w = I.a := by
  have hCw := I.C_ge_w
  have hCH := I.C_add_H_le_t ha
  have hPa := I.P_le_a ha
  by_cases hw : 0 < I.w
  · have h2wP := I.two_w_add_P_le_a ha hw
    dsimp only [ReducedInput.g, ReducedInput.P, ReducedInput.w, ReducedInput.H] at *
    omega
  · dsimp only [ReducedInput.g, ReducedInput.P, ReducedInput.w, ReducedInput.H] at *
    omega

private theorem H_add_m_eq_a_add_w (I : ReducedInput) :
    I.H + I.m = I.a + I.w := by
  have ht := I.ht_le
  dsimp only [ReducedInput.H, ReducedInput.m, ReducedInput.w] at *
  omega

private theorem guardSigma_le_g (I : ReducedInput) (ha : I.a < 2 * I.t) :
    I.guardSigma ≤ I.g := by
  unfold ReducedInput.guardSigma
  cases hins : I.isInsertion with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hHg := I.H_le_g ha
    omega
  | true =>
    simp only [↓reduceIte]
    unfold ReducedInput.isInsertion at hins
    rw [decide_eq_true_eq] at hins
    omega

private theorem G_sub_M_add_guardSigma_le_GH (I : ReducedInput) :
    I.G - I.M + I.guardSigma ≤ I.G + I.H := by
  have hMG := I.M_le_G
  unfold ReducedInput.guardSigma
  cases I.isInsertion <;> simp <;> omega

private theorem unavail_guardFirst_le_max (I : ReducedInput) (ha : I.a < 2 * I.t)
    {k : Nat} (hk : k < I.G - I.M) :
    (k + 1) + I.guardSigma ≤ max (k + 1) I.a := by
  have hMG := I.M_le_G
  have hPm := I.P_le_m ha
  have ht := I.ht_le
  by_cases hs0 : I.guardSigma = 0
  · omega
  · by_cases hH : 0 < I.H
    · have hle := G_sub_M_add_guardSigma_le_GH I
      have hGH_le_a : I.G + I.H ≤ I.a := by
        dsimp only [ReducedInput.G, ReducedInput.H, ReducedInput.m] at *
        omega
      omega
    · have hH0 : I.H = 0 := by omega
      have hins : I.isInsertion = true := by
        cases h : I.isInsertion with
        | true => rfl
        | false =>
          unfold ReducedInput.guardSigma at hs0
          rw [h, hH0] at hs0
          simp at hs0
      have hsig : I.guardSigma = I.M - 2 * I.w := by
        unfold ReducedInput.guardSigma
        rw [hins, hH0]
        simp
      have hG_eq : I.G = I.a + I.w - I.P := by
        dsimp only [ReducedInput.G, ReducedInput.m, ReducedInput.w, ReducedInput.H] at *
        omega
      omega

private theorem unavail_row3_diff_le_a (I : ReducedInput) (ha : I.a < 2 * I.t) :
    I.g + I.L + I.H + (if I.isInsertion then I.P else 0) ≤ I.guardSigma + I.a := by
  have hgp := g_add_P_add_two_w_eq_a I ha
  have hLP : I.L ≤ I.P := Nat.min_le_left I.P I.M
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  unfold ReducedInput.guardSigma
  cases hins : I.isInsertion with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases hH : 0 < I.H
    · have hw0 : I.w = 0 := by dsimp only [ReducedInput.H, ReducedInput.w] at *; omega
      omega
    · omega
  | true =>
    simp only [↓reduceIte]
    omega

private theorem q_le_sAt_of_lt_G (I : ReducedInput) (ha : I.a < 2 * I.t)
    {k : Nat} (hk : k < I.G) : I.q ≤ I.sAt k := by
  have hA := I.A_eq ha
  have hAt := I.A_le_at ha
  have hkat : k < I.a + I.t := by omega
  have hsuf := I.hs_suffix ⟨k, hkat⟩
  unfold ReducedInput.sAt ReducedInput.s
  rw [dite_eq_left hkat]
  omega

private theorem succ_le_sAt_of_lt_G (I : ReducedInput) (ha : I.a < 2 * I.t)
    {k : Nat} (hk : k < I.G) : k + 1 ≤ I.sAt k := by
  have hA := I.A_eq ha
  have hAt := I.A_le_at ha
  have hkat : k < I.a + I.t := by omega
  have hsuf := I.hs_suffix ⟨k, hkat⟩
  dsimp only at hsuf
  unfold ReducedInput.sAt ReducedInput.s
  rw [dite_eq_left hkat]
  omega

private theorem a_le_sAt_of_ge_u (I : ReducedInput) (ha : I.a < 2 * I.t)
    {k : Nat} (hku : I.u ≤ k) (hk : k < I.G) : I.a ≤ I.sAt k := by
  have hA := I.A_eq ha
  have hAt := I.A_le_at ha
  have hkat : k < I.a + I.t := by omega
  have hiff := I.s_lt_a_iff ⟨k, hkat⟩
  unfold ReducedInput.sAt
  rw [dite_eq_left hkat]
  dsimp only at hiff
  omega

private theorem D_add_sAt_le_dAt (I : ReducedInput) (ha : I.a < 2 * I.t)
    {k : Nat} (hk : k < I.G) : I.D + I.sAt k ≤ I.dAt k := by
  have hA := I.A_eq ha
  have hAt := I.A_le_at ha
  have hkat : k < I.a + I.t := by omega
  unfold ReducedInput.sAt ReducedInput.dAt
  rw [dite_eq_left hkat, dite_eq_left hkat]
  exact I.hs_add_D_le ⟨k, hkat⟩

private theorem sAt_le_D (I : ReducedInput) (k : Nat) : I.sAt k ≤ I.D := by
  unfold ReducedInput.sAt
  split
  · exact I.hs_le_D _
  · exact Nat.le_refl _

/-! ## Section 3: PathPlan partition and promoted guard reordering -/

private def specPaths {I : ReducedInput} (plan : PathPlan I) : List GuardPath :=
  plan.paths.filter (·.isSpecial)

private def ordPaths {I : ReducedInput} (plan : PathPlan I) : List GuardPath :=
  plan.paths.filter (fun p => !p.isSpecial)

private theorem plan_paths_map_guardIdx {I : ReducedInput} (plan : PathPlan I) :
    plan.paths.map (·.guardIdx) = List.range plan.paths.length := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact plan.guardIdx_eq i (by simp at h1; exact h1)

private theorem plan_paths_nodup {I : ReducedInput} (plan : PathPlan I) :
    plan.paths.Nodup := by
  have hnd : (plan.paths.map (·.guardIdx)).Nodup := by
    rw [plan_paths_map_guardIdx]
    exact List.nodup_range
  rw [List.Nodup, List.pairwise_map] at hnd
  exact hnd.imp (fun hne heq => hne (congrArg GuardPath.guardIdx heq))

private theorem specPaths_nodup {I : ReducedInput} (plan : PathPlan I) :
    (specPaths plan).Nodup :=
  (plan_paths_nodup plan).filter _

private theorem ordPaths_nodup {I : ReducedInput} (plan : PathPlan I) :
    (ordPaths plan).Nodup :=
  (plan_paths_nodup plan).filter _

private theorem specPaths_append_ordPaths_perm {I : ReducedInput} (plan : PathPlan I) :
    (specPaths plan ++ ordPaths plan).Perm plan.paths :=
  perm_filter_append_filter_not plan.paths (·.isSpecial)

private theorem specPaths_len_add_ordPaths_len {I : ReducedInput} (plan : PathPlan I) :
    (specPaths plan).length + (ordPaths plan).length = plan.paths.length := by
  have h := (specPaths_append_ordPaths_perm plan).length_eq
  rwa [List.length_append] at h

private theorem plan_take_sum_len {I : ReducedInput} (plan : PathPlan I) :
    ∀ k (hk : k < plan.paths.length),
      ((plan.paths.take (k + 1)).map (·.len)).sum =
        (plan.paths[k]'hk).startPair + (plan.paths[k]'hk).len := by
  intro k
  induction k with
  | zero =>
    intro hk
    have htake : plan.paths.take 1 = [plan.paths[0]'hk] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        have hi0 : i = 0 := by simp at h2; omega
        subst hi0; simp
    rw [htake, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        plan.start_zero hk, Nat.zero_add, Nat.add_zero]
  | succ k ih =>
    intro hk
    have hk' : k < plan.paths.length := by omega
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append,
        ih hk', plan.contiguous k hk]
    simp

private theorem plan_paths_sum_len {I : ReducedInput} (plan : PathPlan I) :
    (plan.paths.map (·.len)).sum = I.pPos := by
  rcases plan.covers_all with ⟨hnil, hp0⟩ | ⟨hpos, hend⟩
  · rw [hnil, hp0]; rfl
  · have hlast : plan.paths.length - 1 < plan.paths.length := by omega
    have h := plan_take_sum_len plan (plan.paths.length - 1) hlast
    have htake : plan.paths.take (plan.paths.length - 1 + 1) = plan.paths := by
      have heq : plan.paths.length - 1 + 1 = plan.paths.length := by omega
      rw [heq, List.take_length]
    rw [htake] at h
    omega

private theorem perm_sum_eq_nat {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sum_replicate_one (n : Nat) : (List.replicate n 1).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]; omega

private theorem specPaths_len_add_ord_sum_len {I : ReducedInput} (plan : PathPlan I) :
    (specPaths plan).length + ((ordPaths plan).map (·.len)).sum = I.pPos := by
  have hspec_sum : ((specPaths plan).map (·.len)).sum = (specPaths plan).length := by
    have hmap : (specPaths plan).map (·.len) = List.replicate (specPaths plan).length 1 := by
      apply List.ext_getElem
      · simp
      · intro i h1 _
        simp only [List.getElem_map, List.getElem_replicate]
        have hi : i < (specPaths plan).length := by simp at h1; exact h1
        have hmem := List.getElem_mem hi
        unfold specPaths at hmem
        rw [List.mem_filter] at hmem
        exact plan.special_len_one _ hmem.1 hmem.2
    rw [hmap, sum_replicate_one]
  have hperm := perm_sum_eq_nat ((specPaths_append_ordPaths_perm plan).map (·.len))
  rw [List.map_append, List.sum_append, hspec_sum, plan_paths_sum_len] at hperm
  exact hperm

private theorem specPaths_idx_le_guardIdx {I : ReducedInput} (plan : PathPlan I)
    {l : Nat} (hl : l < (specPaths plan).length) :
    l ≤ ((specPaths plan)[l]'hl).guardIdx := by
  have hpw_all : (plan.paths.map (·.guardIdx)).Pairwise (· < ·) := by
    rw [plan_paths_map_guardIdx]
    exact List.pairwise_lt_range
  have hsub : ((specPaths plan).map (·.guardIdx)).Sublist (plan.paths.map (·.guardIdx)) :=
    (List.filter_sublist (l := plan.paths)).map _
  have hpw : ((specPaths plan).map (·.guardIdx)).Pairwise (· < ·) := hpw_all.sublist hsub
  have hge := pairwise_lt_getElem_ge_index hpw (i := l) (by simp; exact hl)
  simpa using hge

private theorem specPaths_idx_le_startPair {I : ReducedInput} (plan : PathPlan I)
    {l : Nat} (hl : l < (specPaths plan).length) :
    l ≤ ((specPaths plan)[l]'hl).startPair := by
  have h1 := specPaths_idx_le_guardIdx plan hl
  have hmem : ((specPaths plan)[l]'hl) ∈ plan.paths :=
    (List.mem_filter.mp (List.getElem_mem hl)).1
  have h2 := plan.startPair_ge_guardIdx _ hmem
  omega

/-- Reordered list of all `L` promoted guard indices (`0 .. L - 1`):
special path guards first, then ordinary path guards, then unused promoted guards. -/
private def promList {I : ReducedInput} (plan : PathPlan I) : List Nat :=
  (specPaths plan).map (·.guardIdx) ++
  (ordPaths plan).map (·.guardIdx) ++
  (List.range (I.L - plan.paths.length)).map (· + plan.paths.length)

private theorem promList_perm_range {I : ReducedInput} (plan : PathPlan I) :
    (promList plan).Perm (List.range I.L) := by
  unfold promList
  have h1 : ((specPaths plan).map (·.guardIdx) ++ (ordPaths plan).map (·.guardIdx)).Perm
      (List.range plan.paths.length) := by
    rw [← List.map_append, ← plan_paths_map_guardIdx plan]
    exact (specPaths_append_ordPaths_perm plan).map _
  have h2 := h1.append_right ((List.range (I.L - plan.paths.length)).map (· + plan.paths.length))
  rwa [range_append_shift plan.len_le_L] at h2

private theorem promList_length {I : ReducedInput} (plan : PathPlan I) :
    (promList plan).length = I.L := by
  rw [(promList_perm_range plan).length_eq, List.length_range]

private theorem promList_nodup {I : ReducedInput} (plan : PathPlan I) :
    (promList plan).Nodup :=
  (promList_perm_range plan).nodup_iff.mpr List.nodup_range

private def promSlot {I : ReducedInput} (plan : PathPlan I) (g : Nat) : Nat :=
  indexOf (promList plan) g

private theorem promSlot_lt {I : ReducedInput} (plan : PathPlan I) {g : Nat} (hg : g < I.L) :
    promSlot plan g < I.L := by
  have hmem : g ∈ promList plan := (promList_perm_range plan).mem_iff.mpr (List.mem_range.mpr hg)
  have hlt := indexOf_lt_of_mem hmem
  rwa [promList_length plan] at hlt

private theorem promSlot_inj {I : ReducedInput} (plan : PathPlan I)
    {g₁ g₂ : Nat} (h1 : g₁ < I.L) (h2 : g₂ < I.L)
    (heq : promSlot plan g₁ = promSlot plan g₂) : g₁ = g₂ := by
  have hm1 : g₁ ∈ promList plan := (promList_perm_range plan).mem_iff.mpr (List.mem_range.mpr h1)
  have hm2 : g₂ ∈ promList plan := (promList_perm_range plan).mem_iff.mpr (List.mem_range.mpr h2)
  have hg1 := getElem_indexOf hm1
  have hg2 := getElem_indexOf hm2
  unfold promSlot at heq
  rw [← hg1, ← hg2]
  congr 1

private theorem promSlot_spec {I : ReducedInput} (plan : PathPlan I)
    {l : Nat} (hl : l < (specPaths plan).length) :
    promSlot plan ((specPaths plan)[l]'hl).guardIdx = l := by
  have hlt : l < (promList plan).length := by
    have := specPaths_len_add_ordPaths_len plan
    have := plan.len_le_L
    rw [promList_length plan]; omega
  have hget : (promList plan)[l]'hlt = ((specPaths plan)[l]'hl).guardIdx := by
    simp only [promList]
    rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; exact hl)]
    simp
  unfold promSlot
  rw [← hget]
  exact indexOf_getElem (promList_nodup plan) hlt

private theorem promSlot_ord {I : ReducedInput} (plan : PathPlan I)
    {r : Nat} (hr : r < (ordPaths plan).length) :
    promSlot plan ((ordPaths plan)[r]'hr).guardIdx = (specPaths plan).length + r := by
  have hso := specPaths_len_add_ordPaths_len plan
  have hlt : (specPaths plan).length + r < (promList plan).length := by
    have := plan.len_le_L
    rw [promList_length plan]; omega
  have hget : (promList plan)[(specPaths plan).length + r]'hlt = ((ordPaths plan)[r]'hr).guardIdx := by
    simp only [promList]
    rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp)]
    simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map]
  unfold promSlot
  rw [← hget]
  exact indexOf_getElem (promList_nodup plan) hlt

/-! ## Section 4: Step column construction and properties -/

private def specCols (I : ReducedInput) (plan : PathPlan I) : List Nat :=
  (List.range (specPaths plan).length).map (fun l => (I.D + I.U) / 2 + (l + 1))

private def baseBlocked (I : ReducedInput) (plan : PathPlan I) : List Nat :=
  I.crossCols ++ specCols I plan

private def skipCnt (I : ReducedInput) : Nat :=
  I.J + I.q + I.H

private def skipEnd (I : ReducedInput) (plan : PathPlan I) : Nat :=
  if (ordPaths plan).isEmpty then 0
  else ((freeRange I.D (baseBlocked I plan))[skipCnt I - 1]?).getD 0

private def ordRes (I : ReducedInput) (plan : PathPlan I) : List Nat × List (List Nat) :=
  placeManyPaths (baseBlocked I plan) (skipEnd I plan) ((ordPaths plan).map (pathDisps I))

private def ordAllCols (I : ReducedInput) (plan : PathPlan I) : List Nat :=
  (ordRes I plan).1

private def ordPerPath (I : ReducedInput) (plan : PathPlan I) : List (List Nat) :=
  (ordRes I plan).2

private def posBlocked (I : ReducedInput) (plan : PathPlan I) : List Nat :=
  baseBlocked I plan ++ ordAllCols I plan

private def zeroCols (I : ReducedInput) (plan : PathPlan I) : List Nat :=
  largestFree I.D (posBlocked I plan) (I.P - I.pPos)

private def pathCols (I : ReducedInput) (plan : PathPlan I) (p : GuardPath) : List Nat :=
  if p.isSpecial then
    [(I.D + I.U) / 2 + (indexOf (specPaths plan) p + 1)]
  else
    ((ordPerPath I plan)[indexOf (ordPaths plan) p]?).getD []

private def posStepCols (I : ReducedInput) (plan : PathPlan I) : List Nat :=
  (plan.paths.map (pathCols I plan)).flatten

private def stepColsList (I : ReducedInput) (plan : PathPlan I) : List Nat :=
  posStepCols I plan ++ zeroCols I plan

/-! ### Special step column properties -/

private theorem specCols_length (I : ReducedInput) (plan : PathPlan I) :
    (specCols I plan).length = (specPaths plan).length := by
  simp [specCols]

private theorem specCols_pairwise_lt (I : ReducedInput) (plan : PathPlan I) :
    (specCols I plan).Pairwise (· < ·) := by
  unfold specCols
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun {a b} h => by omega)

private theorem specCols_nodup (I : ReducedInput) (plan : PathPlan I) :
    (specCols I plan).Nodup :=
  pairwise_lt_nodup (specCols_pairwise_lt I plan)

private theorem specCol_bounds (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {l : Nat} (hl : l < (specPaths plan).length) :
    let i := ((specPaths plan)[l]'hl).startPair
    2 * I.a < (I.D + I.U) / 2 + (l + 1) ∧
    (I.D + I.U) / 2 + (l + 1) + I.pairA i ≤ I.D ∧
    (I.D + I.U) / 2 + (l + 1) ∉ I.crossCols := by
  intro i
  have hmem : ((specPaths plan)[l]'hl) ∈ plan.paths ∧ ((specPaths plan)[l]'hl).isSpecial = true :=
    List.mem_filter.mp (List.getElem_mem hl)
  rcases hmem with ⟨hp_mem, hp_spec⟩
  have hlen1 := plan.special_len_one _ hp_mem hp_spec
  have hend := plan.end_le_pPos _ hp_mem
  have hpPos_le := I.pPos_le_P
  have hi_lt_pPos : i < I.pPos := by dsimp only [i]; omega
  have hi_lt_P : i < I.P := by omega
  have hP : 0 < I.P := by omega
  have hposA : 0 < I.pairA i := (I.pairA_pos_iff i hi_lt_P).mpr hi_lt_pPos
  have hli : l ≤ i := specPaths_idx_le_startPair plan hl
  have h7 := I.margin_eq7_pair ha hP hi_lt_P hposA
  have h4a := I.h4a_le_D
  refine ⟨by omega, by omega, ?_⟩
  intro hxc
  rw [I.mem_crossCols_iff] at hxc
  rcases hxc with ⟨j, hjeq⟩
  have hhalf := I.crossX_le_half_pos ha hP j.isLt
  omega

private theorem specCols_all_props (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (∀ x ∈ specCols I plan, 2 * I.a < x) ∧
    (∀ x ∈ specCols I plan, 1 ≤ x ∧ x ≤ I.D) ∧
    (∀ x ∈ specCols I plan, x ∉ I.crossCols) := by
  have hgen : ∀ x ∈ specCols I plan, 2 * I.a < x ∧ 1 ≤ x ∧ x ≤ I.D ∧ x ∉ I.crossCols := by
    intro x hx
    unfold specCols at hx
    rw [List.mem_map] at hx
    rcases hx with ⟨l, hl, rfl⟩
    rw [List.mem_range] at hl
    rcases specCol_bounds I ha plan hl with ⟨h2a, hD, hnc⟩
    exact ⟨h2a, by omega, by omega, hnc⟩
  exact ⟨fun x hx => (hgen x hx).1,
         fun x hx => ⟨(hgen x hx).2.1, (hgen x hx).2.2.1⟩,
         fun x hx => (hgen x hx).2.2.2⟩

private theorem baseBlocked_nodup (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (baseBlocked I plan).Nodup := by
  unfold baseBlocked
  rw [List.nodup_append]
  refine ⟨I.crossCols_nodup, specCols_nodup I plan, ?_⟩
  intro a ha_c b hb_s heq
  exact (specCols_all_props I ha plan).2.2 b hb_s (heq ▸ ha_c)

private theorem baseBlocked_bounds (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    ∀ x ∈ baseBlocked I plan, 1 ≤ x ∧ x ≤ I.D := by
  intro x hx
  unfold baseBlocked at hx
  rcases List.mem_append.mp hx with hc | hs
  · rw [I.mem_crossCols_iff] at hc
    rcases hc with ⟨j, rfl⟩
    exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩
  · exact (specCols_all_props I ha plan).2.1 x hs

private theorem baseBlocked_length (I : ReducedInput) (plan : PathPlan I) :
    (baseBlocked I plan).length = I.H + (specPaths plan).length := by
  unfold baseBlocked
  rw [List.length_append, I.crossCols_length, specCols_length]

private theorem freeRange_crossCols_getElem_le (I : ReducedInput) (ha : I.a < 2 * I.t)
    {r : Nat} (hr : r < (freeRange I.D I.crossCols).length) :
    (freeRange I.D I.crossCols)[r]'hr ≤ (r + 1) + I.H := by
  have hsub : ∀ x ∈ I.crossCols, 1 ≤ x ∧ x ≤ I.D := by
    intro x hx
    rw [I.mem_crossCols_iff] at hx
    rcases hx with ⟨j, rfl⟩
    exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩
  have heq := freeRange_getElem_le_add_countLe I.D I.crossCols I.crossCols_nodup hsub r hr
  have hle := countLe_le_length I.crossCols ((freeRange I.D I.crossCols)[r]'hr)
  rw [I.crossCols_length] at hle
  omega

private theorem freeRange_baseBlocked_take_J (I : ReducedInput) (ha : I.a < 2 * I.t)
    (plan : PathPlan I) :
    (freeRange I.D (baseBlocked I plan)).take I.J =
      (freeRange I.D I.crossCols).take I.J := by
  unfold baseBlocked
  apply freeRange_take_append_eq
  intro x hx y hy
  rcases List.getElem_of_mem hx with ⟨r, hr, rfl⟩
  rw [List.getElem_take]
  have hr_len : r < (freeRange I.D I.crossCols).length := by
    rw [List.length_take] at hr; omega
  have hr_J : r < I.J := by rw [List.length_take] at hr; omega
  have hle := freeRange_crossCols_getElem_le I ha hr_len
  have hJ := I.J_le_Gg ha
  have hR := I.R_eq ha
  have hR2a := I.R_le_two_a ha
  have hy2a := (specCols_all_props I ha plan).1 y hy
  omega

/-! ### Ordinary step column properties -/

private theorem ordPaths_nonempty_facts (I : ReducedInput) (ha : I.a < 2 * I.t)
    (plan : PathPlan I) (hne : (ordPaths plan).isEmpty = false) :
    0 < I.P ∧ 0 < I.J ∧ 0 < skipCnt I ∧
    skipCnt I ≤ (freeRange I.D (baseBlocked I plan)).length := by
  have hpos_len : 0 < (ordPaths plan).length := by
    cases h : ordPaths plan with
    | nil => simp [h] at hne
    | cons _ _ => simp
  have hp0 := List.getElem_mem (n := 0) hpos_len
  have hp_mem : ((ordPaths plan)[0]'hpos_len) ∈ plan.paths := (List.mem_filter.mp hp0).1
  have hplen := plan.len_pos _ hp_mem
  have hpend := plan.end_le_pPos _ hp_mem
  have hpPos_le := I.pPos_le_P
  have hP : 0 < I.P := by omega
  have hso := specPaths_len_add_ordPaths_len plan
  have hLP : I.L ≤ I.P := Nat.min_le_left I.P I.M
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  have hMG := I.M_le_G
  have hlenL := plan.len_le_L
  have hJGH := I.J_ge_GH ha
  have hJ : 0 < I.J := by omega
  have hskip_pos : 0 < skipCnt I := by unfold skipCnt; omega
  have hfr_len : (freeRange I.D (baseBlocked I plan)).length = I.D - (baseBlocked I plan).length :=
    freeRange_length_eq I.D (baseBlocked I plan) (baseBlocked_nodup I ha plan) (baseBlocked_bounds I ha plan)
  have hblen := baseBlocked_length I plan
  have hJGg := I.J_le_Gg ha
  have hR := I.R_eq ha
  have hRqH := I.R_add_q_add_H_le_D ha hP
  refine ⟨hP, hJ, hskip_pos, ?_⟩
  rw [hfr_len, hblen]
  unfold skipCnt
  omega

private theorem skipEnd_eq_getElem (I : ReducedInput) (ha : I.a < 2 * I.t)
    (plan : PathPlan I) (hne : (ordPaths plan).isEmpty = false) :
    ∃ hidx : skipCnt I - 1 < (freeRange I.D (baseBlocked I plan)).length,
      skipEnd I plan = (freeRange I.D (baseBlocked I plan))[skipCnt I - 1]'hidx := by
  rcases ordPaths_nonempty_facts I ha plan hne with ⟨_, _, hpos, hle⟩
  have hidx : skipCnt I - 1 < (freeRange I.D (baseBlocked I plan)).length := by omega
  refine ⟨hidx, ?_⟩
  unfold skipEnd
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.getElem?_eq_getElem hidx]
  rfl

private theorem skipEnd_props (I : ReducedInput) (ha : I.a < 2 * I.t)
    (plan : PathPlan I) (hne : (ordPaths plan).isEmpty = false) :
    skipEnd I plan = skipCnt I + OuterPressure.countLe (baseBlocked I plan) (skipEnd I plan) ∧
    OuterPressure.countLe (freeRange I.D (baseBlocked I plan)) (skipEnd I plan) = skipCnt I ∧
    1 ≤ skipEnd I plan ∧ skipEnd I plan ≤ I.D := by
  rcases ordPaths_nonempty_facts I ha plan hne with ⟨_, _, hpos, _⟩
  rcases skipEnd_eq_getElem I ha plan hne with ⟨hidx, hse⟩
  rw [hse]
  have heq := freeRange_getElem_le_add_countLe I.D (baseBlocked I plan)
    (baseBlocked_nodup I ha plan) (baseBlocked_bounds I ha plan) (skipCnt I - 1) hidx
  have hcnt := countLe_getElem_eq_succ (freeRange_pairwise_lt I.D (baseBlocked I plan)) hidx
  have hmem := (freeRange_mem_iff I.D (baseBlocked I plan) _).mp (List.getElem_mem hidx)
  have hsub : skipCnt I - 1 + 1 = skipCnt I := by omega
  rw [hsub] at heq hcnt
  exact ⟨heq, hcnt, hmem.1, hmem.2.1⟩

private theorem ordDisps_pos (I : ReducedInput) (plan : PathPlan I) :
    ∀ disps ∈ (ordPaths plan).map (pathDisps I), ∀ d ∈ disps, 0 < d := by
  intro disps hdisps d hd
  rw [List.mem_map] at hdisps
  rcases hdisps with ⟨p, hp, rfl⟩
  unfold ordPaths at hp
  exact pathDisps_of_plan_pos plan p (List.mem_filter.mp hp).1 d hd

private theorem ordAllCols_length (I : ReducedInput) (plan : PathPlan I) :
    (ordAllCols I plan).length = ((ordPaths plan).map (·.len)).sum := by
  unfold ordAllCols ordRes
  rw [placeManyPaths_allCols_length, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact pathDisps_length I p

private theorem ordPerPath_length (I : ReducedInput) (plan : PathPlan I) :
    (ordPerPath I plan).length = (ordPaths plan).length := by
  unfold ordPerPath ordRes
  rw [placeManyPaths_perPath_length, List.length_map]

private theorem ordPerPath_getElem_length (I : ReducedInput) (plan : PathPlan I)
    {r : Nat} (hr : r < (ordPaths plan).length) :
    ((ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr)).length =
      ((ordPaths plan)[r]'hr).len := by
  unfold ordPerPath ordRes
  have hr' : r < ((ordPaths plan).map (pathDisps I)).length := by simp; exact hr
  have h := placeManyPaths_getElem_length (baseBlocked I plan) (skipEnd I plan)
    ((ordPaths plan).map (pathDisps I)) r hr'
  simp only [List.getElem_map, pathDisps_length] at h
  exact h

private theorem ordAllCols_nodup_disj (I : ReducedInput) (plan : PathPlan I) :
    (ordAllCols I plan).Nodup ∧
    (∀ x ∈ ordAllCols I plan, x ∉ baseBlocked I plan) ∧
    (∀ x ∈ ordAllCols I plan, skipEnd I plan < x) := by
  have hpos := ordDisps_pos I plan
  have hnd := placeManyPaths_nodup (baseBlocked I plan) (skipEnd I plan)
    ((ordPaths plan).map (pathDisps I)) hpos
  have hgt := placeManyPaths_all_gt (baseBlocked I plan) (skipEnd I plan)
    ((ordPaths plan).map (pathDisps I)) hpos
  exact ⟨hnd.1, hnd.2, hgt⟩

private theorem ordPerPath_mem_le_sAt (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {r : Nat} (hr : r < (ordPaths plan).length) :
    let p := (ordPaths plan)[r]'hr
    ∀ c ∈ (ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr),
      c ≤ I.sAt (I.G - I.M + p.guardIdx) := by
  intro p c hc
  have hne : (ordPaths plan).isEmpty = false := by
    cases h : ordPaths plan with
    | nil => simp [h] at hr
    | cons _ _ => rfl
  have hskip : skipEnd I plan ≤ skipCnt I + OuterPressure.countLe (baseBlocked I plan) (skipEnd I plan) :=
    Nat.le_of_eq (skipEnd_props I ha plan hne).1
  have hr' : r < ((ordPaths plan).map (pathDisps I)).length := by simp; exact hr
  have hbd := placeManyPaths_endpoint_le_total (baseBlocked I plan) (skipEnd I plan) (skipCnt I)
    ((ordPaths plan).map (pathDisps I)) (ordDisps_pos I plan) hskip r hr' c hc
  simp only [List.getElem_map, pathDisps_sum] at hbd
  have hblen := baseBlocked_length I plan
  have hol := ordAllCols_length I plan
  have htot := specPaths_len_add_ord_sum_len plan
  have hpPos_le := I.pPos_le_P
  have hpmem : p ∈ plan.paths ∧ p.isSpecial = false := by
    have hm : p ∈ plan.paths ∧ !p.isSpecial = true := List.mem_filter.mp (List.getElem_mem hr)
    exact ⟨hm.1, by simpa using hm.2⟩
  have hcap := plan.ordinary_cap p hpmem.1 hpmem.2
  have hord_eq : (placeManyPaths (baseBlocked I plan) (skipEnd I plan)
      ((ordPaths plan).map (pathDisps I))).1.length = (ordAllCols I plan).length := rfl
  rw [hord_eq, hblen, hol] at hbd
  dsimp only [p] at hcap ⊢
  unfold skipCnt at hbd
  unfold ReducedInput.Bcap at hcap
  omega

private theorem ordPerPath_mem_add_pairA_le_D (I : ReducedInput) (ha : I.a < 2 * I.t)
    (plan : PathPlan I) {r : Nat} (hr : r < (ordPaths plan).length)
    {j : Nat} (hj : j < ((ordPaths plan)[r]'hr).len) :
    let p := (ordPaths plan)[r]'hr
    let c := ((ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr))[j]'(by
      rw [ordPerPath_getElem_length I plan hr]; exact hj)
    c + I.pairA (p.startPair + j) ≤ I.D := by
  intro p c
  have hc_mem : c ∈ (ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr) :=
    List.getElem_mem _
  have hle_s := ordPerPath_mem_le_sAt I ha plan hr c hc_mem
  have hpmem : p ∈ plan.paths := (List.mem_filter.mp (List.getElem_mem hr)).1
  have hgi_lt : p.guardIdx < I.L := by
    rcases List.getElem_of_mem hpmem with ⟨k, hk, hkeq⟩
    have h1 := plan.guardIdx_eq k hk
    have h2 := plan.len_le_L
    rw [hkeq] at h1; omega
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  have hMG := I.M_le_G
  have hsort : I.sAt (I.G - I.M + p.guardIdx) ≤ I.sAt (I.G + 2 * (p.startPair + j)) :=
    I.sAt_sorted (by omega)
  have hsD := sAt_le_D I (I.G + 2 * (p.startPair + j))
  dsimp only [p, c] at hle_s hsort hsD ⊢
  unfold ReducedInput.pairA
  omega

private theorem ordAllCols_bounds (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    ∀ x ∈ ordAllCols I plan, 1 ≤ x ∧ x ≤ I.D := by
  intro x hx
  have hgt := (ordAllCols_nodup_disj I plan).2.2 x hx
  have hflat : ordAllCols I plan = (ordPerPath I plan).flatten :=
    placeManyPaths_flatten _ _ _
  rw [hflat, List.mem_flatten] at hx
  rcases hx with ⟨cols, hcols_mem, hx_cols⟩
  rcases List.getElem_of_mem hcols_mem with ⟨r, hr, rfl⟩
  have hr' : r < (ordPaths plan).length := by rwa [ordPerPath_length] at hr
  have hle := ordPerPath_mem_le_sAt I ha plan hr' x hx_cols
  have hsD := sAt_le_D I (I.G - I.M + ((ordPaths plan)[r]'hr').guardIdx)
  exact ⟨by omega, by omega⟩

/-! ### Zero-pair step column properties -/

private theorem posBlocked_props (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (posBlocked I plan).Nodup ∧
    (∀ x ∈ posBlocked I plan, 1 ≤ x ∧ x ≤ I.D) ∧
    (posBlocked I plan).length = I.H + I.pPos := by
  refine ⟨?_, ?_, ?_⟩
  · unfold posBlocked
    rw [List.nodup_append]
    refine ⟨baseBlocked_nodup I ha plan, (ordAllCols_nodup_disj I plan).1, ?_⟩
    intro a ha_b b hb_o heq
    exact (ordAllCols_nodup_disj I plan).2.1 b hb_o (heq ▸ ha_b)
  · intro x hx
    unfold posBlocked at hx
    rcases List.mem_append.mp hx with hb | ho
    · exact baseBlocked_bounds I ha plan x hb
    · exact ordAllCols_bounds I ha plan x ho
  · unfold posBlocked
    rw [List.length_append, baseBlocked_length, ordAllCols_length]
    have := specPaths_len_add_ord_sum_len plan
    omega

private theorem zeroCols_props (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (zeroCols I plan).length = I.P - I.pPos ∧
    (zeroCols I plan).Nodup ∧
    (∀ x ∈ zeroCols I plan, 1 ≤ x ∧ x ≤ I.D ∧ x ∉ posBlocked I plan) ∧
    (∀ x ∈ zeroCols I plan, I.D - (I.H + I.P) < x) ∧
    (∀ x ∈ zeroCols I plan, I.R < x) := by
  rcases posBlocked_props I ha plan with ⟨hnd, hbd, hlen⟩
  have hfr_len : (freeRange I.D (posBlocked I plan)).length = I.D - (I.H + I.pPos) := by
    rw [freeRange_length_eq I.D (posBlocked I plan) hnd hbd, hlen]
  have hpPos_le := I.pPos_le_P
  have hR := I.R_eq ha
  have h2R := I.two_R_le_D ha
  have hfit : I.P - I.pPos ≤ (freeRange I.D (posBlocked I plan)).length := by
    rw [hfr_len]; omega
  refine ⟨largestFree_length _ _ _ hfit,
    pairwise_lt_nodup (largestFree_pairwise_lt _ _ _),
    fun x hx => largestFree_mem _ _ _ x hx,
    ?_, ?_⟩
  · intro x hx
    have hgt := largestFree_gt I.D (posBlocked I plan) (I.P - I.pPos) x hx
    rw [hlen] at hgt
    have heq : I.H + I.pPos + (I.P - I.pPos) = I.H + I.P := by omega
    rwa [heq] at hgt
  · intro x hx
    have hgt := largestFree_gt I.D (posBlocked I plan) (I.P - I.pPos) x hx
    rw [hlen] at hgt
    omega

private theorem zeroCols_gt_skipEnd (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (hne : (ordPaths plan).isEmpty = false) :
    ∀ x ∈ zeroCols I plan, skipEnd I plan < x := by
  rcases ordPaths_nonempty_facts I ha plan hne with ⟨hP, _, _, _⟩
  rcases skipEnd_props I ha plan hne with ⟨hse_eq, hse_cnt, _, hse_D⟩
  rcases posBlocked_props I ha plan with ⟨hnd_p, hbd_p, hlen_p⟩
  have hord_cnt0 : OuterPressure.countLe (ordAllCols I plan) (skipEnd I plan) = 0 :=
    countLe_eq_zero_of_all_gt (ordAllCols_nodup_disj I plan).2.2
  have hfr_p := freeRange_countLe I.D (posBlocked I plan) hnd_p hbd_p (skipEnd I plan) hse_D
  have hfr_b := freeRange_countLe I.D (baseBlocked I plan)
    (baseBlocked_nodup I ha plan) (baseBlocked_bounds I ha plan) (skipEnd I plan) hse_D
  have hcnt_p : OuterPressure.countLe (posBlocked I plan) (skipEnd I plan) =
      OuterPressure.countLe (baseBlocked I plan) (skipEnd I plan) := by
    unfold posBlocked
    rw [countLe_append, hord_cnt0, Nat.add_zero]
  have hcnt_fr : OuterPressure.countLe (freeRange I.D (posBlocked I plan)) (skipEnd I plan) =
      skipCnt I := by omega
  have hfr_len : (freeRange I.D (posBlocked I plan)).length = I.D - (I.H + I.pPos) := by
    rw [freeRange_length_eq I.D (posBlocked I plan) hnd_p hbd_p, hlen_p]
  have hpPos_le := I.pPos_le_P
  have hBcap := I.Bcap_le_D ha hP
  have hpref : OuterPressure.countLe (freeRange I.D (posBlocked I plan)) (skipEnd I plan) +
      (I.P - I.pPos) ≤ (freeRange I.D (posBlocked I plan)).length := by
    rw [hcnt_fr, hfr_len]
    unfold skipCnt
    unfold ReducedInput.Bcap at hBcap
    omega
  exact largestFree_ge_after_prefix I.D (posBlocked I plan) (I.P - I.pPos) (skipEnd I plan) hpref

/-! ### Assembling `posStepCols` and `stepColsList` -/

private theorem pathCols_spec (I : ReducedInput) (plan : PathPlan I)
    {l : Nat} (hl : l < (specPaths plan).length) :
    pathCols I plan ((specPaths plan)[l]'hl) = [(I.D + I.U) / 2 + (l + 1)] := by
  have hmem := List.getElem_mem hl
  unfold specPaths at hmem
  have hsp : ((specPaths plan)[l]'hl).isSpecial = true := (List.mem_filter.mp hmem).2
  unfold pathCols
  rw [hsp, indexOf_getElem (specPaths_nodup plan) hl]
  rfl

private theorem pathCols_ord (I : ReducedInput) (plan : PathPlan I)
    {r : Nat} (hr : r < (ordPaths plan).length) :
    pathCols I plan ((ordPaths plan)[r]'hr) =
      (ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr) := by
  have hnot : ((ordPaths plan)[r]'hr).isSpecial = false := by
    have h := (List.mem_filter.mp (List.getElem_mem hr)).2; simpa using h
  unfold pathCols
  rw [hnot, indexOf_getElem (ordPaths_nodup plan) hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.getElem?_eq_getElem (by rw [ordPerPath_length]; exact hr)]
  rfl

private theorem pathCols_length (I : ReducedInput) (plan : PathPlan I)
    {p : GuardPath} (hp : p ∈ plan.paths) :
    (pathCols I plan p).length = p.len := by
  cases hsp : p.isSpecial with
  | true =>
    have hm : p ∈ specPaths plan := List.mem_filter.mpr ⟨hp, hsp⟩
    rcases List.getElem_of_mem hm with ⟨l, hl, rfl⟩
    rw [pathCols_spec I plan hl, plan.special_len_one _ hp hsp]
    rfl
  | false =>
    have hm : p ∈ ordPaths plan := List.mem_filter.mpr ⟨hp, by simp [hsp]⟩
    rcases List.getElem_of_mem hm with ⟨r, hr, rfl⟩
    rw [pathCols_ord I plan hr]
    exact ordPerPath_getElem_length I plan hr

private theorem posStepCols_perm (I : ReducedInput) (plan : PathPlan I) :
    (posStepCols I plan).Perm (specCols I plan ++ ordAllCols I plan) := by
  unfold posStepCols
  have h1 : (plan.paths.map (pathCols I plan)).flatten.Perm
      ((specPaths plan).map (pathCols I plan) ++ (ordPaths plan).map (pathCols I plan)).flatten :=
    perm_flatten_of_perm (((specPaths_append_ordPaths_perm plan).symm).map _ |> fun h => by
      rwa [List.map_append] at h)
  rw [List.flatten_append] at h1
  have hspec_eq : ((specPaths plan).map (pathCols I plan)).flatten = specCols I plan := by
    have hmap : (specPaths plan).map (pathCols I plan) =
        (specCols I plan).map (fun x => [x]) := by
      apply List.ext_getElem
      · simp [specCols]
      · intro l h1 h2
        have hl : l < (specPaths plan).length := by simp at h1; exact h1
        simp only [List.getElem_map, specCols, List.getElem_range]
        exact pathCols_spec I plan hl
    rw [hmap]
    induction (specCols I plan) with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hord_eq : ((ordPaths plan).map (pathCols I plan)).flatten = ordAllCols I plan := by
    have hmap : (ordPaths plan).map (pathCols I plan) = ordPerPath I plan := by
      apply List.ext_getElem
      · simp [ordPerPath_length]
      · intro r h1 h2
        have hr : r < (ordPaths plan).length := by simp at h1; exact h1
        simp only [List.getElem_map]
        exact pathCols_ord I plan hr
    rw [hmap]
    exact (placeManyPaths_flatten _ _ _).symm
  rwa [hspec_eq, hord_eq] at h1

private theorem stepColsList_perm (I : ReducedInput) (plan : PathPlan I) :
    (stepColsList I plan).Perm (specCols I plan ++ ordAllCols I plan ++ zeroCols I plan) := by
  unfold stepColsList
  exact (posStepCols_perm I plan).append_right (zeroCols I plan)

private theorem posStepCols_length (I : ReducedInput) (plan : PathPlan I) :
    (posStepCols I plan).length = I.pPos := by
  rw [(posStepCols_perm I plan).length_eq, List.length_append,
      specCols_length, ordAllCols_length, specPaths_len_add_ord_sum_len]

private theorem stepColsList_length (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (stepColsList I plan).length = I.P := by
  unfold stepColsList
  rw [List.length_append, posStepCols_length, (zeroCols_props I ha plan).1]
  have := I.pPos_le_P
  omega

private theorem stepColsList_props (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (stepColsList I plan).Nodup ∧
    (∀ x ∈ stepColsList I plan, 1 ≤ x ∧ x ≤ I.D) ∧
    (∀ x ∈ stepColsList I plan, x ∉ I.crossCols) ∧
    (∀ x ∈ stepColsList I plan, 3 * I.w + I.g < x) ∧
    (∀ x ∈ stepColsList I plan, ∀ r (hr : r < I.J),
      (freeRange I.D I.crossCols)[r]'(by
        have hfr : (freeRange I.D I.crossCols).length = I.D - I.H := by
          rw [freeRange_length_eq I.D I.crossCols I.crossCols_nodup (by
            intro c hc; rw [I.mem_crossCols_iff] at hc; rcases hc with ⟨j, rfl⟩
            exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩), I.crossCols_length]
        have := I.J_le_Gg ha; have := I.R_eq ha; have := I.R_le_two_a ha; have := I.h4a_le_D
        omega) < x) := by
  have hperm := stepColsList_perm I plan
  have hspec := specCols_all_props I ha plan
  have hord_nd := ordAllCols_nodup_disj I plan
  have hord_bd := ordAllCols_bounds I ha plan
  have hzero := zeroCols_props I ha plan
  have hnd_rhs : (specCols I plan ++ ordAllCols I plan ++ zeroCols I plan).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, hzero.2.1, ?_⟩
    · rw [List.nodup_append]
      refine ⟨specCols_nodup I plan, hord_nd.1, ?_⟩
      intro a ha_s b hb_o heq
      exact hord_nd.2.1 b hb_o (List.mem_append_right _ (heq ▸ ha_s))
    · intro a ha_so b hb_z heq
      have hnot := (hzero.2.2.1 b hb_z).2.2
      unfold posBlocked baseBlocked at hnot
      rcases List.mem_append.mp ha_so with hs | ho
      · exact hnot (List.mem_append_left _ (List.mem_append_right _ (heq ▸ hs)))
      · exact hnot (List.mem_append_right _ (heq ▸ ho))
  have hnd : (stepColsList I plan).Nodup := hperm.nodup_iff.mpr hnd_rhs
  have hbd : ∀ x ∈ stepColsList I plan, 1 ≤ x ∧ x ≤ I.D := by
    intro x hx
    rw [hperm.mem_iff] at hx
    rcases List.mem_append.mp hx with hso | hz
    · rcases List.mem_append.mp hso with hs | ho
      · exact hspec.2.1 x hs
      · exact hord_bd x ho
    · exact ⟨(hzero.2.2.1 x hz).1, (hzero.2.2.1 x hz).2.1⟩
  have hnc : ∀ x ∈ stepColsList I plan, x ∉ I.crossCols := by
    intro x hx
    rw [hperm.mem_iff] at hx
    rcases List.mem_append.mp hx with hso | hz
    · rcases List.mem_append.mp hso with hs | ho
      · exact hspec.2.2 x hs
      · exact fun hc => hord_nd.2.1 x ho (List.mem_append_left _ hc)
    · exact fun hc => (hzero.2.2.1 x hz).2.2 (List.mem_append_left _ (List.mem_append_left _ hc))
  have hgt_J : ∀ x ∈ stepColsList I plan, ∀ r (hr : r < I.J),
      (freeRange I.D I.crossCols)[r]'(by
        have hfr : (freeRange I.D I.crossCols).length = I.D - I.H := by
          rw [freeRange_length_eq I.D I.crossCols I.crossCols_nodup (by
            intro c hc; rw [I.mem_crossCols_iff] at hc; rcases hc with ⟨j, rfl⟩
            exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩), I.crossCols_length]
        have := I.J_le_Gg ha; have := I.R_eq ha; have := I.R_le_two_a ha; have := I.h4a_le_D
        omega) < x := by
    intro x hx r hr
    have hr_len : r < (freeRange I.D I.crossCols).length := by
      have hfr : (freeRange I.D I.crossCols).length = I.D - I.H := by
        rw [freeRange_length_eq I.D I.crossCols I.crossCols_nodup (by
          intro c hc; rw [I.mem_crossCols_iff] at hc; rcases hc with ⟨j, rfl⟩
          exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩), I.crossCols_length]
      have := I.J_le_Gg ha; have := I.R_eq ha; have := I.R_le_two_a ha; have := I.h4a_le_D
      omega
    have hfr_le := freeRange_crossCols_getElem_le I ha hr_len
    have hJGg := I.J_le_Gg ha
    have hR := I.R_eq ha
    have hR2a := I.R_le_two_a ha
    rw [hperm.mem_iff] at hx
    rcases List.mem_append.mp hx with hso | hz
    · rcases List.mem_append.mp hso with hs | ho
      · have h2a := hspec.1 x hs; omega
      · have hne : (ordPaths plan).isEmpty = false := by
          cases h : ordPaths plan with
          | nil =>
            unfold ordAllCols ordRes at ho
            rw [h] at ho; simp [placeManyPaths] at ho
          | cons _ _ => rfl
        have hgt_se := hord_nd.2.2 x ho
        rcases skipEnd_eq_getElem I ha plan hne with ⟨hidx, hse_eq⟩
        have htake := freeRange_baseBlocked_take_J I ha plan
        have hfr_b_len := (ordPaths_nonempty_facts I ha plan hne).2.2.2
        have hget_eq : (freeRange I.D (baseBlocked I plan))[r]'(by unfold skipCnt at hfr_b_len; omega) =
            (freeRange I.D I.crossCols)[r]'hr_len := by
          have h1 : ((freeRange I.D (baseBlocked I plan)).take I.J)[r]'(by
              rw [List.length_take]; unfold skipCnt at hfr_b_len; omega) =
            ((freeRange I.D I.crossCols).take I.J)[r]'(by
              rw [List.length_take]; omega) := by congr 1
          simpa [List.getElem_take] using h1
        have hle_se : (freeRange I.D (baseBlocked I plan))[r]'(by unfold skipCnt at hfr_b_len; omega) ≤
            (freeRange I.D (baseBlocked I plan))[skipCnt I - 1]'hidx := by
          have hle := pairwise_lt_getElem_add_le (freeRange_pairwise_lt I.D (baseBlocked I plan))
            (i := r) (j := skipCnt I - 1) (by unfold skipCnt; omega) hidx
          omega
        omega
    · have hxR := hzero.2.2.2.2 x hz; omega
  have hgt_3wg : ∀ x ∈ stepColsList I plan, 3 * I.w + I.g < x := by
    intro x hx
    have hGH := I.G_add_H_eq ha
    have hJGH := I.J_ge_GH ha
    by_cases h0 : I.G + I.H = 0
    · have := (hbd x hx).1; omega
    · have hr : I.G + I.H - 1 < I.J := by omega
      have hlt := hgt_J x hx (I.G + I.H - 1) hr
      have hr_len : I.G + I.H - 1 < (freeRange I.D I.crossCols).length := by
        have hfr : (freeRange I.D I.crossCols).length = I.D - I.H := by
          rw [freeRange_length_eq I.D I.crossCols I.crossCols_nodup (by
            intro c hc; rw [I.mem_crossCols_iff] at hc; rcases hc with ⟨j, rfl⟩
            exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩), I.crossCols_length]
        have := I.J_le_Gg ha; have := I.R_eq ha; have := I.R_le_two_a ha; have := I.h4a_le_D
        omega
      have hge1 : ∀ y ∈ freeRange I.D I.crossCols, 1 ≤ y :=
        fun y hy => (freeRange_mem_iff I.D I.crossCols y).mp hy |>.1
      have hstrict := strict_getElem_ge (freeRange_pairwise_lt I.D I.crossCols) hge1 hr_len
      omega
  exact ⟨hnd, hbd, hnc, hgt_3wg, hgt_J⟩

/-- Generic indexing into a flattened map over `plan.paths` when each chunk has length `p.len`. -/
private theorem flatten_map_plan_getElem {I : ReducedInput} (plan : PathPlan I)
    (f : GuardPath → List Nat) (hflen : ∀ p ∈ plan.paths, (f p).length = p.len)
    {k : Nat} (hk : k < plan.paths.length) {j : Nat} (hj : j < (plan.paths[k]'hk).len) :
    have hidx : (plan.paths[k]'hk).startPair + j < (plan.paths.map f).flatten.length := by
      have hsum : (plan.paths.map f).flatten.length = I.pPos := by
        rw [List.length_flatten, List.map_map]
        have hcongr : (plan.paths.map (List.length ∘ f)) = plan.paths.map (·.len) :=
          List.map_congr_left (fun q hq => hflen q hq)
        rw [hcongr, plan_paths_sum_len]
      have hend := plan.end_le_pPos (plan.paths[k]'hk) (List.getElem_mem hk)
      omega
    (plan.paths.map f).flatten[(plan.paths[k]'hk).startPair + j]'hidx =
      (f (plan.paths[k]'hk))[j]'(by rw [hflen _ (List.getElem_mem hk)]; exact hj) := by
  intro hidx
  let p := plan.paths[k]'hk
  have hsplit : plan.paths = plan.paths.take k ++ p :: plan.paths.drop (k + 1) := by
    have h1 := (List.take_append_drop k plan.paths).symm
    have h2 : plan.paths.drop k = p :: plan.paths.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [h2] at h1
    exact h1
  have hpre_len : ((plan.paths.take k).map f).flatten.length = p.startPair := by
    rw [List.length_flatten, List.map_map]
    have hcongr : (plan.paths.take k).map (List.length ∘ f) = (plan.paths.take k).map (·.len) :=
      List.map_congr_left (fun q hq => hflen q (List.mem_of_mem_take hq))
    rw [hcongr]
    cases k with
    | zero =>
      simp [p, plan.start_zero hk]
    | succ k' =>
      have hk' : k' < plan.paths.length := by omega
      rw [plan_take_sum_len plan k' hk', plan.contiguous k' hk]
  have hrew : (plan.paths.map f).flatten =
      ((plan.paths.take k).map f).flatten ++ (f p ++ ((plan.paths.drop (k + 1)).map f).flatten) := by
    conv => lhs; rw [hsplit]
    simp [List.map_append, List.flatten_append]
  have hfp_len : (f p).length = p.len := hflen p (List.getElem_mem hk)
  have hplen : p.len = (plan.paths[k]'hk).len := rfl
  have hgoal : (((plan.paths.take k).map f).flatten ++
      (f p ++ ((plan.paths.drop (k + 1)).map f).flatten))[p.startPair + j]'(by rwa [← hrew]) =
      (f p)[j]'(by omega) := by
    rw [List.getElem_append_right (by omega),
        List.getElem_append_left (by omega)]
    congr 1; omega
  simpa only [hrew] using hgoal

private def pairStepFn (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (i : Fin I.P) : Nat :=
  (stepColsList I plan)[i.val]'(by rw [stepColsList_length I ha plan]; exact i.isLt)

private theorem pairStepFn_on_path (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {k : Nat} (hk : k < plan.paths.length) {j : Nat} (hj : j < (plan.paths[k]'hk).len) :
    pairStepFn I ha plan ⟨(plan.paths[k]'hk).startPair + j, by
      have := plan.end_le_pPos (plan.paths[k]'hk) (List.getElem_mem hk); have := I.pPos_le_P; omega⟩ =
      (pathCols I plan (plan.paths[k]'hk))[j]'(by rw [pathCols_length I plan (List.getElem_mem hk)]; exact hj) := by
  have hpos_lt : (plan.paths[k]'hk).startPair + j < (posStepCols I plan).length := by
    rw [posStepCols_length]; have := plan.end_le_pPos (plan.paths[k]'hk) (List.getElem_mem hk); omega
  simp only [pairStepFn, stepColsList]
  rw [List.getElem_append_left hpos_lt]
  exact flatten_map_plan_getElem plan (pathCols I plan)
    (fun q hq => pathCols_length I plan hq) hk hj

private theorem pairStepFn_zero (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {i : Fin I.P} (hi : I.pPos ≤ i.val) :
    pairStepFn I ha plan i =
      (zeroCols I plan)[i.val - I.pPos]'(by rw [(zeroCols_props I ha plan).1]; omega) := by
  simp only [pairStepFn, stepColsList]
  rw [List.getElem_append_right (by rw [posStepCols_length]; exact hi)]
  congr 1
  rw [posStepCols_length]

/-! ## Section 5: Prefix `Z` and its properties -/

private def ZList (I : ReducedInput) (plan : PathPlan I) : List Nat :=
  (freeRange I.D (I.crossCols ++ stepColsList I plan)).take (I.G + I.g)

private theorem fullBlocked_props (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (I.crossCols ++ stepColsList I plan).Nodup ∧
    (∀ x ∈ I.crossCols ++ stepColsList I plan, 1 ≤ x ∧ x ≤ I.D) ∧
    (I.crossCols ++ stepColsList I plan).length = I.H + I.P := by
  have hs := stepColsList_props I ha plan
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨I.crossCols_nodup, hs.1, ?_⟩
    intro a ha_c b hb_s heq
    exact hs.2.2.1 b hb_s (heq ▸ ha_c)
  · intro x hx
    rcases List.mem_append.mp hx with hc | hst
    · rw [I.mem_crossCols_iff] at hc
      rcases hc with ⟨j, rfl⟩
      exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩
    · exact hs.2.1 x hst
  · rw [List.length_append, I.crossCols_length, stepColsList_length I ha plan]

private theorem ZList_length (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (ZList I plan).length = I.G + I.g := by
  rcases fullBlocked_props I ha plan with ⟨hnd, hbd, hlen⟩
  have hfr : (freeRange I.D (I.crossCols ++ stepColsList I plan)).length = I.D - (I.H + I.P) := by
    rw [freeRange_length_eq _ _ hnd hbd, hlen]
  have hR := I.R_eq ha
  have hR2a := I.R_le_two_a ha
  have h4a := I.h4a_le_D
  unfold ZList
  rw [List.length_take, hfr]
  omega

private theorem ZList_pairwise_lt (I : ReducedInput) (plan : PathPlan I) :
    (ZList I plan).Pairwise (· < ·) :=
  (freeRange_pairwise_lt I.D (I.crossCols ++ stepColsList I plan)).take

private theorem ZList_getElem_le_add_HP (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {r : Nat} (hr : r < I.G + I.g) :
    (ZList I plan)[r]'(by rw [ZList_length I ha plan]; exact hr) ≤ (r + 1) + I.H + I.P := by
  rcases fullBlocked_props I ha plan with ⟨hnd, hbd, hlen⟩
  have hr_fr : r < (freeRange I.D (I.crossCols ++ stepColsList I plan)).length := by
    have hfr := freeRange_length_eq I.D (I.crossCols ++ stepColsList I plan) hnd hbd
    have := I.R_eq ha; have := I.R_le_two_a ha; have := I.h4a_le_D; omega
  have heq := freeRange_getElem_le_add_countLe I.D (I.crossCols ++ stepColsList I plan) hnd hbd r hr_fr
  have hle := countLe_le_length (I.crossCols ++ stepColsList I plan)
    ((freeRange I.D (I.crossCols ++ stepColsList I plan))[r]'hr_fr)
  unfold ZList
  rw [List.getElem_take]
  omega

private theorem ZList_le_R (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    ∀ x ∈ ZList I plan, x ≤ I.R := by
  intro x hx
  rcases List.getElem_of_mem hx with ⟨r, hr, rfl⟩
  have hr' : r < I.G + I.g := by rwa [ZList_length I ha plan] at hr
  have hle := ZList_getElem_le_add_HP I ha plan hr'
  have hR := I.R_eq ha
  omega

private theorem ZList_take_J_eq (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (ZList I plan).take I.J = (freeRange I.D I.crossCols).take I.J := by
  unfold ZList
  rw [List.take_take, Nat.min_eq_left (I.J_le_Gg ha)]
  apply freeRange_take_append_eq
  intro x hx y hy
  rcases List.getElem_of_mem hx with ⟨r, hr, rfl⟩
  rw [List.getElem_take]
  have hrJ : r < I.J := by rw [List.length_take] at hr; omega
  exact (stepColsList_props I ha plan).2.2.2.2 y hy r hrJ

private theorem ZList_getElem_eq_cross (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {r : Nat} (hr : r < I.J) :
    have hrZ : r < (ZList I plan).length := by
      rw [ZList_length I ha plan]; have := I.J_le_Gg ha; omega
    have hrC : r < (freeRange I.D I.crossCols).length := by
      have hfr := freeRange_length_eq I.D I.crossCols I.crossCols_nodup (by
        intro c hc; rw [I.mem_crossCols_iff] at hc; rcases hc with ⟨j, rfl⟩
        exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩)
      rw [I.crossCols_length] at hfr
      have := I.J_le_Gg ha; have := I.R_eq ha; have := I.R_le_two_a ha; have := I.h4a_le_D; omega
    (ZList I plan)[r]'hrZ = (freeRange I.D I.crossCols)[r]'hrC := by
  intro hrZ hrC
  have h := congrArg (fun l => l[r]?) (ZList_take_J_eq I ha plan)
  have hr1 : r < ((ZList I plan).take I.J).length := by rw [List.length_take]; omega
  have hr2 : r < ((freeRange I.D I.crossCols).take I.J).length := by rw [List.length_take]; omega
  rw [List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2] at h
  have h' := Option.some.inj h
  simpa [List.getElem_take] using h'

private theorem ZList_getElem_le_add_H (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {r : Nat} (hr : r < I.J) :
    (ZList I plan)[r]'(by rw [ZList_length I ha plan]; have := I.J_le_Gg ha; omega) ≤
      (r + 1) + I.H := by
  rw [ZList_getElem_eq_cross I ha plan hr]
  exact freeRange_crossCols_getElem_le I ha _

private theorem ZList_getElem_lt_stepCols (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {r : Nat} (hr : r < I.J) :
    ∀ c ∈ stepColsList I plan,
      (ZList I plan)[r]'(by rw [ZList_length I ha plan]; have := I.J_le_Gg ha; omega) < c := by
  intro c hc
  rw [ZList_getElem_eq_cross I ha plan hr]
  exact (stepColsList_props I ha plan).2.2.2.2 c hc r hr

private theorem ZList_getElem_eq_succ_of_lt_U (I : ReducedInput) (ha : I.a < 2 * I.t)
    (plan : PathPlan I) {r : Nat} (hr : r < I.U) :
    (ZList I plan)[r]'(by
      rw [ZList_length I ha plan]
      have := I.z_le_g; have := I.J_ge_guL ha; have := I.J_le_Gg ha; unfold ReducedInput.U at hr; omega) =
      r + 1 := by
  have hrJ : r < I.J := by
    have := I.z_le_g; have := I.J_ge_guL ha; unfold ReducedInput.U at hr; omega
  rw [ZList_getElem_eq_cross I ha plan hrJ]
  apply freeRange_getElem_eq_succ_of_lt
  intro x hx
  rw [I.mem_crossCols_iff] at hx
  rcases hx with ⟨j, rfl⟩
  have hgt := I.crossX_gt_U ha j.isLt
  omega

private theorem ZList_getElem_eq_succ_of_lt_GH (I : ReducedInput) (ha : I.a < 2 * I.t)
    (plan : PathPlan I) {r : Nat} (hr : r < I.G + I.H) :
    (ZList I plan)[r]'(by
      rw [ZList_length I ha plan]; have := I.H_le_g ha; omega) = r + 1 := by
  have hrJ : r < I.J := by have := I.J_ge_GH ha; omega
  rw [ZList_getElem_eq_cross I ha plan hrJ]
  apply freeRange_getElem_eq_succ_of_lt
  intro x hx
  rw [I.mem_crossCols_iff] at hx
  rcases hx with ⟨j, rfl⟩
  have hgt := I.crossX_gt_GH ha j.isLt
  omega

private theorem ZList_getElem_ge_succ (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {r : Nat} (hr : r < I.G + I.g) :
    r + 1 ≤ (ZList I plan)[r]'(by rw [ZList_length I ha plan]; exact hr) := by
  have hge1 : ∀ x ∈ ZList I plan, 1 ≤ x := by
    intro x hx
    unfold ZList at hx
    exact (freeRange_mem_iff _ _ x).mp (List.mem_of_mem_take hx) |>.1
  have h := strict_getElem_ge (ZList_pairwise_lt I plan) hge1 (by rw [ZList_length I ha plan]; exact hr)
  omega

/-! ## Section 6: Row-3 initial keys, noncrossing long firsts, key exchange, and row-2 firsts -/

private def guardInitRank (I : ReducedInput) (plan : PathPlan I) (k : Fin I.G) : Nat :=
  if k.val < I.u then k.val
  else if k.val < I.G - I.M then I.g + I.L + k.val
  else if k.val < I.G - I.M + I.L then I.U + promSlot plan (k.val - (I.G - I.M))
  else I.g + k.val

private def longFirstRank (I : ReducedInput) (i : Fin I.g) : Nat :=
  if i.val < I.z then I.u + i.val
  else I.u + I.L + i.val

private theorem guardInitRank_lt (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k : Fin I.G) : guardInitRank I plan k < I.G + I.g := by
  have huGM := I.u_le_G_sub_M ha
  have hMG := I.M_le_G
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  have hzg := I.z_le_g
  unfold guardInitRank
  by_cases h1 : k.val < I.u
  · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : k.val < I.G - I.M
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]
      by_cases h3 : k.val < I.G - I.M + I.L
      · rw [ite_eq_left h3]
        have hps := promSlot_lt plan (g := k.val - (I.G - I.M)) (by omega)
        unfold ReducedInput.U
        omega
      · rw [ite_eq_right h3]; omega

private theorem longFirstRank_lt (I : ReducedInput) (ha : I.a < 2 * I.t) (i : Fin I.g) :
    longFirstRank I i < I.G + I.g := by
  have huGM := I.u_le_G_sub_M ha
  have hMG := I.M_le_G
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  unfold longFirstRank
  split <;> omega

private theorem guardInitRank_inj (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k₁ k₂ : Fin I.G) (heq : guardInitRank I plan k₁ = guardInitRank I plan k₂) :
    k₁ = k₂ := by
  have huGM := I.u_le_G_sub_M ha
  have hMG := I.M_le_G
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  have hzg := I.z_le_g
  unfold guardInitRank at heq
  apply Fin.ext
  by_cases a1 : k₁.val < I.u <;> by_cases b1 : k₂.val < I.u
  · rw [ite_eq_left a1, ite_eq_left b1] at heq; exact heq
  · rw [ite_eq_left a1, ite_eq_right b1] at heq
    split at heq
    · omega
    · split at heq
      · unfold ReducedInput.U at heq; omega
      · omega
  · rw [ite_eq_right a1, ite_eq_left b1] at heq
    split at heq
    · omega
    · split at heq
      · unfold ReducedInput.U at heq; omega
      · omega
  · rw [ite_eq_right a1, ite_eq_right b1] at heq
    by_cases a2 : k₁.val < I.G - I.M <;> by_cases b2 : k₂.val < I.G - I.M
    · rw [ite_eq_left a2, ite_eq_left b2] at heq; omega
    · rw [ite_eq_left a2, ite_eq_right b2] at heq
      by_cases b3 : k₂.val < I.G - I.M + I.L
      · rw [ite_eq_left b3] at heq
        have hps := promSlot_lt plan (g := k₂.val - (I.G - I.M)) (by omega)
        unfold ReducedInput.U at heq; omega
      · rw [ite_eq_right b3] at heq; omega
    · rw [ite_eq_right a2, ite_eq_left b2] at heq
      by_cases a3 : k₁.val < I.G - I.M + I.L
      · rw [ite_eq_left a3] at heq
        have hps := promSlot_lt plan (g := k₁.val - (I.G - I.M)) (by omega)
        unfold ReducedInput.U at heq; omega
      · rw [ite_eq_right a3] at heq; omega
    · rw [ite_eq_right a2, ite_eq_right b2] at heq
      by_cases a3 : k₁.val < I.G - I.M + I.L <;> by_cases b3 : k₂.val < I.G - I.M + I.L
      · rw [ite_eq_left a3, ite_eq_left b3] at heq
        have hps_eq : promSlot plan (k₁.val - (I.G - I.M)) =
            promSlot plan (k₂.val - (I.G - I.M)) := by omega
        have hsub := promSlot_inj plan (by omega) (by omega) hps_eq
        omega
      · rw [ite_eq_left a3, ite_eq_right b3] at heq
        have hps := promSlot_lt plan (g := k₁.val - (I.G - I.M)) (by omega)
        unfold ReducedInput.U at heq; omega
      · rw [ite_eq_right a3, ite_eq_left b3] at heq
        have hps := promSlot_lt plan (g := k₂.val - (I.G - I.M)) (by omega)
        unfold ReducedInput.U at heq; omega
      · rw [ite_eq_right a3, ite_eq_right b3] at heq; omega

private theorem longFirstRank_inj (I : ReducedInput) (i₁ i₂ : Fin I.g)
    (heq : longFirstRank I i₁ = longFirstRank I i₂) : i₁ = i₂ := by
  unfold longFirstRank at heq
  apply Fin.ext
  split at heq <;> split at heq <;> omega

private theorem guardInitRank_ne_longFirstRank (I : ReducedInput) (ha : I.a < 2 * I.t)
    (plan : PathPlan I) (k : Fin I.G) (i : Fin I.g) :
    guardInitRank I plan k ≠ longFirstRank I i := by
  have huGM := I.u_le_G_sub_M ha
  have hMG := I.M_le_G
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  have hzg := I.z_le_g
  unfold guardInitRank longFirstRank
  intro heq
  by_cases h1 : k.val < I.u
  · rw [ite_eq_left h1] at heq; split at heq <;> omega
  · rw [ite_eq_right h1] at heq
    by_cases h2 : k.val < I.G - I.M
    · rw [ite_eq_left h2] at heq; split at heq <;> omega
    · rw [ite_eq_right h2] at heq
      by_cases h3 : k.val < I.G - I.M + I.L
      · rw [ite_eq_left h3] at heq
        have hps := promSlot_lt plan (g := k.val - (I.G - I.M)) (by omega)
        unfold ReducedInput.U at heq
        split at heq <;> omega
      · rw [ite_eq_right h3] at heq; split at heq <;> omega

private def guardInitKeyFn (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k : Fin I.G) : Nat :=
  (ZList I plan)[guardInitRank I plan k]'(by
    rw [ZList_length I ha plan]; exact guardInitRank_lt I ha plan k)

private def longFirstFn (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (i : Fin I.g) : Nat :=
  (ZList I plan)[longFirstRank I i]'(by
    rw [ZList_length I ha plan]; exact longFirstRank_lt I ha i)

private theorem longFirstFn_valid (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (i : Fin I.g) :
    2 * I.D + longFirstFn I ha plan i ≤ I.dAt (I.A + i.val) := by
  have hCH := I.C_add_H_le_t ha
  have hJguL := I.J_ge_guL ha
  unfold longFirstFn longFirstRank
  by_cases hiz : i.val < I.z
  · simp only [hiz, ↓reduceIte]
    have hltU : I.u + i.val < I.U := by unfold ReducedInput.U; omega
    rw [ZList_getElem_eq_succ_of_lt_U I ha plan hltU]
    have hd := I.dAt_ge_of_ge_A i.val (by unfold ReducedInput.g at *; omega)
    omega
  · simp only [hiz, ↓reduceIte]
    have hltJ : I.u + I.L + i.val < I.J := by omega
    have hZ := ZList_getElem_le_add_H I ha plan hltJ
    have hd := I.dAt_ge_of_ge_z i.val (by omega) i.isLt
    omega

/-! ### Path key exchange (`guardFinalKeyFn` and `pairKeyFn`) -/

private def pathSourceKey (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (p : GuardPath) : Nat :=
  if h : I.G - I.M + p.guardIdx < I.G then
    guardInitKeyFn I ha plan ⟨I.G - I.M + p.guardIdx, h⟩
  else 0

private def pathPairKeys (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (p : GuardPath) : List Nat :=
  (pathSourceKey I ha plan p :: pathCols I plan p).take p.len

private theorem pathPairKeys_length (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {p : GuardPath} (hp : p ∈ plan.paths) :
    (pathPairKeys I ha plan p).length = p.len := by
  unfold pathPairKeys
  rw [List.length_take, List.length_cons, pathCols_length I plan hp]
  omega

private def allPairKeys (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) : List Nat :=
  (plan.paths.map (pathPairKeys I ha plan)).flatten ++ zeroCols I plan

private theorem allPairKeys_length (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    (allPairKeys I ha plan).length = I.P := by
  unfold allPairKeys
  rw [List.length_append, List.length_flatten, List.map_map, (zeroCols_props I ha plan).1]
  have hcongr : plan.paths.map (List.length ∘ pathPairKeys I ha plan) =
      plan.paths.map (·.len) :=
    List.map_congr_left (fun q hq => pathPairKeys_length I ha plan hq)
  rw [hcongr, plan_paths_sum_len]
  have := I.pPos_le_P
  omega

private def pairKeyFn (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (i : Fin I.P) : Nat :=
  (allPairKeys I ha plan)[i.val]'(by rw [allPairKeys_length I ha plan]; exact i.isLt)

private def guardFinalKeyFn (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k : Fin I.G) : Nat :=
  if h : I.G - I.M ≤ k.val ∧ k.val - (I.G - I.M) < plan.paths.length then
    let p := plan.paths[k.val - (I.G - I.M)]'h.2
    let cs := pathCols I plan p
    (cs[p.len - 1]?).getD 0
  else
    guardInitKeyFn I ha plan k

private theorem pairKeyFn_on_path_zero (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {k : Nat} (hk : k < plan.paths.length) :
    pairKeyFn I ha plan ⟨(plan.paths[k]'hk).startPair, by
      have := plan.len_pos (plan.paths[k]'hk) (List.getElem_mem hk)
      have := plan.end_le_pPos (plan.paths[k]'hk) (List.getElem_mem hk); have := I.pPos_le_P; omega⟩ =
      guardInitKeyFn I ha plan ⟨I.G - I.M + (plan.paths[k]'hk).guardIdx, by
        have := plan.guardIdx_eq k hk; have := plan.len_le_L
        have : I.L ≤ I.M := Nat.min_le_right I.P I.M; have := I.M_le_G; omega⟩ := by
  have hpos := plan.len_pos (plan.paths[k]'hk) (List.getElem_mem hk)
  have hg : I.G - I.M + (plan.paths[k]'hk).guardIdx < I.G := by
    have := plan.guardIdx_eq k hk; have := plan.len_le_L
    have : I.L ≤ I.M := Nat.min_le_right I.P I.M; have := I.M_le_G; omega
  have hflat_len : (plan.paths.map (pathPairKeys I ha plan)).flatten.length = I.pPos := by
    rw [List.length_flatten, List.map_map]
    have hc : plan.paths.map (List.length ∘ pathPairKeys I ha plan) = plan.paths.map (·.len) :=
      List.map_congr_left (fun q hq => pathPairKeys_length I ha plan hq)
    rw [hc, plan_paths_sum_len]
  have hlt : (plan.paths[k]'hk).startPair < (plan.paths.map (pathPairKeys I ha plan)).flatten.length := by
    rw [hflat_len]; have := plan.end_le_pPos (plan.paths[k]'hk) (List.getElem_mem hk); omega
  simp only [pairKeyFn, allPairKeys]
  rw [List.getElem_append_left hlt]
  have hf := flatten_map_plan_getElem plan (pathPairKeys I ha plan)
    (fun q hq => pathPairKeys_length I ha plan hq) hk (j := 0) hpos
  simp only [Nat.add_zero] at hf
  rw [hf]
  unfold pathPairKeys pathSourceKey
  simp [dite_eq_left hg]

private theorem pairKeyFn_on_path_succ (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {k : Nat} (hk : k < plan.paths.length) {j : Nat} (hj : j + 1 < (plan.paths[k]'hk).len) :
    pairKeyFn I ha plan ⟨(plan.paths[k]'hk).startPair + (j + 1), by
      have := plan.end_le_pPos (plan.paths[k]'hk) (List.getElem_mem hk); have := I.pPos_le_P; omega⟩ =
      (pathCols I plan (plan.paths[k]'hk))[j]'(by rw [pathCols_length I plan (List.getElem_mem hk)]; omega) := by
  have hflat_len : (plan.paths.map (pathPairKeys I ha plan)).flatten.length = I.pPos := by
    rw [List.length_flatten, List.map_map]
    have hc : plan.paths.map (List.length ∘ pathPairKeys I ha plan) = plan.paths.map (·.len) :=
      List.map_congr_left (fun q hq => pathPairKeys_length I ha plan hq)
    rw [hc, plan_paths_sum_len]
  have hlt : (plan.paths[k]'hk).startPair + (j + 1) < (plan.paths.map (pathPairKeys I ha plan)).flatten.length := by
    rw [hflat_len]; have := plan.end_le_pPos (plan.paths[k]'hk) (List.getElem_mem hk); omega
  simp only [pairKeyFn, allPairKeys]
  rw [List.getElem_append_left hlt]
  have hf := flatten_map_plan_getElem plan (pathPairKeys I ha plan)
    (fun q hq => pathPairKeys_length I ha plan hq) hk hj
  rw [hf]
  unfold pathPairKeys
  simp [List.getElem_take]

private theorem pairKeyFn_zero (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {i : Fin I.P} (hi : I.pPos ≤ i.val) :
    pairKeyFn I ha plan i = pairStepFn I ha plan i := by
  have hflat_len : (plan.paths.map (pathPairKeys I ha plan)).flatten.length = I.pPos := by
    rw [List.length_flatten, List.map_map]
    have hc : plan.paths.map (List.length ∘ pathPairKeys I ha plan) = plan.paths.map (·.len) :=
      List.map_congr_left (fun q hq => pathPairKeys_length I ha plan hq)
    rw [hc, plan_paths_sum_len]
  rw [pairStepFn_zero I ha plan hi]
  simp only [pairKeyFn, allPairKeys]
  rw [List.getElem_append_right (by rw [hflat_len]; exact hi)]
  congr 1
  rw [hflat_len]

private theorem guardFinalKeyFn_path (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {k : Fin I.G} (h1 : I.G - I.M ≤ k.val) (h2 : k.val - (I.G - I.M) < plan.paths.length) :
    guardFinalKeyFn I ha plan k =
      (pathCols I plan (plan.paths[k.val - (I.G - I.M)]'h2))[(plan.paths[k.val - (I.G - I.M)]'h2).len - 1]'(by
        have := plan.len_pos _ (List.getElem_mem h2)
        rw [pathCols_length I plan (List.getElem_mem h2)]; omega) := by
  have hpos := plan.len_pos (plan.paths[k.val - (I.G - I.M)]'h2) (List.getElem_mem h2)
  unfold guardFinalKeyFn
  rw [dite_eq_left ⟨h1, h2⟩]
  have hidx : (plan.paths[k.val - (I.G - I.M)]'h2).len - 1 <
      (pathCols I plan (plan.paths[k.val - (I.G - I.M)]'h2)).length := by
    rw [pathCols_length I plan (List.getElem_mem h2)]; omega
  dsimp only
  rw [List.getElem?_eq_getElem hidx]
  rfl

private theorem guardFinalKeyFn_nonpath (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    {k : Fin I.G} (hnot : ¬ (I.G - I.M ≤ k.val ∧ k.val - (I.G - I.M) < plan.paths.length)) :
    guardFinalKeyFn I ha plan k = guardInitKeyFn I ha plan k := by
  unfold guardFinalKeyFn
  rw [dite_eq_right hnot]

/-! ### Key-exchange permutation proof (`finalKeys_perm`) -/

private theorem cyclic_shift_perm (y : Nat) (cs : List Nat) (hne : 0 < cs.length) :
    (cs[cs.length - 1]'(by omega) :: (y :: cs).take cs.length).Perm (y :: cs) := by
  have hdrop : cs = cs.take (cs.length - 1) ++ [cs[cs.length - 1]'(by omega)] := by
    have h1 := List.take_succ_eq_append_getElem (i := cs.length - 1) (l := cs) (by omega)
    have hlen : cs.length - 1 + 1 = cs.length := by omega
    rw [hlen, List.take_length] at h1
    exact h1
  have htk : (y :: cs).take cs.length = y :: cs.take (cs.length - 1) := by
    have heq : cs.length = (cs.length - 1) + 1 := by omega
    conv => lhs; rw [heq]
    rfl
  rw [htk]
  conv => rhs; rw [hdrop]
  have hswap : (cs[cs.length - 1]'(by omega) :: y :: cs.take (cs.length - 1)).Perm
      ((y :: cs.take (cs.length - 1)) ++ [cs[cs.length - 1]'(by omega)]) :=
    List.perm_append_singleton _ _ |>.symm
  simpa [List.cons_append] using hswap

private theorem paths_exchange_perm (src : GuardPath → Nat) (cols : GuardPath → List Nat)
    (ps : List GuardPath) (hpos : ∀ p ∈ ps, 0 < (cols p).length) :
    (ps.map (fun p => ((cols p)[(cols p).length - 1]?).getD 0) ++
      (ps.map (fun p => (src p :: cols p).take (cols p).length)).flatten).Perm
    (ps.map src ++ (ps.map cols).flatten) := by
  induction ps with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
    have hp : 0 < (cols p).length := hpos p (by simp)
    have hps : ∀ q ∈ ps, 0 < (cols q).length := fun q hq => hpos q (by simp [hq])
    have ih' := ih hps
    simp only [List.map_cons, List.flatten_cons]
    have hlast : ((cols p)[(cols p).length - 1]?).getD 0 = (cols p)[(cols p).length - 1]'(by omega) := by
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    rw [hlast]
    let last := (cols p)[(cols p).length - 1]'(by omega)
    let pkeys := (src p :: cols p).take (cols p).length
    have h1 : (last :: ps.map (fun q => ((cols q)[(cols q).length - 1]?).getD 0) ++
        (pkeys ++ (ps.map (fun q => (src q :: cols q).take (cols q).length)).flatten)).Perm
      ((last :: pkeys) ++ (ps.map (fun q => ((cols q)[(cols q).length - 1]?).getD 0) ++
        (ps.map (fun q => (src q :: cols q).take (cols q).length)).flatten)) := by
      simp only [List.cons_append]
      apply List.Perm.cons
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    have h2 : ((last :: pkeys) ++ (ps.map (fun q => ((cols q)[(cols q).length - 1]?).getD 0) ++
        (ps.map (fun q => (src q :: cols q).take (cols q).length)).flatten)).Perm
      ((src p :: cols p) ++ (ps.map src ++ (ps.map cols).flatten)) :=
      (cyclic_shift_perm (src p) (cols p) hp).append ih'
    have h3 : ((src p :: cols p) ++ (ps.map src ++ (ps.map cols).flatten)).Perm
      (src p :: ps.map src ++ (cols p ++ (ps.map cols).flatten)) := by
      simp only [List.cons_append]
      apply List.Perm.cons
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    exact h1.trans (h2.trans h3)

private theorem finalKeys_perm_proof (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    ((List.finRange I.G).map (guardFinalKeyFn I ha plan) ++
      (List.finRange I.P).map (pairKeyFn I ha plan)).Perm
    ((List.finRange I.G).map (guardInitKeyFn I ha plan) ++ stepColsList I plan) := by
  have hMG := I.M_le_G
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  have hlenL := plan.len_le_L
  have hpair_eq : (List.finRange I.P).map (pairKeyFn I ha plan) = allPairKeys I ha plan :=
    map_finRange_eq_of_getElem (allPairKeys I ha plan) (allPairKeys_length I ha plan)
  rw [hpair_eq]
  unfold allPairKeys stepColsList
  rw [← List.append_assoc, ← List.append_assoc]
  apply List.Perm.append_right
  -- Split `finRange I.G` into `pre` (`0 .. G-M-1`), `mid` (`G-M .. G-M+nP-1`), `post` (`G-M+nP .. G-1`).
  let nP := plan.paths.length
  let a := I.G - I.M
  have ha_le : a ≤ a + nP := Nat.le_add_right a nP
  have hanP_le : a + nP ≤ I.G := by dsimp only [a, nP]; omega
  let pre := (List.finRange I.G).take a
  let mid := ((List.finRange I.G).drop a).take nP
  let post := (List.finRange I.G).drop (a + nP)
  have hsplit_G : List.finRange I.G = pre ++ mid ++ post := by
    have h1 := (List.take_append_drop a (List.finRange I.G)).symm
    have h2 := (List.take_append_drop nP ((List.finRange I.G).drop a)).symm
    rw [List.drop_drop] at h2
    rw [h2] at h1
    simpa only [pre, mid, post, List.append_assoc] using h1
  have hpre_eq : pre.map (guardFinalKeyFn I ha plan) = pre.map (guardInitKeyFn I ha plan) := by
    apply List.map_congr_left
    intro k hk
    rcases List.getElem_of_mem hk with ⟨j, hj, rfl⟩
    have hja : j < a := by rw [List.length_take] at hj; omega
    apply guardFinalKeyFn_nonpath
    simp [pre, List.getElem_take]; omega
  have hpost_eq : post.map (guardFinalKeyFn I ha plan) = post.map (guardInitKeyFn I ha plan) := by
    apply List.map_congr_left
    intro k hk
    rcases List.getElem_of_mem hk with ⟨j, hj, rfl⟩
    apply guardFinalKeyFn_nonpath
    simp [post, List.getElem_drop, a, nP]; omega
  have hmid_init : mid.map (guardInitKeyFn I ha plan) =
      plan.paths.map (pathSourceKey I ha plan) := by
    apply List.ext_getElem
    · simp [mid, List.length_take, List.length_drop, a, nP]; omega
    · intro j h1 h2
      have hj : j < plan.paths.length := by simp at h2; exact h2
      have hgi := plan.guardIdx_eq j hj
      have hltG : I.G - I.M + (plan.paths[j]'hj).guardIdx < I.G := by omega
      simp only [List.getElem_map, mid, List.getElem_take, List.getElem_drop, List.getElem_finRange]
      unfold pathSourceKey
      rw [dite_eq_left hltG]
      congr 1; apply Fin.ext; simp only [Fin.val_cast]; dsimp only [a]; omega
  have hmid_final : mid.map (guardFinalKeyFn I ha plan) =
      plan.paths.map (fun p => ((pathCols I plan p)[(pathCols I plan p).length - 1]?).getD 0) := by
    apply List.ext_getElem
    · simp [mid, List.length_take, List.length_drop, a, nP]; omega
    · intro j h1 h2
      have hj : j < plan.paths.length := by simp at h2; exact h2
      have hplen := pathCols_length I plan (List.getElem_mem hj)
      simp only [List.getElem_map, mid, List.getElem_take, List.getElem_drop, List.getElem_finRange]
      have heq_idx : a + j - (I.G - I.M) = j := by dsimp only [a]; omega
      simp only [guardFinalKeyFn, Fin.val_cast, heq_idx, hplen]
      rw [dite_eq_left (by dsimp only [a]; omega)]
  have hpkeys_eq : plan.paths.map (pathPairKeys I ha plan) =
      plan.paths.map (fun p => (pathSourceKey I ha plan p :: pathCols I plan p).take (pathCols I plan p).length) := by
    apply List.map_congr_left
    intro p hp
    unfold pathPairKeys
    rw [pathCols_length I plan hp]
  have hcore : (mid.map (guardFinalKeyFn I ha plan) ++
      (plan.paths.map (pathPairKeys I ha plan)).flatten).Perm
    (mid.map (guardInitKeyFn I ha plan) ++ posStepCols I plan) := by
    rw [hmid_final, hmid_init, hpkeys_eq]
    exact paths_exchange_perm (pathSourceKey I ha plan) (pathCols I plan) plan.paths (fun p hp => by
      rw [pathCols_length I plan hp]; exact plan.len_pos p hp)
  -- Reassemble `pre ++ mid ++ post`
  conv => lhs; rw [hsplit_G]
  conv => rhs; rw [hsplit_G]
  simp only [List.map_append, hpre_eq, hpost_eq]
  -- Move `mid` and `pos` together on both sides
  let P1 := pre.map (guardInitKeyFn I ha plan)
  let P3 := post.map (guardInitKeyFn I ha plan)
  let Mf := mid.map (guardFinalKeyFn I ha plan)
  let Mi := mid.map (guardInitKeyFn I ha plan)
  let Kf := (plan.paths.map (pathPairKeys I ha plan)).flatten
  let Ki := posStepCols I plan
  change (P1 ++ Mf ++ P3 ++ Kf).Perm (P1 ++ Mi ++ P3 ++ Ki)
  have hL : (P1 ++ Mf ++ P3 ++ Kf).Perm ((P1 ++ P3) ++ (Mf ++ Kf)) := by
    rw [List.append_assoc P1 Mf P3, List.append_assoc P1 (Mf ++ P3) Kf,
        List.append_assoc P1 P3 (Mf ++ Kf)]
    apply List.Perm.append_left
    rw [← List.append_assoc P3 Mf Kf]
    exact List.perm_append_comm.append_right Kf
  have hR : ((P1 ++ P3) ++ (Mi ++ Ki)).Perm (P1 ++ Mi ++ P3 ++ Ki) := by
    rw [List.append_assoc P1 Mi P3, List.append_assoc P1 (Mi ++ P3) Ki,
        List.append_assoc P1 P3 (Mi ++ Ki)]
    apply List.Perm.append_left
    rw [← List.append_assoc P3 Mi Ki]
    exact List.perm_append_comm.append_right Ki
  exact hL.trans ((hcore.append_left (P1 ++ P3)).trans hR)

/-! ### Pair eq. (11) verification -/

private theorem pair_eq11_proof (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (i : Fin I.P) :
    pairKeyFn I ha plan i + I.pairA i.val ≤ pairStepFn I ha plan i ∧
    pairStepFn I ha plan i + I.pairB i.val ≤ I.D := by
  have hBA := I.pairA_ge_pairB i.val
  by_cases hi : i.val < I.pPos
  · rcases plan.pair_mem_unique i.val hi with ⟨p, hp_mem, hle_i, hi_lt, _⟩
    rcases List.getElem_of_mem hp_mem with ⟨k, hk, rfl⟩
    obtain ⟨j, hj_eq⟩ : ∃ j, j = i.val - (plan.paths[k]'hk).startPair := ⟨_, rfl⟩
    have hj : j < (plan.paths[k]'hk).len := by omega
    have hi_eq : i = ⟨(plan.paths[k]'hk).startPair + j, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hstep := pairStepFn_on_path I ha plan hk hj
    rw [← hi_eq] at hstep
    cases hsp : (plan.paths[k]'hk).isSpecial with
    | true =>
      have hlen1 := plan.special_len_one _ hp_mem hsp
      have hj0 : j = 0 := by omega
      have hsmem : plan.paths[k]'hk ∈ specPaths plan := List.mem_filter.mpr ⟨hp_mem, hsp⟩
      rcases List.getElem_of_mem hsmem with ⟨l, hl, hleq⟩
      have hkey := pairKeyFn_on_path_zero I ha plan hk
      have hi_eq0 : i = ⟨(plan.paths[k]'hk).startPair, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [← hi_eq0] at hkey
      have hpc : pathCols I plan (plan.paths[k]'hk) = [(I.D + I.U) / 2 + (l + 1)] := by
        rw [← hleq]; exact pathCols_spec I plan hl
      have hstep_val : pairStepFn I ha plan i = (I.D + I.U) / 2 + (l + 1) := by
        rw [hstep]; simp [hpc, hj0]
      have hgi_eq : (plan.paths[k]'hk).guardIdx = k := plan.guardIdx_eq k hk
      have hlenL := plan.len_le_L
      have hMG := I.M_le_G
      have huGM := I.u_le_G_sub_M ha
      have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
      have hslot : promSlot plan (plan.paths[k]'hk).guardIdx = l := by
        rw [← hleq]; exact promSlot_spec plan hl
      have hrank : guardInitRank I plan ⟨I.G - I.M + (plan.paths[k]'hk).guardIdx, by omega⟩ =
          I.U + l := by
        unfold guardInitRank
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hsub : I.G - I.M + (plan.paths[k]'hk).guardIdx - (I.G - I.M) =
            (plan.paths[k]'hk).guardIdx := by omega
        rw [hsub, hslot]
      have hl_lt_L : l < I.L := by
        have := specPaths_len_add_ordPaths_len plan; omega
      have hUl_lt_J : I.U + l < I.J := by
        have := I.z_le_g; have := I.J_ge_guL ha; unfold ReducedInput.U; omega
      have hkey_le : pairKeyFn I ha plan i ≤ I.U + l + 1 + I.H := by
        rw [hkey]
        unfold guardInitKeyFn
        have hZ := ZList_getElem_le_add_H I ha plan hUl_lt_J
        simpa only [hrank] using hZ
      have hsb := specCol_bounds I ha plan hl
      have hstart_eq : ((specPaths plan)[l]'hl).startPair = i.val := by rw [hleq]; omega
      have hP : 0 < I.P := by omega
      have hposA : 0 < I.pairA i.val := (I.pairA_pos_iff i.val i.isLt).mpr hi
      have h7 := I.margin_eq7_pair ha hP i.isLt hposA
      rw [hstep_val]
      rw [hstart_eq] at hsb
      exact ⟨by omega, by omega⟩
    | false =>
      have homem : plan.paths[k]'hk ∈ ordPaths plan := List.mem_filter.mpr ⟨hp_mem, by simp [hsp]⟩
      rcases List.getElem_of_mem homem with ⟨r, hr, hreq⟩
      have hpc : pathCols I plan (plan.paths[k]'hk) =
          (ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr) := by
        rw [← hreq]; exact pathCols_ord I plan hr
      have hne : (ordPaths plan).isEmpty = false := by
        cases h : ordPaths plan with
        | nil => simp [h] at hr
        | cons _ _ => rfl
      have hupper_A : pairStepFn I ha plan i + I.pairA i.val ≤ I.D := by
        have hbd := ordPerPath_mem_add_pairA_le_D I ha plan hr (j := j) (by rw [hreq]; exact hj)
        dsimp only at hbd
        have hst_eq : ((ordPaths plan)[r]'hr).startPair + j = i.val := by rw [hreq]; omega
        rw [hst_eq] at hbd
        have hstep_eq : pairStepFn I ha plan i =
            ((ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr))[j]'(by
              rw [ordPerPath_getElem_length I plan hr, hreq]; exact hj) := by
          rw [hstep]; simp [hpc]
        rw [hstep_eq]; exact hbd
      have hdisps_step := placeManyPaths_step_ge (baseBlocked I plan) (skipEnd I plan)
        ((ordPaths plan).map (pathDisps I)) r (by simp; exact hr)
      cases j with
      | zero =>
        have hi_eq0 : i = ⟨(plan.paths[k]'hk).startPair, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hkey := pairKeyFn_on_path_zero I ha plan hk
        rw [← hi_eq0] at hkey
        have hgi_eq : (plan.paths[k]'hk).guardIdx = k := plan.guardIdx_eq k hk
        have hlenL := plan.len_le_L
        have hMG := I.M_le_G
        have huGM := I.u_le_G_sub_M ha
        have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
        have hslot : promSlot plan (plan.paths[k]'hk).guardIdx = (specPaths plan).length + r := by
          rw [← hreq]; exact promSlot_ord plan hr
        have hrank : guardInitRank I plan ⟨I.G - I.M + (plan.paths[k]'hk).guardIdx, by omega⟩ =
            I.U + ((specPaths plan).length + r) := by
          unfold guardInitRank
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have hsub : I.G - I.M + (plan.paths[k]'hk).guardIdx - (I.G - I.M) =
              (plan.paths[k]'hk).guardIdx := by omega
          rw [hsub, hslot]
        have hrank_lt_J : I.U + ((specPaths plan).length + r) < I.J := by
          have := specPaths_len_add_ordPaths_len plan
          have := I.z_le_g; have := I.J_ge_guL ha; unfold ReducedInput.U; omega
        have hkey_le_se : pairKeyFn I ha plan i ≤ skipEnd I plan := by
          rcases skipEnd_eq_getElem I ha plan hne with ⟨hse_idx, hse_eq⟩
          rw [hkey, hse_eq]
          unfold guardInitKeyFn
          have hZ_eq := ZList_getElem_eq_cross I ha plan hrank_lt_J
          have htake := freeRange_baseBlocked_take_J I ha plan
          have hfr_b_len := (ordPaths_nonempty_facts I ha plan hne).2.2.2
          have hfb_eq : (freeRange I.D (baseBlocked I plan))[I.U + ((specPaths plan).length + r)]'(by
              unfold skipCnt at hfr_b_len; omega) =
            (freeRange I.D I.crossCols)[I.U + ((specPaths plan).length + r)]'(by
              have hfr := freeRange_length_eq I.D I.crossCols I.crossCols_nodup (by
                intro c hc; rw [I.mem_crossCols_iff] at hc; rcases hc with ⟨j, rfl⟩
                exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩)
              rw [I.crossCols_length] at hfr
              have := I.J_le_Gg ha; have := I.R_eq ha; have := I.R_le_two_a ha; have := I.h4a_le_D; omega) := by
            have h1 := congrArg (fun l => l[I.U + ((specPaths plan).length + r)]?) htake
            have hr1 : I.U + ((specPaths plan).length + r) <
                ((freeRange I.D (baseBlocked I plan)).take I.J).length := by
              rw [List.length_take]; unfold skipCnt at hfr_b_len; omega
            have hr2 : I.U + ((specPaths plan).length + r) <
                ((freeRange I.D I.crossCols).take I.J).length := by
              rw [List.length_take]
              have hfr := freeRange_length_eq I.D I.crossCols I.crossCols_nodup (by
                intro c hc; rw [I.mem_crossCols_iff] at hc; rcases hc with ⟨j, rfl⟩
                exact ⟨I.crossX_pos, I.crossX_le_D ha j.isLt⟩)
              rw [I.crossCols_length] at hfr
              have := I.J_le_Gg ha; have := I.R_eq ha; have := I.R_le_two_a ha; have := I.h4a_le_D; omega
            rw [List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2] at h1
            simpa [List.getElem_take] using Option.some.inj h1
          have hmono := pairwise_lt_getElem_add_le (freeRange_pairwise_lt I.D (baseBlocked I plan))
            (i := I.U + ((specPaths plan).length + r)) (j := skipCnt I - 1)
            (by unfold skipCnt; omega) hse_idx
          have hZ_fb : (ZList I plan)[guardInitRank I plan ⟨I.G - I.M + (plan.paths[k]'hk).guardIdx, by omega⟩]'(by
              rw [ZList_length I ha plan]; exact guardInitRank_lt I ha plan _) =
            (freeRange I.D (baseBlocked I plan))[I.U + ((specPaths plan).length + r)]'(by
              unfold skipCnt at hfr_b_len; omega) := by
            simp only [hrank, hZ_eq, hfb_eq]
          omega
        have h0_len : 0 < (((ordPaths plan).map (pathDisps I))[r]'(by simp; exact hr)).length := by
          simp [pathDisps_length, hreq]; exact hj
        have hstep_ge := hdisps_step.1 h0_len
        simp only [List.getElem_map, pathDisps_getElem, Nat.add_zero] at hstep_ge
        have hst_eq : ((ordPaths plan)[r]'hr).startPair = i.val := by rw [hreq]; omega
        rw [hst_eq] at hstep_ge
        have hstep_eq : pairStepFn I ha plan i =
            ((ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr))[0]'(by
              rw [ordPerPath_getElem_length I plan hr, hreq]; exact hj) := by
          rw [hstep]; simp [hpc]
        rw [hstep_eq] at hupper_A ⊢
        dsimp only [ordPerPath, ordRes] at hupper_A ⊢
        exact ⟨by omega, by omega⟩
      | succ j' =>
        have hkey := pairKeyFn_on_path_succ I ha plan hk hj
        rw [← hi_eq] at hkey
        have hlt_len : j' + 1 < (((ordPaths plan).map (pathDisps I))[r]'(by simp; exact hr)).length := by
          simp [pathDisps_length, hreq]; exact hj
        have hstep_ge := hdisps_step.2 j' hlt_len
        simp only [List.getElem_map, pathDisps_getElem] at hstep_ge
        have hst_eq : ((ordPaths plan)[r]'hr).startPair + (j' + 1) = i.val := by rw [hreq]; omega
        rw [hst_eq] at hstep_ge
        have hkey_eq : pairKeyFn I ha plan i =
            ((ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr))[j']'(by
              rw [ordPerPath_getElem_length I plan hr, hreq]; omega) := by
          rw [hkey]; simp [hpc]
        have hstep_eq : pairStepFn I ha plan i =
            ((ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr))[j' + 1]'(by
              rw [ordPerPath_getElem_length I plan hr, hreq]; exact hj) := by
          rw [hstep]; simp [hpc]
        rw [hkey_eq, hstep_eq]
        exact ⟨hstep_ge, by omega⟩
  · have hA0 : I.pairA i.val = 0 := by
      by_cases hpos : 0 < I.pairA i.val
      · have := (I.pairA_pos_iff i.val i.isLt).mp hpos; omega
      · omega
    have hB0 : I.pairB i.val = 0 := by omega
    have hkey := pairKeyFn_zero I ha plan (i := i) (by omega)
    have hstep_D : pairStepFn I ha plan i ≤ I.D := by
      have hmem : pairStepFn I ha plan i ∈ stepColsList I plan := List.getElem_mem _
      exact ((stepColsList_props I ha plan).2.1 _ hmem).2
    rw [hkey, hA0, hB0]
    exact ⟨by omega, by omega⟩

/-! ### Row-2 guard firsts and row-3 guard waits -/

private def guardFirstRank (I : ReducedInput) (plan : PathPlan I) (k : Fin I.G) : Nat :=
  if k.val < I.u then k.val
  else if k.val < I.G - I.M then k.val + I.guardSigma
  else if k.val < I.G - I.M + I.L then (I.G + I.g - I.M) + promSlot plan (k.val - (I.G - I.M))
  else (I.G + I.g - I.M) + (k.val - (I.G - I.M))

private theorem guardFirstRank_lt (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k : Fin I.G) : guardFirstRank I plan k < I.G + I.g := by
  have hMG := I.M_le_G
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  have hsig := guardSigma_le_g I ha
  unfold guardFirstRank
  by_cases h1 : k.val < I.u
  · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : k.val < I.G - I.M
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]
      by_cases h3 : k.val < I.G - I.M + I.L
      · rw [ite_eq_left h3]
        have hps := promSlot_lt plan (g := k.val - (I.G - I.M)) (by omega)
        omega
      · rw [ite_eq_right h3]; omega

private theorem guardFirstRank_inj (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k₁ k₂ : Fin I.G) (heq : guardFirstRank I plan k₁ = guardFirstRank I plan k₂) :
    k₁ = k₂ := by
  have huGM := I.u_le_G_sub_M ha
  have hMG := I.M_le_G
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  have hsig := guardSigma_le_g I ha
  unfold guardFirstRank at heq
  apply Fin.ext
  by_cases a1 : k₁.val < I.u <;> by_cases b1 : k₂.val < I.u
  · rw [ite_eq_left a1, ite_eq_left b1] at heq; exact heq
  · rw [ite_eq_left a1, ite_eq_right b1] at heq
    split at heq
    · omega
    · split at heq <;> omega
  · rw [ite_eq_right a1, ite_eq_left b1] at heq
    split at heq
    · omega
    · split at heq <;> omega
  · rw [ite_eq_right a1, ite_eq_right b1] at heq
    by_cases a2 : k₁.val < I.G - I.M <;> by_cases b2 : k₂.val < I.G - I.M
    · rw [ite_eq_left a2, ite_eq_left b2] at heq; omega
    · rw [ite_eq_left a2, ite_eq_right b2] at heq
      split at heq <;> omega
    · rw [ite_eq_right a2, ite_eq_left b2] at heq
      split at heq <;> omega
    · rw [ite_eq_right a2, ite_eq_right b2] at heq
      by_cases a3 : k₁.val < I.G - I.M + I.L <;> by_cases b3 : k₂.val < I.G - I.M + I.L
      · rw [ite_eq_left a3, ite_eq_left b3] at heq
        have hps_eq : promSlot plan (k₁.val - (I.G - I.M)) =
            promSlot plan (k₂.val - (I.G - I.M)) := by omega
        have hsub := promSlot_inj plan (by omega) (by omega) hps_eq
        omega
      · rw [ite_eq_left a3, ite_eq_right b3] at heq
        have hps := promSlot_lt plan (g := k₁.val - (I.G - I.M)) (by omega)
        omega
      · rw [ite_eq_right a3, ite_eq_left b3] at heq
        have hps := promSlot_lt plan (g := k₂.val - (I.G - I.M)) (by omega)
        omega
      · rw [ite_eq_right a3, ite_eq_right b3] at heq; omega

private def guardFirstFn (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k : Fin I.G) : Nat :=
  (ZList I plan)[guardFirstRank I plan k]'(by
    rw [ZList_length I ha plan]; exact guardFirstRank_lt I ha plan k)

private theorem guardFirstFn_valid (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k : Fin I.G) :
    1 ≤ guardFirstFn I ha plan k ∧ I.D + guardFirstFn I ha plan k ≤ I.dAt k.val := by
  have hDs := D_add_sAt_le_dAt I ha k.isLt
  have hge1 : 1 ≤ guardFirstFn I ha plan k := by
    have hmem : guardFirstFn I ha plan k ∈ ZList I plan := List.getElem_mem _
    unfold ZList at hmem
    exact (freeRange_mem_iff _ _ _).mp (List.mem_of_mem_take hmem) |>.1
  refine ⟨hge1, ?_⟩
  by_cases h1 : k.val < I.u
  · have hrank : guardFirstRank I plan k = k.val := by unfold guardFirstRank; rw [ite_eq_left h1]
    have hltGH : k.val < I.G + I.H := by omega
    have hval : guardFirstFn I ha plan k = k.val + 1 := by
      unfold guardFirstFn
      have hZ := ZList_getElem_eq_succ_of_lt_GH I ha plan hltGH
      simpa only [hrank] using hZ
    have hsuf := succ_le_sAt_of_lt_G I ha k.isLt
    omega
  · by_cases h2 : k.val < I.G - I.M
    · have hrank : guardFirstRank I plan k = k.val + I.guardSigma := by
        unfold guardFirstRank; rw [ite_eq_right h1, ite_eq_left h2]
      have hltGH : k.val + I.guardSigma < I.G + I.H := by
        have := G_sub_M_add_guardSigma_le_GH I; omega
      have hval : guardFirstFn I ha plan k = (k.val + 1) + I.guardSigma := by
        unfold guardFirstFn
        have hZ := ZList_getElem_eq_succ_of_lt_GH I ha plan hltGH
        have : (ZList I plan)[guardFirstRank I plan k]'(by
            rw [ZList_length I ha plan]; exact guardFirstRank_lt I ha plan k) =
            k.val + I.guardSigma + 1 := by simpa only [hrank] using hZ
        omega
      have hmax := unavail_guardFirst_le_max I ha h2
      have hsuf := succ_le_sAt_of_lt_G I ha k.isLt
      have ha_le := a_le_sAt_of_ge_u I ha (by omega) k.isLt
      omega
    · have hmem : guardFirstFn I ha plan k ∈ ZList I plan := List.getElem_mem _
      have hleR := ZList_le_R I ha plan _ hmem
      have hR2a := I.R_le_two_a ha
      have h4a := I.h4a_le_D
      have havail : I.D ≤ 2 * I.sAt k.val := (I.avail_guard_iff k.val k.isLt).mpr (by omega)
      omega

private theorem guardRow3_valid_proof (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k : Fin I.G) :
    guardFinalKeyFn I ha plan k ≤ guardFirstFn I ha plan k + I.sAt k.val := by
  have huGM := I.u_le_G_sub_M ha
  have hMG := I.M_le_G
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  by_cases h1 : k.val < I.u
  · have hnon : ¬ (I.G - I.M ≤ k.val ∧ k.val - (I.G - I.M) < plan.paths.length) := by omega
    rw [guardFinalKeyFn_nonpath I ha plan hnon]
    have hri : guardInitRank I plan k = k.val := by unfold guardInitRank; rw [ite_eq_left h1]
    have hrf : guardFirstRank I plan k = k.val := by unfold guardFirstRank; rw [ite_eq_left h1]
    have heq : guardInitKeyFn I ha plan k = guardFirstFn I ha plan k := by
      unfold guardInitKeyFn guardFirstFn; simp only [hri, hrf]
    omega
  · by_cases h2 : k.val < I.G - I.M
    · have hnon : ¬ (I.G - I.M ≤ k.val ∧ k.val - (I.G - I.M) < plan.paths.length) := by omega
      rw [guardFinalKeyFn_nonpath I ha plan hnon]
      have hrf : guardFirstRank I plan k = k.val + I.guardSigma := by
        unfold guardFirstRank; rw [ite_eq_right h1, ite_eq_left h2]
      have hltGH : k.val + I.guardSigma < I.G + I.H := by
        have := G_sub_M_add_guardSigma_le_GH I; omega
      have hf_val : guardFirstFn I ha plan k = (k.val + 1) + I.guardSigma := by
        unfold guardFirstFn
        have hZ := ZList_getElem_eq_succ_of_lt_GH I ha plan hltGH
        have : (ZList I plan)[guardFirstRank I plan k]'(by
            rw [ZList_length I ha plan]; exact guardFirstRank_lt I ha plan k) =
            k.val + I.guardSigma + 1 := by simpa only [hrf] using hZ
        omega
      have hri : guardInitRank I plan k = I.g + I.L + k.val := by
        unfold guardInitRank; rw [ite_eq_right h1, ite_eq_left h2]
      have ha_le := a_le_sAt_of_ge_u I ha (by omega) k.isLt
      have hdiff := unavail_row3_diff_le_a I ha
      cases hins : I.isInsertion with
      | false =>
        have hJ_eq : I.J = I.G + I.g := by unfold ReducedInput.J; rw [hins]; rfl
        have hltJ : I.g + I.L + k.val < I.J := by omega
        have hZ := ZList_getElem_le_add_H I ha plan hltJ
        have hinit_le : guardInitKeyFn I ha plan k ≤ (I.g + I.L + k.val + 1) + I.H := by
          unfold guardInitKeyFn; simpa only [hri] using hZ
        rw [hins] at hdiff
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdiff
        omega
      | true =>
        have hltGg : I.g + I.L + k.val < I.G + I.g := by omega
        have hZ := ZList_getElem_le_add_HP I ha plan hltGg
        have hinit_le : guardInitKeyFn I ha plan k ≤ (I.g + I.L + k.val + 1) + I.H + I.P := by
          unfold guardInitKeyFn; simpa only [hri] using hZ
        rw [hins] at hdiff
        simp only [↓reduceIte] at hdiff
        omega
    · have havail : I.D ≤ 2 * I.sAt k.val := (I.avail_guard_iff k.val k.isLt).mpr (by omega)
      have h4a := I.h4a_le_D
      by_cases hpath : k.val - (I.G - I.M) < plan.paths.length
      · have hfin := guardFinalKeyFn_path I ha plan (by omega) hpath
        let p := plan.paths[k.val - (I.G - I.M)]'hpath
        have hp_mem : p ∈ plan.paths := List.getElem_mem hpath
        have hgi_eq : p.guardIdx = k.val - (I.G - I.M) := plan.guardIdx_eq _ hpath
        cases hsp : p.isSpecial with
        | true =>
          have hlen1 := plan.special_len_one p hp_mem hsp
          have hsmem : p ∈ specPaths plan := List.mem_filter.mpr ⟨hp_mem, hsp⟩
          rcases List.getElem_of_mem hsmem with ⟨l, hl, hleq⟩
          have hpc : pathCols I plan p = [(I.D + I.U) / 2 + (l + 1)] := by
            rw [← hleq]; exact pathCols_spec I plan hl
          have hfin_val : guardFinalKeyFn I ha plan k = (I.D + I.U) / 2 + (l + 1) := by
            dsimp only [p] at hpc hlen1
            rw [hfin]; simp [hpc, hlen1]
          have hlenL := plan.len_le_L
          have hslot : promSlot plan (k.val - (I.G - I.M)) = l := by
            rw [← hgi_eq, ← hleq]; exact promSlot_spec plan hl
          have hrf : guardFirstRank I plan k = (I.G + I.g - I.M) + l := by
            unfold guardFirstRank
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega), hslot]
          have hge := ZList_getElem_ge_succ I ha plan (guardFirstRank_lt I ha plan k)
          have hf_ge : guardFirstRank I plan k + 1 ≤ guardFirstFn I ha plan k := hge
          have hzg := I.z_le_g
          have hU_le : I.U ≤ I.G + I.g - I.M := by unfold ReducedInput.U; omega
          rw [hfin_val]
          rw [hrf] at hf_ge
          omega
        | false =>
          have homem : p ∈ ordPaths plan := List.mem_filter.mpr ⟨hp_mem, by simp [hsp]⟩
          rcases List.getElem_of_mem homem with ⟨r, hr, hreq⟩
          have hpc : pathCols I plan p =
              (ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr) := by
            rw [← hreq]; exact pathCols_ord I plan hr
          have hcmem : guardFinalKeyFn I ha plan k ∈
              (ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr) := by
            rw [hfin, ← hpc]
            exact List.getElem_mem _
          have hle := ordPerPath_mem_le_sAt I ha plan hr _ hcmem
          have hk_eq : I.G - I.M + ((ordPaths plan)[r]'hr).guardIdx = k.val := by
            rw [hreq, hgi_eq]; omega
          rw [hk_eq] at hle
          omega
      · rw [guardFinalKeyFn_nonpath I ha plan (by omega)]
        have hmem : guardInitKeyFn I ha plan k ∈ ZList I plan := List.getElem_mem _
        have hleR := ZList_le_R I ha plan _ hmem
        have hR2a := I.R_le_two_a ha
        omega

/-! ## Section 7: Key-rank bounds (`urgent_finalKey`, `guard_tail_bound`, `pair_tail_bound`) -/

private theorem initAndSteps_props (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I) :
    let initKeys := (List.finRange I.G).map (guardInitKeyFn I ha plan)
    let longKeys := (List.finRange I.g).map (longFirstFn I ha plan)
    let initAndSteps := initKeys ++ stepColsList I plan
    initAndSteps.Nodup ∧
    (∀ x ∈ initAndSteps, 1 ≤ x) ∧
    initAndSteps.length = I.m ∧
    longKeys.Nodup ∧
    (∀ x ∈ longKeys, 1 ≤ x) ∧
    (∀ x ∈ initAndSteps, x ∉ longKeys) := by
  intro initKeys longKeys initAndSteps
  have hZpw := ZList_pairwise_lt I plan
  have hgi_inj : ∀ k₁ k₂, guardInitKeyFn I ha plan k₁ = guardInitKeyFn I ha plan k₂ → k₁ = k₂ := by
    intro k₁ k₂ heq
    exact guardInitRank_inj I ha plan k₁ k₂ (pairwise_lt_inj hZpw _ _ heq)
  have hlf_inj : ∀ i₁ i₂, longFirstFn I ha plan i₁ = longFirstFn I ha plan i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    exact longFirstRank_inj I i₁ i₂ (pairwise_lt_inj hZpw _ _ heq)
  have hnd_init : initKeys.Nodup := nodup_map_finRange hgi_inj
  have hnd_long : longKeys.Nodup := nodup_map_finRange hlf_inj
  have hst := stepColsList_props I ha plan
  have hZ_disj_step : ∀ x ∈ ZList I plan, x ∉ stepColsList I plan := by
    intro x hx hxs
    unfold ZList at hx
    have hf := (freeRange_mem_iff I.D (I.crossCols ++ stepColsList I plan) x).mp (List.mem_of_mem_take hx)
    exact hf.2.2 (List.mem_append_right _ hxs)
  have hZ_pos : ∀ x ∈ ZList I plan, 1 ≤ x := by
    intro x hx
    unfold ZList at hx
    exact (freeRange_mem_iff _ _ x).mp (List.mem_of_mem_take hx) |>.1
  have hnd_is : initAndSteps.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_init, hst.1, ?_⟩
    intro a ha_i b hb_s heq
    rw [List.mem_map] at ha_i
    rcases ha_i with ⟨k, _, rfl⟩
    exact hZ_disj_step _ (List.getElem_mem _) (heq ▸ hb_s)
  have hpos_is : ∀ x ∈ initAndSteps, 1 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hi | hs
    · rw [List.mem_map] at hi; rcases hi with ⟨k, _, rfl⟩; exact hZ_pos _ (List.getElem_mem _)
    · exact (hst.2.1 x hs).1
  have hlen_is : initAndSteps.length = I.m := by
    have hPm := I.P_le_m ha
    dsimp only [initAndSteps, initKeys]
    rw [List.length_append, List.length_map, List.length_finRange, stepColsList_length I ha plan]
    unfold ReducedInput.G; omega
  have hpos_long : ∀ x ∈ longKeys, 1 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact hZ_pos _ (List.getElem_mem _)
  have hdisj : ∀ x ∈ initAndSteps, x ∉ longKeys := by
    intro x hx hxl
    rw [List.mem_map] at hxl
    rcases hxl with ⟨i, _, rfl⟩
    rcases List.mem_append.mp hx with hi | hs
    · rw [List.mem_map] at hi
      rcases hi with ⟨k, _, hkeq⟩
      exact guardInitRank_ne_longFirstRank I ha plan k i (pairwise_lt_inj hZpw _ _ hkeq)
    · exact hZ_disj_step _ (List.getElem_mem _) hs
  exact ⟨hnd_is, hpos_is, hlen_is, hnd_long, hpos_long, hdisj⟩

private theorem urgent_finalKey_proof (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k : Fin I.G) (hu : k.val < I.u) :
    guardFinalKeyFn I ha plan k = k.val + 1 := by
  have huGM := I.u_le_G_sub_M ha
  rw [guardFinalKeyFn_nonpath I ha plan (by omega)]
  have hri : guardInitRank I plan k = k.val := by unfold guardInitRank; rw [ite_eq_left hu]
  have hltGH : k.val < I.G + I.H := by omega
  unfold guardInitKeyFn
  have hZ := ZList_getElem_eq_succ_of_lt_GH I ha plan hltGH
  simpa only [hri] using hZ

private theorem guard_tail_bound_proof (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (k : Fin I.G) (hku : I.u ≤ k.val) :
    I.q + I.H +
      OuterPressure.countLe
        ((List.finRange I.G).map (guardFinalKeyFn I ha plan) ++
          (List.finRange I.P).map (pairKeyFn I ha plan))
        (guardFinalKeyFn I ha plan k) ≤
    I.sAt k.val + guardFinalKeyFn I ha plan k := by
  have hperm := finalKeys_perm_proof I ha plan
  rw [countLe_perm hperm]
  rcases initAndSteps_props I ha plan with ⟨hnd_is, hpos_is, _, hnd_long, hpos_long, hdisj⟩
  have hq_le := q_le_sAt_of_lt_G I ha k.isLt
  have hcnt_le_y := countLe_le_self_of_pos_nodup hnd_is hpos_is (guardFinalKeyFn I ha plan k)
  by_cases hH0 : I.H = 0
  · omega
  · have hH : 0 < I.H := by omega
    have hHg := I.H_le_g ha
    by_cases hunavail : k.val < I.G - I.M
    · rw [guardFinalKeyFn_nonpath I ha plan (by omega)]
      have hri : guardInitRank I plan k = I.g + I.L + k.val := by
        unfold guardInitRank; rw [ite_eq_right (by omega), ite_eq_left hunavail]
      have hall_le : ∀ x ∈ (List.finRange I.g).map (longFirstFn I ha plan),
          x ≤ guardInitKeyFn I ha plan k := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨i, _, rfl⟩
        have hlt_rk : longFirstRank I i < guardInitRank I plan k := by
          rw [hri]; unfold longFirstRank; split <;> omega
        exact Nat.le_of_lt (pairwise_lt_getElem (ZList_pairwise_lt I plan) _ _ hlt_rk)
      have hlong_cnt : OuterPressure.countLe ((List.finRange I.g).map (longFirstFn I ha plan))
          (guardInitKeyFn I ha plan k) = I.g := by
        rw [countLe_eq_length_of_all_le hall_le, List.length_map, List.length_finRange]
      have hsum := countLe_add_of_disjoint_sub hnd_is hnd_long hdisj hpos_is hpos_long
        (guardInitKeyFn I ha plan k)
      rw [hlong_cnt] at hsum
      omega
    · by_cases hP : 0 < I.P
      · have havail : I.D ≤ 2 * I.sAt k.val := (I.avail_guard_iff k.val k.isLt).mpr (by omega)
        have h4q := I.four_q_le_D_of_P_pos ha hP
        have hP2H := I.P_add_two_H_le_a_of_P_pos ha hP hH
        have h4a := I.h4a_le_D
        omega
      · have hP0 : I.P = 0 := by omega
        have hL0 : I.L = 0 := by unfold ReducedInput.L; omega
        have hplen0 : plan.paths.length = 0 := by have := plan.len_le_L; omega
        rw [guardFinalKeyFn_nonpath I ha plan (by omega)]
        have hri : guardInitRank I plan k = I.g + k.val := by
          unfold guardInitRank
          rw [ite_eq_right (by omega), ite_eq_right hunavail, ite_eq_right (by omega)]
        have hall_le : ∀ x ∈ (List.finRange I.g).map (longFirstFn I ha plan),
            x ≤ guardInitKeyFn I ha plan k := by
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨i, _, rfl⟩
          have hlt_rk : longFirstRank I i < guardInitRank I plan k := by
            rw [hri]; unfold longFirstRank; split <;> omega
          exact Nat.le_of_lt (pairwise_lt_getElem (ZList_pairwise_lt I plan) _ _ hlt_rk)
        have hlong_cnt : OuterPressure.countLe ((List.finRange I.g).map (longFirstFn I ha plan))
            (guardInitKeyFn I ha plan k) = I.g := by
          rw [countLe_eq_length_of_all_le hall_le, List.length_map, List.length_finRange]
        have hsum := countLe_add_of_disjoint_sub hnd_is hnd_long hdisj hpos_is hpos_long
          (guardInitKeyFn I ha plan k)
        rw [hlong_cnt] at hsum
        omega

private theorem pair_tail_bound_zero (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (i : Fin I.P) (hi : I.pPos ≤ i.val) :
    I.q + I.H +
      OuterPressure.countLe
        ((List.finRange I.G).map (guardInitKeyFn I ha plan) ++ stepColsList I plan)
        (pairKeyFn I ha plan i) + I.pairB i.val ≤
    pairStepFn I ha plan i := by
  have hP : 0 < I.P := by omega
  have hA0 : I.pairA i.val = 0 := by
    by_cases hpos : 0 < I.pairA i.val
    · have := (I.pairA_pos_iff i.val i.isLt).mp hpos; omega
    · omega
  have hB0 : I.pairB i.val = 0 := by have := I.pairA_ge_pairB i.val; omega
  have hcnt_m : OuterPressure.countLe
      ((List.finRange I.G).map (guardInitKeyFn I ha plan) ++ stepColsList I plan)
      (pairKeyFn I ha plan i) ≤ I.m := by
    have hlen := (initAndSteps_props I ha plan).2.2.1
    have hc := countLe_le_length
      ((List.finRange I.G).map (guardInitKeyFn I ha plan) ++ stepColsList I plan)
      (pairKeyFn I ha plan i)
    omega
  have hz_mem : pairStepFn I ha plan i ∈ zeroCols I plan := by
    rw [pairStepFn_zero I ha plan hi]; exact List.getElem_mem _
  have hgt_HP := (zeroCols_props I ha plan).2.2.2.1 _ hz_mem
  have hgt_R : I.D - I.R < pairStepFn I ha plan i := by
    have hR := I.R_eq ha; omega
  have hHm := H_add_m_eq_a_add_w I
  have h4q := I.four_q_le_D_of_P_pos ha hP
  have h4a := I.h4a_le_D
  have hPa := I.P_le_a ha
  have hw_le : I.w ≤ I.a := by unfold ReducedInput.w; omega
  have hR_def : I.R = 2 * I.a - I.w - I.P := rfl
  omega

private theorem pair_tail_bound_spec (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (i : Fin I.P) {k : Nat} (hk : k < plan.paths.length)
    (hsp : (plan.paths[k]'hk).isSpecial = true)
    (hst : (plan.paths[k]'hk).startPair = i.val) :
    I.q + I.H +
      OuterPressure.countLe
        ((List.finRange I.G).map (guardInitKeyFn I ha plan) ++ stepColsList I plan)
        (pairKeyFn I ha plan i) + I.pairB i.val ≤
    pairStepFn I ha plan i := by
  have hp_mem : plan.paths[k]'hk ∈ plan.paths := List.getElem_mem hk
  have hlen1 := plan.special_len_one _ hp_mem hsp
  have hsmem : plan.paths[k]'hk ∈ specPaths plan := List.mem_filter.mpr ⟨hp_mem, hsp⟩
  rcases List.getElem_of_mem hsmem with ⟨l, hl, hleq⟩
  have hi_eq0 : i = ⟨(plan.paths[k]'hk).startPair, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hstep := pairStepFn_on_path I ha plan hk (j := 0) (by omega)
  have hkey := pairKeyFn_on_path_zero I ha plan hk
  simp only [Nat.add_zero] at hstep
  rw [← hi_eq0] at hstep hkey
  have hpc : pathCols I plan (plan.paths[k]'hk) = [(I.D + I.U) / 2 + (l + 1)] := by
    rw [← hleq]; exact pathCols_spec I plan hl
  have hstep_val : pairStepFn I ha plan i = (I.D + I.U) / 2 + (l + 1) := by
    rw [hstep]; simp [hpc]
  have hgi_eq := plan.guardIdx_eq k hk
  have hlenL := plan.len_le_L
  have hMG := I.M_le_G
  have huGM := I.u_le_G_sub_M ha
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  have hzg := I.z_le_g
  have hslot : promSlot plan (plan.paths[k]'hk).guardIdx = l := by
    rw [← hleq]; exact promSlot_spec plan hl
  have hrank : guardInitRank I plan ⟨I.G - I.M + (plan.paths[k]'hk).guardIdx, by omega⟩ =
      I.U + l := by
    unfold guardInitRank
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have hsub : I.G - I.M + (plan.paths[k]'hk).guardIdx - (I.G - I.M) =
        (plan.paths[k]'hk).guardIdx := by omega
    rw [hsub, hslot]
  have hl_lt_L : l < I.L := by have := specPaths_len_add_ordPaths_len plan; omega
  have hUl_lt_J : I.U + l < I.J := by have := I.J_ge_guL ha; unfold ReducedInput.U; omega
  have hy_eq : pairKeyFn I ha plan i = (ZList I plan)[I.U + l]'(by
      rw [ZList_length I ha plan]; have := I.J_le_Gg ha; omega) := by
    rw [hkey]; unfold guardInitKeyFn; simp only [hrank]
  have hstep_cnt0 : OuterPressure.countLe (stepColsList I plan) (pairKeyFn I ha plan i) = 0 := by
    rw [hy_eq]
    exact countLe_eq_zero_of_all_gt (ZList_getElem_lt_stepCols I ha plan hUl_lt_J)
  -- Bound `countLe initKeys y ≤ u + (l + 1)` via subset of `Z[0..u-1] ++ Z[U..U+l]`.
  have hZpw := ZList_pairwise_lt I plan
  have hnd_init : ((List.finRange I.G).map (guardInitKeyFn I ha plan)).Nodup :=
    nodup_map_finRange (fun k₁ k₂ h => guardInitRank_inj I ha plan k₁ k₂ (pairwise_lt_inj hZpw _ _ h))
  let allowedRanks := List.range I.u ++ (List.range (l + 1)).map (· + I.U)
  let allowedVals := allowedRanks.map (fun r => (ZList I plan)[r]?.getD 0)
  have hinit_cnt : OuterPressure.countLe ((List.finRange I.G).map (guardInitKeyFn I ha plan))
      (pairKeyFn I ha plan i) ≤ I.u + (l + 1) := by
    have hlen_av : allowedVals.length = I.u + (l + 1) := by
      simp [allowedVals, allowedRanks]
    rw [← hlen_av]
    apply countLe_le_length_of_filter_subset hnd_init
    intro x hx hle
    rw [List.mem_map] at hx
    rcases hx with ⟨g, _, rfl⟩
    rw [hy_eq] at hle
    have hrk_le : guardInitRank I plan g ≤ I.U + l := by
      by_cases hgt : I.U + l < guardInitRank I plan g
      · have hlt := pairwise_lt_getElem hZpw
          (by rw [ZList_length I ha plan]; have := I.J_le_Gg ha; omega)
          (by rw [ZList_length I ha plan]; exact guardInitRank_lt I ha plan g) hgt
        unfold guardInitKeyFn at hle
        omega
      · omega
    have hrk_mem : guardInitRank I plan g ∈ allowedRanks := by
      unfold guardInitRank at hrk_le ⊢
      by_cases g1 : g.val < I.u
      · rw [ite_eq_left g1]
        exact List.mem_append_left _ (List.mem_range.mpr g1)
      · rw [ite_eq_right g1] at hrk_le ⊢
        by_cases g2 : g.val < I.G - I.M
        · rw [ite_eq_left g2] at hrk_le; unfold ReducedInput.U at hrk_le; omega
        · rw [ite_eq_right g2] at hrk_le ⊢
          by_cases g3 : g.val < I.G - I.M + I.L
          · rw [ite_eq_left g3] at hrk_le ⊢
            apply List.mem_append_right
            rw [List.mem_map]
            refine ⟨promSlot plan (g.val - (I.G - I.M)), List.mem_range.mpr (by omega), by omega⟩
          · rw [ite_eq_right g3] at hrk_le; unfold ReducedInput.U at hrk_le; omega
    apply List.mem_map.mpr
    refine ⟨guardInitRank I plan g, hrk_mem, ?_⟩
    have hrk_lt : guardInitRank I plan g < (ZList I plan).length := by
      rw [ZList_length I ha plan]; exact guardInitRank_lt I ha plan g
    rw [List.getElem?_eq_getElem hrk_lt]
    rfl
  have hP : 0 < I.P := by omega
  have hi_pPos : i.val < I.pPos := by have := plan.end_le_pPos _ hp_mem; omega
  have hposA : 0 < I.pairA i.val := (I.pairA_pos_iff i.val i.isLt).mpr hi_pPos
  have h7 := I.margin_eq7_pair ha hP i.isLt hposA
  have hBA := I.pairA_ge_pairB i.val
  have huU : I.u ≤ I.U := by unfold ReducedInput.U; omega
  rw [countLe_append, hstep_cnt0, Nat.add_zero, hstep_val]
  omega

private theorem pair_tail_bound_ord (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (i : Fin I.P) {k : Nat} (hk : k < plan.paths.length)
    (hnot : (plan.paths[k]'hk).isSpecial = false)
    (hle_i : (plan.paths[k]'hk).startPair ≤ i.val)
    (hi_lt : i.val < (plan.paths[k]'hk).startPair + (plan.paths[k]'hk).len) :
    I.q + I.H +
      OuterPressure.countLe
        ((List.finRange I.G).map (guardInitKeyFn I ha plan) ++ stepColsList I plan)
        (pairKeyFn I ha plan i) + I.pairB i.val ≤
    pairStepFn I ha plan i := by
  have hp_mem : plan.paths[k]'hk ∈ plan.paths := List.getElem_mem hk
  have homem : plan.paths[k]'hk ∈ ordPaths plan := List.mem_filter.mpr ⟨hp_mem, by simp [hnot]⟩
  rcases List.getElem_of_mem homem with ⟨r, hr, hreq⟩
  have hne : (ordPaths plan).isEmpty = false := by
    cases h : ordPaths plan with
    | nil => simp [h] at hr
    | cons _ _ => rfl
  have hpc : pathCols I plan (plan.paths[k]'hk) =
      (ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr) := by
    rw [← hreq]; exact pathCols_ord I plan hr
  obtain ⟨j, hj_eq⟩ : ∃ j, j = i.val - (plan.paths[k]'hk).startPair := ⟨_, rfl⟩
  have hj : j < (plan.paths[k]'hk).len := by omega
  have hi_eq : i = ⟨(plan.paths[k]'hk).startPair + j, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hstep := pairStepFn_on_path I ha plan hk hj
  rw [← hi_eq] at hstep
  have hstep_eq : pairStepFn I ha plan i =
      ((ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr))[j]'(by
        rw [ordPerPath_getElem_length I plan hr, hreq]; exact hj) := by
    rw [hstep]; simp [hpc]
  have hdisps_step := placeManyPaths_step_ge (baseBlocked I plan) (skipEnd I plan)
    ((ordPaths plan).map (pathDisps I)) r (by simp; exact hr)
  have hBA := I.pairA_ge_pairB i.val
  rcases initAndSteps_props I ha plan with ⟨hnd_is, hpos_is, hlen_is, _, _, _⟩
  cases hins : I.isInsertion with
  | true =>
    have hm_le_J : I.m ≤ I.J := by
      unfold ReducedInput.J; rw [hins]; exact Nat.le_max_right _ _
    have hcnt_m : OuterPressure.countLe
        ((List.finRange I.G).map (guardInitKeyFn I ha plan) ++ stepColsList I plan)
        (pairKeyFn I ha plan i) ≤ I.m := by
      have hc := countLe_le_length
        ((List.finRange I.G).map (guardInitKeyFn I ha plan) ++ stepColsList I plan)
        (pairKeyFn I ha plan i)
      omega
    have hse_ge : skipCnt I ≤ skipEnd I plan := by
      have h := (skipEnd_props I ha plan hne).1; omega
    have hstep_ge_se : skipEnd I plan + I.pairA i.val ≤ pairStepFn I ha plan i := by
      cases j with
      | zero =>
        have h0 := hdisps_step.1 (by simp [pathDisps_length, hreq]; exact hj)
        simp only [List.getElem_map, pathDisps_getElem, Nat.add_zero] at h0
        have hst_eq : ((ordPaths plan)[r]'hr).startPair = i.val := by rw [hreq]; omega
        rw [hst_eq] at h0
        rw [hstep_eq]; exact h0
      | succ j' =>
        have hs := hdisps_step.2 j' (by simp [pathDisps_length, hreq]; exact hj)
        simp only [List.getElem_map, pathDisps_getElem] at hs
        have hst_eq : ((ordPaths plan)[r]'hr).startPair + (j' + 1) = i.val := by rw [hreq]; omega
        rw [hst_eq] at hs
        have hprev_mem : ((ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr))[j']'(by
            rw [ordPerPath_getElem_length I plan hr, hreq]; omega) ∈ ordAllCols I plan :=
          placeManyPaths_mem_allCols _ _ _ r (by rw [placeManyPaths_perPath_length, List.length_map]; exact hr) _ (List.getElem_mem _)
        have hprev_gt := (ordAllCols_nodup_disj I plan).2.2 _ hprev_mem
        rw [hstep_eq]
        dsimp only [ordPerPath, ordRes] at hprev_gt ⊢
        omega
    unfold skipCnt at hse_ge
    omega
  | false =>
    have hJ_eq : I.J = I.G + I.g := by unfold ReducedInput.J; rw [hins]; rfl
    have hZ_eq_fb : ZList I plan = (freeRange I.D (baseBlocked I plan)).take I.J := by
      have h1 := ZList_take_J_eq I ha plan
      have h2 := freeRange_baseBlocked_take_J I ha plan
      have htk : (ZList I plan).take I.J = ZList I plan := by
        rw [List.take_of_length_le (by rw [ZList_length I ha plan, hJ_eq]; exact Nat.le_refl _)]
      rw [htk] at h1
      exact h1.trans h2.symm
    rcases skipEnd_eq_getElem I ha plan hne with ⟨hse_idx, hse_eq⟩
    have hfr_b_len := (ordPaths_nonempty_facts I ha plan hne).2.2.2
    cases j with
    | zero =>
      have hi_eq0 : i = ⟨(plan.paths[k]'hk).startPair, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hkey := pairKeyFn_on_path_zero I ha plan hk
      rw [← hi_eq0] at hkey
      have hy_mem_Z : pairKeyFn I ha plan i ∈ ZList I plan := by
        rw [hkey]; exact List.getElem_mem _
      rw [hZ_eq_fb] at hy_mem_Z
      rcases List.getElem_of_mem hy_mem_Z with ⟨idx, hidx, hy_get⟩
      have hidx_J : idx < I.J := by rw [List.length_take] at hidx; omega
      have hy_fb : pairKeyFn I ha plan i =
          (freeRange I.D (baseBlocked I plan))[idx]'(by unfold skipCnt at hfr_b_len; omega) := by
        rw [← hy_get, List.getElem_take]
      have hadd_le := pairwise_lt_getElem_add_le (freeRange_pairwise_lt I.D (baseBlocked I plan))
        (i := idx) (j := skipCnt I - 1) (by unfold skipCnt; omega) hse_idx
      have hy_add_le_se : pairKeyFn I ha plan i + (I.q + I.H) ≤ skipEnd I plan := by
        rw [hy_fb, hse_eq]; unfold skipCnt at hadd_le ⊢; omega
      have h0 := hdisps_step.1 (by simp [pathDisps_length, hreq]; exact hj)
      simp only [List.getElem_map, pathDisps_getElem, Nat.add_zero] at h0
      have hst_eq : ((ordPaths plan)[r]'hr).startPair = i.val := by rw [hreq]; omega
      rw [hst_eq] at h0
      have hcnt_y := countLe_le_self_of_pos_nodup hnd_is hpos_is (pairKeyFn I ha plan i)
      rw [hstep_eq]
      dsimp only [ordPerPath, ordRes]
      omega
    | succ j' =>
      have hkey := pairKeyFn_on_path_succ I ha plan hk hj
      rw [← hi_eq] at hkey
      have hkey_eq : pairKeyFn I ha plan i =
          ((ordPerPath I plan)[r]'(by rw [ordPerPath_length]; exact hr))[j']'(by
            rw [ordPerPath_getElem_length I plan hr, hreq]; omega) := by
        rw [hkey]; simp [hpc]
      have hy_mem_ord : pairKeyFn I ha plan i ∈ ordAllCols I plan := by
        rw [hkey_eq]
        exact placeManyPaths_mem_allCols _ _ _ r (by rw [placeManyPaths_perPath_length, List.length_map]; exact hr) _ (List.getElem_mem _)
      have hy_gt_se : skipEnd I plan < pairKeyFn I ha plan i :=
        (ordAllCols_nodup_disj I plan).2.2 _ hy_mem_ord
      have hstep_ge : pairKeyFn I ha plan i + I.pairA i.val ≤ pairStepFn I ha plan i := by
        have hs := hdisps_step.2 j' (by simp [pathDisps_length, hreq]; exact hj)
        simp only [List.getElem_map, pathDisps_getElem] at hs
        have hst_eq : ((ordPaths plan)[r]'hr).startPair + (j' + 1) = i.val := by rw [hreq]; omega
        rw [hst_eq] at hs
        rw [hkey_eq, hstep_eq]; exact hs
      -- Build the `q + H` skipped free columns between `Z` and `skipEnd`
      let skipped := ((freeRange I.D (baseBlocked I plan)).drop I.J).take (I.q + I.H)
      have hsk_len : skipped.length = I.q + I.H := by
        dsimp only [skipped]
        rw [List.length_take, List.length_drop]
        unfold skipCnt at hfr_b_len; omega
      have hsk_nd : skipped.Nodup :=
        pairwise_lt_nodup (freeRange_pairwise_lt I.D (baseBlocked I plan)).drop.take
      have hsk_elem : ∀ x ∈ skipped, ∃ t, ∃ ht : t < I.q + I.H,
          x = (freeRange I.D (baseBlocked I plan))[I.J + t]'(by unfold skipCnt at hfr_b_len; omega) := by
        intro x hx
        rcases List.getElem_of_mem hx with ⟨t, ht, rfl⟩
        have ht' : t < I.q + I.H := by rw [hsk_len] at ht; exact ht
        refine ⟨t, ht', ?_⟩
        dsimp only [skipped]
        rw [List.getElem_take, List.getElem_drop]
      have hsk_pos : ∀ x ∈ skipped, 1 ≤ x := by
        intro x hx
        rcases hsk_elem x hx with ⟨t, _, rfl⟩
        exact (freeRange_mem_iff _ _ _).mp (List.getElem_mem _) |>.1
      have hsk_le_se : ∀ x ∈ skipped, x ≤ skipEnd I plan := by
        intro x hx
        rcases hsk_elem x hx with ⟨t, ht, rfl⟩
        rw [hse_eq]
        have hmono := pairwise_lt_getElem_add_le (freeRange_pairwise_lt I.D (baseBlocked I plan))
          (i := I.J + t) (j := skipCnt I - 1) (by unfold skipCnt; omega) hse_idx
        omega
      have hsk_disj : ∀ x ∈ (List.finRange I.G).map (guardInitKeyFn I ha plan) ++ stepColsList I plan,
          x ∉ skipped := by
        intro x hx hx_sk
        rcases hsk_elem x hx_sk with ⟨t, ht, hx_get⟩
        have hx_le := hsk_le_se x hx_sk
        rcases List.mem_append.mp hx with hi_m | hs_m
        · rw [List.mem_map] at hi_m
          rcases hi_m with ⟨g, _, rfl⟩
          have hgZ : guardInitKeyFn I ha plan g ∈ ZList I plan := List.getElem_mem _
          rw [hZ_eq_fb] at hgZ
          rcases List.getElem_of_mem hgZ with ⟨idx, hidx, hget_g⟩
          have hidx_J : idx < I.J := by rw [List.length_take] at hidx; omega
          have hlt := pairwise_lt_getElem (freeRange_pairwise_lt I.D (baseBlocked I plan))
            (i := idx) (j := I.J + t) (by unfold skipCnt at hfr_b_len; omega)
            (by unfold skipCnt at hfr_b_len; omega) (by omega)
          rw [List.getElem_take] at hget_g
          omega
        · rw [(stepColsList_perm I plan).mem_iff] at hs_m
          rcases List.mem_append.mp hs_m with hso | hz
          · rcases List.mem_append.mp hso with hsp_m | hord_m
            · have hmem_fr : x ∈ freeRange I.D (baseBlocked I plan) := by
                rw [hx_get]; exact List.getElem_mem _
              have hnot_b := (freeRange_mem_iff _ _ x).mp hmem_fr |>.2.2
              exact hnot_b (List.mem_append_right _ hsp_m)
            · have hgt := (ordAllCols_nodup_disj I plan).2.2 x hord_m; omega
          · have hgt := zeroCols_gt_skipEnd I ha plan hne x hz; omega
      have hsk_cnt : OuterPressure.countLe skipped (pairKeyFn I ha plan i) = I.q + I.H := by
        rw [countLe_eq_length_of_all_le (fun x hx => by have := hsk_le_se x hx; omega), hsk_len]
      have hsum := countLe_add_of_disjoint_sub hnd_is hsk_nd hsk_disj hpos_is hsk_pos
        (pairKeyFn I ha plan i)
      rw [hsk_cnt] at hsum
      omega

private theorem pair_tail_bound_proof (I : ReducedInput) (ha : I.a < 2 * I.t) (plan : PathPlan I)
    (i : Fin I.P) :
    I.q + I.H +
      OuterPressure.countLe
        ((List.finRange I.G).map (guardFinalKeyFn I ha plan) ++
          (List.finRange I.P).map (pairKeyFn I ha plan))
        (pairKeyFn I ha plan i) + I.pairB i.val ≤
    pairStepFn I ha plan i := by
  rw [countLe_perm (finalKeys_perm_proof I ha plan)]
  by_cases hi : i.val < I.pPos
  · rcases plan.pair_mem_unique i.val hi with ⟨p, hp_mem, hle_i, hi_lt, _⟩
    rcases List.getElem_of_mem hp_mem with ⟨k, hk, rfl⟩
    cases hsp : (plan.paths[k]'hk).isSpecial with
    | true =>
      have hlen1 := plan.special_len_one _ hp_mem hsp
      exact pair_tail_bound_spec I ha plan i hk hsp (by omega)
    | false =>
      exact pair_tail_bound_ord I ha plan i hk hsp hle_i hi_lt
  · exact pair_tail_bound_zero I ha plan i (by omega)

/-! ## Section 8: Main theorem -/

/-- Every `ReducedInput` with `a < 2t` admits a complete `StepLayout`. -/
theorem ReducedInput.exists_stepLayout (I : ReducedInput) (ha : I.a < 2 * I.t) :
    Nonempty (StepLayout I) := by
  rcases I.exists_pathPlan ha with ⟨plan⟩
  have hZpw := ZList_pairwise_lt I plan
  have hst := stepColsList_props I ha plan
  refine ⟨{
    stepCols := stepColsList I plan
    Z := ZList I plan
    guardFirst := guardFirstFn I ha plan
    guardInitKey := guardInitKeyFn I ha plan
    guardFinalKey := guardFinalKeyFn I ha plan
    pairStep := pairStepFn I ha plan
    pairKey := pairKeyFn I ha plan
    longFirst := longFirstFn I ha plan
    stepCols_eq := (map_finRange_eq_of_getElem (stepColsList I plan) (stepColsList_length I ha plan)).symm
    stepCols_nodup := hst.1
    stepCols_bounds := hst.2.1
    stepCols_disj_cross := hst.2.2.1
    stepCols_gt_3wg := hst.2.2.2.1
    Z_eq := rfl
    Z_length := ZList_length I ha plan
    Z_le_R := ZList_le_R I ha plan
    guardFirst_inj := fun k₁ k₂ h => guardFirstRank_inj I ha plan k₁ k₂ (pairwise_lt_inj hZpw _ _ h)
    guardFirst_mem_Z := fun k => List.getElem_mem _
    guardFirst_valid := guardFirstFn_valid I ha plan
    guardRow3_valid := guardRow3_valid_proof I ha plan
    guardInitKey_inj := fun k₁ k₂ h => guardInitRank_inj I ha plan k₁ k₂ (pairwise_lt_inj hZpw _ _ h)
    longFirst_inj := fun i₁ i₂ h => longFirstRank_inj I i₁ i₂ (pairwise_lt_inj hZpw _ _ h)
    guardInitKey_mem_Z := fun k => List.getElem_mem _
    longFirst_mem_Z := fun i => List.getElem_mem _
    guardInitKey_disj_longFirst := fun k i h =>
      guardInitRank_ne_longFirstRank I ha plan k i (pairwise_lt_inj hZpw _ _ h)
    finalKeys_perm := finalKeys_perm_proof I ha plan
    pair_eq11 := pair_eq11_proof I ha plan
    longFirst_valid := longFirstFn_valid I ha plan
    urgent_finalKey := urgent_finalKey_proof I ha plan
    guard_tail_bound := guard_tail_bound_proof I ha plan
    pair_tail_bound := pair_tail_bound_proof I ha plan
  }⟩

end Pinwheel.ThreeVisits.ShiftedGuards
