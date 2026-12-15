import Pinwheel.ThreeVisits.OuterPressure.OrdinaryOffsets

namespace Pinwheel.ThreeVisits.OuterPressure

namespace CoreInput

/-!
# Ordinary-case offset lists and rank-dominance (`outer_pressure.md`, Section 7)

Defines:
- `ordIsCross x`: `x` is a crossing offset `crossX (j + 1)` (`0 ≤ j < h`).
- `ordIsPair x`: `x` is a paired offset `pairX i` (`0 ≤ i < p`).
- `ordFreeLow`: unused offsets in `[g + u + 1, 2g + 3e]` (excluding crossings) for nonurgent lows.
- `ordUsed1`, `ordUsed2`: occupancy predicates on `[1, D]` for Rows 1 and 2 before rank-filling.
- `ordUnused1`, `ordUnused2`: sorted unused offsets of Rows 1 and 2, with equal length
  `D - a - (e + g)` and rank dominance `ordUnused2[k] ≤ ordUnused1[k]`.
-/

section OrdinaryLists

variable (I : CoreInput)

/-- List of crossing offsets `[crossX 1, ..., crossX h]`. -/
def crossList : List Nat :=
  (List.finRange I.h).map (fun j => I.crossX (j.val + 1))

/-- List of paired offsets `[pairX 0, ..., pairX (p - 1)]`. -/
def pairList : List Nat :=
  (List.finRange I.p).map (fun i => I.pairX i.val)

def ordIsCross (x : Nat) : Bool :=
  (List.finRange I.h).any (fun j => decide (I.crossX (j.val + 1) = x))

def ordIsPair (x : Nat) : Bool :=
  (List.finRange I.p).any (fun i => decide (I.pairX i.val = x))

theorem ordIsCross_eq_true {x : Nat} :
    I.ordIsCross x = true ↔ ∃ j : Fin I.h, I.crossX (j.val + 1) = x := by
  unfold ordIsCross
  simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]

theorem ordIsPair_eq_true {x : Nat} :
    I.ordIsPair x = true ↔ ∃ i : Fin I.p, I.pairX i.val = x := by
  unfold ordIsPair
  simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]

theorem crossX_inj {j1 j2 : Nat} (h : I.crossX j1 = I.crossX j2) : j1 = j2 := by
  by_cases hlt : j1 < j2
  · have := I.crossX_strict_mono hlt; omega
  · by_cases hgt : j2 < j1
    · have := I.crossX_strict_mono hgt; omega
    · omega

theorem pairX_inj (ht : 0 < I.t) (hl : I.l = 0) {i1 i2 : Nat}
    (h1 : i1 < I.p) (h2 : i2 < I.p) (heq : I.pairX i1 = I.pairX i2) : i1 = i2 := by
  by_cases hlt : i1 < i2
  · have := I.pairX_strict_mono ht hl hlt h2; omega
  · by_cases hgt : i2 < i1
    · have := I.pairX_strict_mono ht hl hgt h1; omega
    · omega

/-- Unused offsets in `[g + u + 1, 2g + 3e]` (excluding crossing offsets) for nonurgent lows. -/
def ordFreeLow : List Nat :=
  (rangeClosed (I.g + I.u + 1) (2 * I.g + 3 * I.e)).filter (fun x => !I.ordIsCross x)

/-- Exact list of `lowCnt - u` offsets assigned to nonurgent low tasks. -/
def ordLowOffsets : List Nat :=
  I.ordFreeLow.take (I.lowCnt - I.u)

theorem ordFreeLow_pairwise_lt : I.ordFreeLow.Pairwise (· < ·) :=
  filter_pairwise_lt (rangeClosed_pairwise_lt _ _) _

theorem ordLowOffsets_pairwise_lt : I.ordLowOffsets.Pairwise (· < ·) :=
  I.ordFreeLow_pairwise_lt.sublist (List.take_sublist _ _)

/-- Helper: filtering a `Nodup` list by membership in a list of length `k` keeps at most `k` elements. -/
private theorem filter_length_le_of_inj {l : List Nat} (hnd : l.Nodup) {k : Nat}
    (f : Fin k → Nat) (p : Nat → Bool)
    (hp : ∀ x ∈ l, p x = true → ∃ j : Fin k, f j = x) :
    (l.filter p).length ≤ k := by
  -- Map each `x ∈ l.filter p` to some `j : Fin k` with `f j = x`; this map is injective on `l.filter p`,
  -- so `(l.filter p).length ≤ (List.finRange k).length = k`.
  have hsub : ∀ x ∈ l.filter p, x ∈ (List.finRange k).map f := by
    intro x hx
    rw [List.mem_filter] at hx
    rcases hp x hx.1 hx.2 with ⟨j, rfl⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hnd_f : (l.filter p).Nodup := hnd.filter p
  -- Induction on `L = l.filter p` with `hnd_f` and `hsub`: `L.length ≤ M.length` when `L ⊆ M` and `L.Nodup`.
  suffices ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length by
    have hle := this (l.filter p) ((List.finRange k).map f) hnd_f hsub
    simpa using hle
  intro A
  induction A with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro B hndA hAB
    cases hndA with
    | cons ha hnd_as =>
      have haB : a ∈ B := hAB a (by simp)
      have hasB : ∀ x ∈ as, x ∈ B.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => ha x hx h.symm
        exact (List.mem_erase_of_ne hne).mpr (hAB x (by simp [hx]))
      have hlen := ih (B.erase a) hnd_as hasB
      have her : (B.erase a).length + 1 = B.length := by
        rw [List.length_erase_of_mem haB]
        have hpos : 0 < B.length := List.length_pos_of_mem haB
        omega
      simp only [List.length_cons]; omega

theorem ordFreeLow_length_ge (ht : 0 < I.t) (hl : I.l = 0) :
    I.lowCnt - I.u ≤ I.ordFreeLow.length := by
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hord := I.ordinary_counts hl
  unfold ordFreeLow
  have hbad : ((rangeClosed (I.g + I.u + 1) (2 * I.g + 3 * I.e)).filter
      (fun x => !(!I.ordIsCross x))).length ≤ I.h := by
    have hnd : (rangeClosed (I.g + I.u + 1) (2 * I.g + 3 * I.e)).Nodup :=
      (rangeClosed_pairwise_lt _ _).imp Nat.ne_of_lt
    apply filter_length_le_of_inj hnd (fun j : Fin I.h => I.crossX (j.val + 1))
    intro x _ hx
    simp only [Bool.not_not] at hx
    exact I.ordIsCross_eq_true.mp hx
  have hge := filter_length_ge_sub _ _ I.h hbad
  rw [rangeClosed_length] at hge
  unfold lowCnt m at ⊢; omega

theorem ordLowOffsets_length (ht : 0 < I.t) (hl : I.l = 0) :
    I.ordLowOffsets.length = I.lowCnt - I.u := by
  unfold ordLowOffsets
  rw [List.length_take]
  exact Nat.min_eq_left (I.ordFreeLow_length_ge ht hl)

theorem ordLowOffsets_props (ht : 0 < I.t) (hl : I.l = 0)
    {k : Nat} (hk : k < I.lowCnt - I.u) :
    let x := I.ordLowOffsets[k]'(by rw [I.ordLowOffsets_length ht hl]; exact hk)
    I.g + I.u + 1 + k ≤ x ∧ x ≤ 2 * I.a ∧ I.ordIsCross x = false := by
  have hlen := I.ordLowOffsets_length ht hl
  have hmem0 : I.ordLowOffsets[k]'(by rw [hlen]; exact hk) ∈ I.ordLowOffsets :=
    List.getElem_mem _
  have hmem : I.ordLowOffsets[k]'(by rw [hlen]; exact hk) ∈ I.ordFreeLow :=
    List.mem_of_mem_take hmem0
  unfold ordFreeLow at hmem
  rw [List.mem_filter, mem_rangeClosed] at hmem
  have hge : I.g + I.u + 1 + k ≤ I.ordLowOffsets[k]'(by rw [hlen]; exact hk) :=
    strict_getElem_ge I.ordLowOffsets_pairwise_lt (fun y hy => by
      have hy' := List.mem_of_mem_take hy
      unfold ordFreeLow at hy'
      rw [List.mem_filter, mem_rangeClosed] at hy'
      exact hy'.1.1) (by rw [hlen]; exact hk)
  have hg := I.g_props ht hl
  have hg_def : I.g = I.a - 3 * I.e - I.p := rfl
  have hnotc : I.ordIsCross (I.ordLowOffsets[k]'(by rw [hlen]; exact hk)) = false := by
    have := hmem.2; cases h : I.ordIsCross _ <;> simp_all
  refine ⟨hge, by omega, hnotc⟩

/-- Row 1 explicit occupancy on `[1, D]` (before rank-filling). -/
def ordUsed1 (x : Nat) : Bool :=
  decide (x ≤ 3 * I.e + 2 * I.g) || I.ordIsPair x || decide (I.D - I.e < x)

/-- Row 2 (and Row 3) explicit occupancy on `[1, D]` (before rank-filling). -/
def ordUsed2 (x : Nat) : Bool :=
  decide (x ≤ I.g + I.u) || I.ordLowOffsets.contains x ||
  I.ordIsCross x || I.ordIsPair x || decide (I.D - I.e < x)

/-- Sorted unused offsets of Row 1 (`[1, D]`). -/
def ordUnused1 : List Nat :=
  (rangeClosed 1 I.D).filter (fun x => !I.ordUsed1 x)

/-- Sorted unused offsets of Row 2 (`[1, D]`). -/
def ordUnused2 : List Nat :=
  (rangeClosed 1 I.D).filter (fun x => !I.ordUsed2 x)

theorem ordUnused1_pairwise_lt : I.ordUnused1.Pairwise (· < ·) :=
  filter_pairwise_lt (rangeClosed_pairwise_lt _ _) _

theorem ordUnused2_pairwise_lt : I.ordUnused2.Pairwise (· < ·) :=
  filter_pairwise_lt (rangeClosed_pairwise_lt _ _) _

/-- Helper: exact count of a disjoint union of boolean predicates on a list. -/
private theorem countP_or_disjoint {l : List Nat} {p q : Nat → Bool}
    (hdisj : ∀ x ∈ l, p x = true → q x = false) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons,
        ih (fun x hx => hdisj x (by simp [hx]))]
    cases hp : p a
    · simp; omega
    · have hq : q a = false := hdisj a (by simp) hp
      simp [hq]; omega

/-- Helper: if `f : Fin k → Nat` is injective and maps into `l` (which is `Nodup`),
then `l.countP (fun x => (finRange k).any (fun j => decide (f j = x))) = k`. -/
private theorem countP_any_eq {l : List Nat} (hnd : l.Nodup) {k : Nat}
    (f : Fin k → Nat) (hinj : ∀ i j, f i = f j → i = j) (hmem : ∀ j, f j ∈ l) :
    l.countP (fun x => (List.finRange k).any (fun j => decide (f j = x))) = k := by
  -- Use `filter_length_le_of_inj` in one direction, and map `finRange k` into `l.filter p` in the other!
  have hp_iff : ∀ x, ((List.finRange k).any (fun j => decide (f j = x)) = true) ↔ ∃ j : Fin k, f j = x := by
    intro x; simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
  rw [List.countP_eq_length_filter]
  have hle : (l.filter (fun x => (List.finRange k).any (fun j => decide (f j = x)))).length ≤ k :=
    filter_length_le_of_inj hnd f _ (fun x _ hx => (hp_iff x).mp hx)
  -- Reverse inequality: `(finRange k).map f` is `Nodup` and a subset of `l.filter p`.
  have hnd_map : ((List.finRange k).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange k).imp (fun h hab => h (hinj _ _ hab)))
  have hsub : ∀ x ∈ (List.finRange k).map f,
      x ∈ l.filter (fun x => (List.finRange k).any (fun j => decide (f j = x))) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    rw [List.mem_filter]
    exact ⟨hmem j, (hp_iff (f j)).mpr ⟨j, rfl⟩⟩
  have hge : ((List.finRange k).map f).length ≤
      (l.filter (fun x => (List.finRange k).any (fun j => decide (f j = x)))).length := by
    suffices ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length by
      exact this _ _ hnd_map hsub
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro B hndA hAB
      cases hndA with
      | cons ha hnd_as =>
        have haB : a ∈ B := hAB a (by simp)
        have hasB : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun h => ha x hx h.symm)).mpr (hAB x (by simp [hx]))
        have hlen := ih (B.erase a) hnd_as hasB
        have her : (B.erase a).length + 1 = B.length := by
          rw [List.length_erase_of_mem haB]
          have := List.length_pos_of_mem haB; omega
        simp only [List.length_cons]; omega
  simp only [List.length_map, List.length_finRange] at hge
  omega

/-- Helper: exact count of `x ∈ rangeClosed 1 D` with `x ≤ M` is `min M D`. -/
private theorem countP_rangeClosed_le (D M : Nat) :
    (rangeClosed 1 D).countP (fun x => decide (x ≤ M)) = min M D := by
  induction D with
  | zero => unfold rangeClosed; simp
  | succ D' ih =>
    have hsplit : rangeClosed 1 (D' + 1) = rangeClosed 1 D' ++ [D' + 1] := by
      unfold rangeClosed
      have h1 : D' + 1 + 1 - 1 = D' + 1 := by omega
      have h2 : D' + 1 - 1 = D' := by omega
      rw [h1, h2, List.range_succ, List.map_append]; simp [Nat.add_comm]
    rw [hsplit, List.countP_append, ih, List.countP_cons, List.countP_nil]
    by_cases h : D' + 1 ≤ M <;> simp [h] <;> omega

/-- Helper: exact count of `x ∈ rangeClosed 1 D` with `D - e < x` is `min e D`. -/
private theorem countP_rangeClosed_gt (D e : Nat) :
    (rangeClosed 1 D).countP (fun x => decide (D - e < x)) = min e D := by
  have hcomp : (rangeClosed 1 D).countP (fun x => decide (D - e < x)) +
      (rangeClosed 1 D).countP (fun x => decide (x ≤ D - e)) = (rangeClosed 1 D).length := by
    have hneg : (fun x => decide (D - e < x)) = (fun x => !(decide (x ≤ D - e))) := by
      funext x; by_cases h : x ≤ D - e <;> simp [h] <;> omega
    rw [hneg, List.countP_eq_length_filter, List.countP_eq_length_filter]
    exact length_filter_complement _ _
  rw [countP_rangeClosed_le, rangeClosed_length] at hcomp
  omega

/-- Exact count of `ordUsed1` on `[1, D]` is `4e + 2g + p`, so `ordUnused1.length = D - a - (e + g)`. -/
theorem ordUnused1_length (ht : 0 < I.t) (hl : I.l = 0) :
    I.ordUnused1.length = I.D - I.a - (I.e + I.g) := by
  have hord := I.ordinary_counts hl
  have hg := I.g_props ht hl
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hnd : (rangeClosed 1 I.D).Nodup := (rangeClosed_pairwise_lt _ _).imp Nat.ne_of_lt
  have hcnt : (rangeClosed 1 I.D).countP I.ordUsed1 = 4 * I.e + 2 * I.g + I.p := by
    unfold ordUsed1
    rw [countP_or_disjoint, countP_or_disjoint]
    · rw [countP_rangeClosed_le, countP_rangeClosed_gt]
      have hpair : (rangeClosed 1 I.D).countP I.ordIsPair = I.p := by
        unfold ordIsPair
        apply countP_any_eq hnd (fun i : Fin I.p => I.pairX i.val)
        · intro i j hij; exact Fin.ext (I.pairX_inj ht hl i.isLt j.isLt hij)
        · intro i
          have hb := I.pairX_bounds ht hl i.isLt
          exact mem_rangeClosed.mpr ⟨by omega, by omega⟩
      rw [hpair]; omega
    · intro x _ hx
      simp only [decide_eq_true_eq] at hx
      cases h : I.ordIsPair x
      · rfl
      · rcases I.ordIsPair_eq_true.mp h with ⟨i, rfl⟩
        have hb := I.pairX_bounds ht hl i.isLt
        omega
    · intro x _ hx
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
      simp only [decide_eq_false_iff_not]
      rcases hx with hle | hp
      · omega
      · rcases I.ordIsPair_eq_true.mp hp with ⟨i, rfl⟩
        have hb := I.pairX_bounds ht hl i.isLt
        omega
  unfold ordUnused1
  have hcomp := length_filter_complement (rangeClosed 1 I.D) I.ordUsed1
  rw [rangeClosed_length] at hcomp
  rw [List.countP_eq_length_filter] at hcnt
  omega

/-- Exact count of `ordUsed2` on `[1, D]` is `4e + 2g + p`, so `ordUnused2.length = D - a - (e + g)`. -/
theorem ordUnused2_length (ht : 0 < I.t) (hl : I.l = 0) :
    I.ordUnused2.length = I.D - I.a - (I.e + I.g) := by
  have hord := I.ordinary_counts hl
  have hcap := (I.capacity_claim ht hl).1
  have hg := I.g_props ht hl
  have hDr := I.hDr
  have ha_le := I.a_le_r
  have hm_def : I.m = I.h + I.p := rfl
  have hnd : (rangeClosed 1 I.D).Nodup := (rangeClosed_pairwise_lt _ _).imp Nat.ne_of_lt
  have hK_le : I.K ≤ I.D - I.e := by
    have htq := I.t_add_q_lt_three_r ht
    have hJ : I.J ≤ I.m := by
      unfold J f z z₀
      by_cases hp : 0 < I.p <;> simp only [hp, ↓reduceIte] <;> omega
    unfold K; omega
  have hcnt : (rangeClosed 1 I.D).countP I.ordUsed2 = 4 * I.e + 2 * I.g + I.p := by
    unfold ordUsed2
    rw [countP_or_disjoint, countP_or_disjoint, countP_or_disjoint, countP_or_disjoint]
    · rw [countP_rangeClosed_le, countP_rangeClosed_gt]
      have hlow : (rangeClosed 1 I.D).countP (fun x => I.ordLowOffsets.contains x) = I.lowCnt - I.u := by
        have hlen := I.ordLowOffsets_length ht hl
        have hfn : (fun x => I.ordLowOffsets.contains x) =
            (fun x => (List.finRange (I.lowCnt - I.u)).any (fun k =>
              decide (I.ordLowOffsets[k.val]'(by rw [hlen]; exact k.isLt) = x))) := by
          funext x
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_eq_mem, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · intro hm
            rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
            exact ⟨⟨k, by omega⟩, rfl⟩
          · rintro ⟨k, rfl⟩
            exact List.getElem_mem _
        rw [hfn]
        apply countP_any_eq hnd
        · intro i j hij
          by_cases hlt : i.val < j.val
          · have := pairwise_lt_getElem I.ordLowOffsets_pairwise_lt (by rw [hlen]; exact i.isLt)
              (by rw [hlen]; exact j.isLt) hlt; omega
          · by_cases hgt : j.val < i.val
            · have := pairwise_lt_getElem I.ordLowOffsets_pairwise_lt (by rw [hlen]; exact j.isLt)
                (by rw [hlen]; exact i.isLt) hgt; omega
            · exact Fin.ext (by omega)
        · intro k
          have hp := I.ordLowOffsets_props ht hl k.isLt
          exact mem_rangeClosed.mpr ⟨by omega, by omega⟩
      have hcross : (rangeClosed 1 I.D).countP I.ordIsCross = I.h := by
        unfold ordIsCross
        apply countP_any_eq hnd (fun j : Fin I.h => I.crossX (j.val + 1))
        · intro i j hij; exact Fin.ext (by have := I.crossX_inj hij; omega)
        · intro j
          have h1 := I.crossX_ge_base (j.val + 1)
          have h2 := I.crossX_le_K ht hl (j := j.val + 1) (by have := j.isLt; omega)
          exact mem_rangeClosed.mpr ⟨by omega, by omega⟩
      have hpair : (rangeClosed 1 I.D).countP I.ordIsPair = I.p := by
        unfold ordIsPair
        apply countP_any_eq hnd (fun i : Fin I.p => I.pairX i.val)
        · intro i j hij; exact Fin.ext (I.pairX_inj ht hl i.isLt j.isLt hij)
        · intro i
          have hb := I.pairX_bounds ht hl i.isLt
          exact mem_rangeClosed.mpr ⟨by omega, by omega⟩
      rw [hlow, hcross, hpair]
      unfold lowCnt; omega
    · intro x _ hx
      simp only [decide_eq_true_eq] at hx
      cases h : I.ordLowOffsets.contains x
      · rfl
      · have hm := List.contains_iff_mem.mp h
        rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
        have hlen := I.ordLowOffsets_length ht hl
        have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
        omega
    · intro x _ hx
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hx
      cases h : I.ordIsCross x
      · rfl
      · rcases I.ordIsCross_eq_true.mp h with ⟨j, rfl⟩
        rcases hx with hle | hm
        · have := I.crossX_ge_base (j.val + 1); omega
        · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, heq⟩
          have hlen := I.ordLowOffsets_length ht hl
          have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
          rw [heq] at hp; rw [hp.2.2] at h; cases h
    · intro x _ hx
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hx
      cases h : I.ordIsPair x
      · rfl
      · rcases I.ordIsPair_eq_true.mp h with ⟨i, rfl⟩
        have hb := I.pairX_bounds ht hl i.isLt
        rcases hx with (hle | hm) | hc
        · omega
        · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, heq⟩
          have hlen := I.ordLowOffsets_length ht hl
          have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
          omega
        · rcases I.ordIsCross_eq_true.mp hc with ⟨j, heq⟩
          have h1 : I.crossX (j.val + 1) ≤ I.crossX I.h := by
            by_cases he : j.val + 1 = I.h
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (I.crossX_strict_mono (by have := j.isLt; omega))
          have h2 : I.pairX 0 ≤ I.pairX i.val := by
            by_cases hi0 : i.val = 0
            · rw [hi0]; exact Nat.le_refl _
            · exact Nat.le_of_lt (I.pairX_strict_mono ht hl (by omega) i.isLt)
          have h3 := I.crossX_lt_pairX ht hl (by have := i.isLt; omega)
          omega
    · intro x _ hx
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hx
      simp only [decide_eq_false_iff_not]
      rcases hx with ((hle | hm) | hc) | hp
      · omega
      · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, heq⟩
        have hlen := I.ordLowOffsets_length ht hl
        have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
        omega
      · rcases I.ordIsCross_eq_true.mp hc with ⟨j, rfl⟩
        have := I.crossX_le_K ht hl (j := j.val + 1) (by have := j.isLt; omega)
        omega
      · rcases I.ordIsPair_eq_true.mp hp with ⟨i, rfl⟩
        have hb := I.pairX_bounds ht hl i.isLt
        omega
  unfold ordUnused2
  have hcomp := length_filter_complement (rangeClosed 1 I.D) I.ordUsed2
  rw [rangeClosed_length] at hcomp
  rw [List.countP_eq_length_filter] at hcnt
  omega

/-- **Rank dominance (Section 7)**: `ordUnused2[k] ≤ ordUnused1[k]` for every
`k < D - a - (e + g)`. -/
theorem ordUnused2_le_ordUnused1 (ht : 0 < I.t) (hl : I.l = 0)
    {k : Nat} (hk : k < I.D - I.a - (I.e + I.g)) :
    I.ordUnused2[k]'(by rw [I.ordUnused2_length ht hl]; exact hk) ≤
    I.ordUnused1[k]'(by rw [I.ordUnused1_length ht hl]; exact hk) := by
  have hlen1 := I.ordUnused1_length ht hl
  have hlen2 := I.ordUnused2_length ht hl
  apply rank_dom_of_countLe I.ordUnused1_pairwise_lt I.ordUnused2_pairwise_lt
  intro M
  by_cases hM : M ≤ 3 * I.e + 2 * I.g
  · -- For `M ≤ 3e + 2g`, `ordUnused1` has NO elements `≤ M`!
    have h0 : countLe I.ordUnused1 M = 0 := by
      unfold countLe ordUnused1
      rw [List.countP_eq_zero]
      intro x hx
      rw [List.mem_filter] at hx
      simp only [decide_eq_true_eq]
      intro hle
      have hu : I.ordUsed1 x = true := by
        unfold ordUsed1; simp [show x ≤ 3 * I.e + 2 * I.g by omega]
      rw [hu] at hx; simp at hx
    rw [h0]; exact Nat.zero_le _
  · -- For `M > 3e + 2g`, compare `countLe (filter ordUsed2) M ≤ countLe (filter ordUsed1) M`.
    have hcomp1 := countLe_filter_complement I.ordUsed1 I.D M
    have hcomp2 := countLe_filter_complement I.ordUsed2 I.D M
    -- It suffices to prove `countLe (filter ordUsed2) M ≤ countLe (filter ordUsed1) M`.
    suffices hle : countLe ((rangeClosed 1 I.D).filter I.ordUsed2) M ≤
        countLe ((rangeClosed 1 I.D).filter I.ordUsed1) M by
      unfold ordUnused1 ordUnused2; omega
    -- Split `ordUsed1 = A1 || S` and `ordUsed2 = A2 || S`, where `S x = ordIsPair x || decide (D - e < x)`.
    let S : Nat → Bool := fun x => I.ordIsPair x || decide (I.D - I.e < x)
    let A1 : Nat → Bool := fun x => decide (x ≤ 3 * I.e + 2 * I.g)
    let A2 : Nat → Bool := fun x => decide (x ≤ I.g + I.u) || I.ordLowOffsets.contains x || I.ordIsCross x
    have hDr := I.hDr; have ha_le := I.a_le_r; have hg := I.g_props ht hl
    have hord := I.ordinary_counts hl; have hcap := (I.capacity_claim ht hl).1
    have hK_le : I.K ≤ I.D - I.e := by
      have htq := I.t_add_q_lt_three_r ht
      have hm_def : I.m = I.h + I.p := rfl
      have hJ : I.J ≤ I.m := by
        unfold J f z z₀
        by_cases hp : 0 < I.p <;> simp only [hp, ↓reduceIte] <;> omega
      unfold K; omega
    -- On `L = (rangeClosed 1 I.D).filter (· ≤ M)`:
    let L := (rangeClosed 1 I.D).filter (fun x => decide (x ≤ M))
    have hrew : ∀ p : Nat → Bool, countLe ((rangeClosed 1 I.D).filter p) M = L.countP p := by
      intro p; unfold countLe L
      induction rangeClosed 1 I.D with
      | nil => simp
      | cons a as ih =>
        cases hp : p a <;> cases hM' : decide (a ≤ M) <;> simp [hp, hM', ih]
    rw [hrew, hrew]
    have hu1_eq : I.ordUsed1 = fun x => A1 x || S x := by
      funext x; unfold ordUsed1 A1 S; cases decide (x ≤ 3 * I.e + 2 * I.g) <;> simp
    have hu2_eq : I.ordUsed2 = fun x => A2 x || S x := by
      funext x; unfold ordUsed2 A2 S
      cases decide (x ≤ I.g + I.u) <;> cases I.ordLowOffsets.contains x <;>
        cases I.ordIsCross x <;> simp
    rw [hu1_eq, hu2_eq]
    have hdisj1 : ∀ x ∈ L, A1 x = true → S x = false := by
      intro x _ hx; unfold A1 at hx; simp only [decide_eq_true_eq] at hx
      unfold S; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨?_, by omega⟩
      cases h : I.ordIsPair x
      · rfl
      · rcases I.ordIsPair_eq_true.mp h with ⟨i, rfl⟩
        have hb := I.pairX_bounds ht hl i.isLt; omega
    have hdisj2 : ∀ x ∈ L, A2 x = true → S x = false := by
      intro x _ hx; unfold A2 at hx
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hx
      unfold S; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · cases h : I.ordIsPair x
        · rfl
        · rcases I.ordIsPair_eq_true.mp h with ⟨i, rfl⟩
          have hb := I.pairX_bounds ht hl i.isLt
          rcases hx with (hle | hm) | hc
          · omega
          · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, heq⟩
            have hlen := I.ordLowOffsets_length ht hl
            have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
            omega
          · rcases I.ordIsCross_eq_true.mp hc with ⟨j, heq⟩
            have h1 : I.crossX (j.val + 1) ≤ I.crossX I.h := by
              by_cases he : j.val + 1 = I.h
              · rw [he]; exact Nat.le_refl _
              · exact Nat.le_of_lt (I.crossX_strict_mono (by have := j.isLt; omega))
            have h2 : I.pairX 0 ≤ I.pairX i.val := by
              by_cases hi0 : i.val = 0
              · rw [hi0]; exact Nat.le_refl _
              · exact Nat.le_of_lt (I.pairX_strict_mono ht hl (by omega) i.isLt)
            have h3 := I.crossX_lt_pairX ht hl (by have := i.isLt; omega)
            omega
      · rcases hx with (hle | hm) | hc
        · omega
        · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, heq⟩
          have hlen := I.ordLowOffsets_length ht hl
          have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
          omega
        · rcases I.ordIsCross_eq_true.mp hc with ⟨j, rfl⟩
          have := I.crossX_le_K ht hl (j := j.val + 1) (by have := j.isLt; omega); omega
    rw [countP_or_disjoint hdisj1, countP_or_disjoint hdisj2]
    -- `L.countP A1 = 3e + 2g` (since `M > 3e + 2g` and `3e + 2g ≤ D`), while `L.countP A2 ≤ (rangeClosed 1 D).countP A2 = 3e + 2g`!
    have hA1 : L.countP A1 = 3 * I.e + 2 * I.g := by
      have hrew1 := hrew A1
      rw [← hrew1]; unfold countLe
      have hsub : ((rangeClosed 1 I.D).filter A1).countP (fun x => decide (x ≤ M)) =
          ((rangeClosed 1 I.D).filter A1).length := by
        rw [List.countP_eq_length]
        intro x hx; rw [List.mem_filter] at hx; unfold A1 at hx
        simp only [decide_eq_true_eq] at hx ⊢; omega
      rw [hsub, ← List.countP_eq_length_filter]
      unfold A1; rw [countP_rangeClosed_le]; omega
    have hA2_le : L.countP A2 ≤ (rangeClosed 1 I.D).countP A2 := by
      have h1 : L.countP A2 = ((rangeClosed 1 I.D).filter A2).countP (fun x => decide (x ≤ M)) := (hrew A2).symm
      rw [h1]
      exact countP_filter_le_countP _ _ _
    have hA2_tot : (rangeClosed 1 I.D).countP A2 = 3 * I.e + 2 * I.g := by
      have h1 : (rangeClosed 1 I.D).countP I.ordUsed1 = 4 * I.e + 2 * I.g + I.p := by
        have hcomp := length_filter_complement (rangeClosed 1 I.D) I.ordUsed1
        rw [rangeClosed_length] at hcomp
        rw [List.countP_eq_length_filter]
        have hlen1' := I.ordUnused1_length ht hl
        unfold ordUnused1 at hlen1'
        omega
      have h2 : (rangeClosed 1 I.D).countP I.ordUsed2 = 4 * I.e + 2 * I.g + I.p := by
        have hcomp := length_filter_complement (rangeClosed 1 I.D) I.ordUsed2
        rw [rangeClosed_length] at hcomp
        rw [List.countP_eq_length_filter]
        have hlen2' := I.ordUnused2_length ht hl
        unfold ordUnused2 at hlen2'
        omega
      have hdisj1_all : ∀ x ∈ rangeClosed 1 I.D, A1 x = true → S x = false := by
        intro x _ hx; unfold A1 at hx; simp only [decide_eq_true_eq] at hx
        unfold S; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨?_, by omega⟩
        cases h : I.ordIsPair x
        · rfl
        · rcases I.ordIsPair_eq_true.mp h with ⟨i, rfl⟩
          have hb := I.pairX_bounds ht hl i.isLt; omega
      have hdisj2_all : ∀ x ∈ rangeClosed 1 I.D, A2 x = true → S x = false := by
        intro x hx hA2x
        -- Reuse the same proof as `hdisj2` (it didn't use `x ≤ M`!).
        unfold A2 at hA2x
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hA2x
        unfold S; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        constructor
        · cases h : I.ordIsPair x
          · rfl
          · rcases I.ordIsPair_eq_true.mp h with ⟨i, rfl⟩
            have hb := I.pairX_bounds ht hl i.isLt
            rcases hA2x with (hle | hm) | hc
            · omega
            · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, heq⟩
              have hlen := I.ordLowOffsets_length ht hl
              have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
              omega
            · rcases I.ordIsCross_eq_true.mp hc with ⟨j, heq⟩
              have h1' : I.crossX (j.val + 1) ≤ I.crossX I.h := by
                by_cases he : j.val + 1 = I.h
                · rw [he]; exact Nat.le_refl _
                · exact Nat.le_of_lt (I.crossX_strict_mono (by have := j.isLt; omega))
              have h2' : I.pairX 0 ≤ I.pairX i.val := by
                by_cases hi0 : i.val = 0
                · rw [hi0]; exact Nat.le_refl _
                · exact Nat.le_of_lt (I.pairX_strict_mono ht hl (by omega) i.isLt)
              have h3' := I.crossX_lt_pairX ht hl (by have := i.isLt; omega)
              omega
        · rcases hA2x with (hle | hm) | hc
          · omega
          · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, heq⟩
            have hlen := I.ordLowOffsets_length ht hl
            have hp := I.ordLowOffsets_props ht hl (by omega : k < I.lowCnt - I.u)
            omega
          · rcases I.ordIsCross_eq_true.mp hc with ⟨j, rfl⟩
            have := I.crossX_le_K ht hl (j := j.val + 1) (by have := j.isLt; omega); omega
      rw [hu1_eq, countP_or_disjoint hdisj1_all] at h1
      rw [hu2_eq, countP_or_disjoint hdisj2_all] at h2
      have hA1_all : (rangeClosed 1 I.D).countP A1 = 3 * I.e + 2 * I.g := by
        unfold A1; rw [countP_rangeClosed_le]; omega
      omega
    omega

end OrdinaryLists

end CoreInput

end Pinwheel.ThreeVisits.OuterPressure
