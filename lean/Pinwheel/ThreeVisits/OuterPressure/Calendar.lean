import Pinwheel.ThreeVisits.OuterPressure.Claims

namespace Pinwheel.ThreeVisits.OuterPressure

/-!
# Calendar infrastructure for `outer_pressure.md` (Sections 3, 6, 7, 8)

- `CoreTask D r n`: tagged union of common (`D - r`), middle (`r`), and outer (`n`) tasks.
- `CoreCalendar`: explicit 3-visit assignment with a day-owner map (`owner : Nat → CoreTask D r n`),
  which proves task disjointness in 3 lines and converts directly to `Schedule 3`.
- Pure `List Nat` helpers for strictly increasing filtered lists (`rank_dom_of_count_le`,
  `strict_getElem_ge`, `filter_length_ge_sub`) used in Section 7 rank-filling and low-task placement.
-/

/-- Tagged task identifier for a `CoreInput` instance:
- `common i`: `i : Fin (D - r)` with deadline `D`,
- `mid i`: `i : Fin r` with deadline `D + s i`,
- `outer j`: `j : Fin n` with deadline `E j`. -/
inductive CoreTask (D r n : Nat) where
  | common : Fin (D - r) → CoreTask D r n
  | mid : Fin r → CoreTask D r n
  | outer : Fin n → CoreTask D r n
  deriving DecidableEq

/-- Deadline list corresponding to a `CoreInput`:
first `D - r` copies of `D`, then `r` middle deadlines `D + s i`, then `n` outer deadlines `E j`. -/
def CoreInput.deadlines (I : CoreInput) : List Nat :=
  List.replicate (I.D - I.r) I.D ++
  (List.finRange I.r).map (fun i => I.D + I.s i) ++
  (List.finRange I.n).map (fun j => I.E j)

theorem CoreInput.deadlines_length (I : CoreInput) :
    I.deadlines.length = I.D + I.n := by
  have hrD : I.r ≤ I.D := by have := I.hDr; omega
  unfold CoreInput.deadlines
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_finRange]
  omega

/-- Deadline of a `CoreTask` in `I`. -/
def CoreInput.taskDeadline (I : CoreInput) : CoreTask I.D I.r I.n → Nat
  | .common _ => I.D
  | .mid i => I.D + I.s i
  | .outer j => I.E j

/-- Map a flat index `idx : Fin I.deadlines.length` to its `CoreTask`. -/
def CoreInput.idxToTask (I : CoreInput) (idx : Fin I.deadlines.length) : CoreTask I.D I.r I.n :=
  have hlen : I.deadlines.length = I.D + I.n := I.deadlines_length
  have hrD : I.r ≤ I.D := by have := I.hDr; omega
  if h1 : idx.val < I.D - I.r then
    .common ⟨idx.val, h1⟩
  else if h2 : idx.val < I.D then
    .mid ⟨idx.val - (I.D - I.r), by omega⟩
  else
    .outer ⟨idx.val - I.D, by omega⟩

theorem CoreInput.idxToTask_inj (I : CoreInput) {i j : Fin I.deadlines.length}
    (h : I.idxToTask i = I.idxToTask j) : i = j := by
  unfold idxToTask at h
  dsimp only at h
  by_cases hi1 : i.val < I.D - I.r <;> by_cases hj1 : j.val < I.D - I.r
  · simp only [hi1, hj1, ↓reduceDIte] at h
    injection h with h'
    have hv : i.val = j.val := congrArg (Fin.val (n := I.D - I.r)) h'
    exact Fin.ext hv
  · by_cases hj2 : j.val < I.D <;> simp only [hi1, hj1, hj2, ↓reduceDIte] at h <;> cases h
  · by_cases hi2 : i.val < I.D <;> simp only [hi1, hi2, hj1, ↓reduceDIte] at h <;> cases h
  · by_cases hi2 : i.val < I.D <;> by_cases hj2 : j.val < I.D
    · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at h
      injection h with h'
      have hv : i.val - (I.D - I.r) = j.val - (I.D - I.r) := congrArg Fin.val h'
      apply Fin.ext; omega
    · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at h; cases h
    · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at h; cases h
    · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at h
      injection h with h'
      have hv : i.val - I.D = j.val - I.D := congrArg Fin.val h'
      apply Fin.ext; omega

theorem CoreInput.deadlines_getElem_eq (I : CoreInput) (idx : Fin I.deadlines.length) :
    I.deadlines[idx.val] = I.taskDeadline (I.idxToTask idx) := by
  have hrD : I.r ≤ I.D := by have := I.hDr; omega
  have hlen := I.deadlines_length
  unfold idxToTask
  split
  · rename_i h1
    unfold deadlines taskDeadline
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
  · rename_i h1
    split
    · rename_i h2
      unfold deadlines taskDeadline
      rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_map, List.getElem_finRange]
      rfl
    · rename_i h2
      unfold deadlines taskDeadline
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_finRange,
        List.getElem_map, List.getElem_finRange]
      have hsub : idx.val - (I.D - I.r + I.r) = idx.val - I.D := by omega
      congr 1; exact Fin.ext hsub

/-- A 3-visit calendar for `CoreInput` equipped with a day-owner map.
Checking `owner (v1 τ) = τ`, `owner (v2 τ) = τ`, `owner (v3 τ) = τ` immediately yields
disjointness of all tasks! -/
structure CoreCalendar (I : CoreInput) where
  v1 : CoreTask I.D I.r I.n → Nat
  v2 : CoreTask I.D I.r I.n → Nat
  v3 : CoreTask I.D I.r I.n → Nat
  owner : Nat → CoreTask I.D I.r I.n
  owner_v1 : ∀ τ, owner (v1 τ) = τ
  owner_v2 : ∀ τ, owner (v2 τ) = τ
  owner_v3 : ∀ τ, owner (v3 τ) = τ
  valid_v1 : ∀ τ, 0 < v1 τ ∧ v1 τ ≤ I.taskDeadline τ
  valid_v2 : ∀ τ, v1 τ < v2 τ ∧ v2 τ ≤ v1 τ + I.taskDeadline τ
  valid_v3 : ∀ τ, v2 τ < v3 τ ∧ v3 τ ≤ v2 τ + I.taskDeadline τ

/-- Convert a `CoreCalendar` directly to a `Schedule 3 I.deadlines`. -/
def CoreCalendar.toSchedule {I : CoreInput} (C : CoreCalendar I) : Schedule 3 I.deadlines where
  visits idx :=
    let τ := I.idxToTask idx
    [C.v1 τ, C.v2 τ, C.v3 τ]
  length_eq _ := rfl
  valid idx := by
    change ValidVisits I.deadlines[idx.val] _
    rw [I.deadlines_getElem_eq idx, validVisits_three_iff]
    exact ⟨(C.valid_v1 _).1, (C.valid_v1 _).2,
           (C.valid_v2 _).1, (C.valid_v2 _).2,
           (C.valid_v3 _).1, (C.valid_v3 _).2⟩
  disjoint i j t hi hj := by
    have howner : ∀ idx, t ∈ [C.v1 (I.idxToTask idx), C.v2 (I.idxToTask idx), C.v3 (I.idxToTask idx)] →
        C.owner t = I.idxToTask idx := by
      intro idx hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact C.owner_v1 _
      · exact C.owner_v2 _
      · exact C.owner_v3 _
    exact I.idxToTask_inj ((howner i hi).symm.trans (howner j hj))

/-! ## Strictly increasing list & rank-dominance helpers -/

/-- A list of `Nat`s is strictly increasing (`Pairwise (· < ·)`). -/
theorem pairwise_lt_getElem {l : List Nat} (hp : l.Pairwise (· < ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    cases hp with
    | cons ha hpa =>
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact ha _ (List.getElem_mem _)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact ih hpa (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem pairwise_lt_le_of_le {l : List Nat} (hp : l.Pairwise (· < ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  by_cases h : i = j
  · subst h; exact Nat.le_refl _
  · exact Nat.le_of_lt (pairwise_lt_getElem hp hi hj (by omega))

/-- For a strictly increasing list `l`, `l[i] ≥ l[0] + i` (or `base + i` if all elements `≥ base`). -/
theorem strict_getElem_ge {l : List Nat} (hp : l.Pairwise (· < ·)) {base : Nat}
    (hge : ∀ x ∈ l, base ≤ x) {i : Nat} (hi : i < l.length) :
    base + i ≤ l[i] := by
  induction i with
  | zero => exact hge _ (List.getElem_mem hi)
  | succ i' ih =>
    have h1 := ih (by omega)
    have h2 := pairwise_lt_getElem hp (by omega) hi (by omega : i' < i' + 1)
    omega

/-- Number of elements of `l` that are `≤ M`. -/
def countLe (l : List Nat) (M : Nat) : Nat :=
  l.countP (fun x => decide (x ≤ M))

theorem countLe_ge_of_getElem_le {l : List Nat} (hp : l.Pairwise (· < ·))
    {k M : Nat} (hk : k < l.length) (hle : l[k] ≤ M) :
    k + 1 ≤ countLe l M := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases hp with
    | cons ha hpa =>
      unfold countLe
      rw [List.countP_cons]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hle
        simp [hle]
      | succ k' =>
        simp only [List.getElem_cons_succ] at hle
        have ha_le : a ≤ M := Nat.le_trans (Nat.le_of_lt (ha _ (List.getElem_mem _))) hle
        have hrec := ih hpa (by simp at hk; omega) hle
        unfold countLe at hrec
        simp [ha_le]; omega

theorem countLe_le_of_lt_getElem {l : List Nat} (hp : l.Pairwise (· < ·))
    {k M : Nat} (hk : k < l.length) (hlt : M < l[k]) :
    countLe l M ≤ k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases hp with
    | cons ha hpa =>
      unfold countLe
      rw [List.countP_cons]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hlt
        have hnot : ¬(a ≤ M) := by omega
        have hzero : as.countP (fun x => decide (x ≤ M)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hax := ha x hx
          simp only [decide_eq_true_eq]; omega
        simp [hnot, hzero]
      | succ k' =>
        simp only [List.getElem_cons_succ] at hlt
        have hrec := ih hpa (by simp at hk; omega) hlt
        unfold countLe at hrec
        by_cases hle : a ≤ M
        · simp [hle]; omega
        · simp [hle]; omega

/-- **Rank dominance**: If `A, B` are strictly increasing lists of `Nat`s and
`countLe A M ≤ countLe B M` for all `M`, then `B[k] ≤ A[k]` for every `k < min A.length B.length`. -/
theorem rank_dom_of_countLe {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hcnt : ∀ M, countLe A M ≤ countLe B M)
    {k : Nat} (hkA : k < A.length) (hkB : k < B.length) :
    B[k] ≤ A[k] := by
  apply Classical.byContradiction
  intro hlt
  have h1 := countLe_ge_of_getElem_le hA hkA (Nat.le_refl A[k])
  have h2 := countLe_le_of_lt_getElem hB hkB (by omega : A[k] < B[k])
  have h3 := hcnt A[k]
  omega

/-- Range `[lo, hi]` as a strictly increasing list `[lo, lo+1, ..., hi]` (empty if `hi < lo`). -/
def rangeClosed (lo hi : Nat) : List Nat :=
  (List.range (hi + 1 - lo)).map (fun k => lo + k)

theorem rangeClosed_length (lo hi : Nat) :
    (rangeClosed lo hi).length = hi + 1 - lo := by
  unfold rangeClosed; simp

theorem rangeClosed_pairwise_lt (lo hi : Nat) :
    (rangeClosed lo hi).Pairwise (· < ·) := by
  unfold rangeClosed
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun {a b} h => by omega)

theorem mem_rangeClosed {lo hi x : Nat} :
    x ∈ rangeClosed lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold rangeClosed
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; omega
  · intro ⟨h1, h2⟩
    exact ⟨x - lo, List.mem_range.mpr (by omega), by omega⟩

theorem filter_pairwise_lt {l : List Nat} (hp : l.Pairwise (· < ·)) (p : Nat → Bool) :
    (l.filter p).Pairwise (· < ·) :=
  hp.filter p

theorem countLe_filter_complement (p : Nat → Bool) (D M : Nat) :
    countLe ((rangeClosed 1 D).filter (fun x => !p x)) M +
    countLe ((rangeClosed 1 D).filter p) M =
    countLe (rangeClosed 1 D) M := by
  unfold countLe
  induction rangeClosed 1 D with
  | nil => simp
  | cons a as ih =>
    by_cases hpa : p a = true
    · simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.countP_cons]
      omega
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [List.filter_cons, hpaf, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.countP_cons]
      omega

theorem countP_filter_le_countP (l : List Nat) (p q : Nat → Bool) :
    (l.filter p).countP q ≤ l.countP p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hpa : p a = true
    · simp only [List.filter_cons, hpa, ↓reduceIte, List.countP_cons]
      cases q a <;> simp <;> omega
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [List.filter_cons, hpaf, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      exact ih

theorem length_filter_complement (l : List Nat) (p : Nat → Bool) :
    (l.filter (fun x => !p x)).length + (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> simp [hpa] <;> omega

/-- If `f : Nat → Bool` is `false` on at most `k` elements of `l`, then `(l.filter f).length ≥ l.length - k`. -/
theorem filter_length_ge_sub (l : List Nat) (f : Nat → Bool) (k : Nat)
    (hbad : (l.filter (fun x => !f x)).length ≤ k) :
    l.length - k ≤ (l.filter f).length := by
  have h := length_filter_complement l f
  omega

/-- Unique-index lookup in a `Nodup` list: `indexOf` is injective on `l` and recovers `l[i]`. -/
theorem getElem_indexOf_eq {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {i : Nat} (hi : i < l.length) :
    l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases hnd with
    | cons ha hnd' =>
      cases i with
      | zero => simp [List.idxOf, List.findIdx, List.findIdx.go]
      | succ i' =>
        have hi' : i' < as.length := by simp at hi; omega
        simp only [List.getElem_cons_succ, List.idxOf_cons]
        have hne : (a == as[i']'hi') = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq
          exact ha (as[i']'hi') (List.getElem_mem hi') heq
        simp [hne, ih hnd' hi']

end Pinwheel.ThreeVisits.OuterPressure
