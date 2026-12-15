import Pinwheel.Basic

namespace Pinwheel

/-- A list of 1-indexed visit days is valid starting after `prev` with deadline `d`
if each visit is strictly after the previous one and at most `d` days later. -/
def ValidVisitsFrom (prev d : Nat) : List Nat → Prop
  | [] => True
  | t :: ts => prev < t ∧ t ≤ prev + d ∧ ValidVisitsFrom t d ts

/-- A list of 1-indexed visit days is valid for a task with deadline `d`:
the first visit occurs in `[1, d]`, and consecutive visits are at most `d` days apart. -/
def ValidVisits (d : Nat) (vs : List Nat) : Prop :=
  ValidVisitsFrom 0 d vs

@[simp]
theorem validVisitsFrom_nil (prev d : Nat) : ValidVisitsFrom prev d [] := trivial

@[simp]
theorem validVisits_nil (d : Nat) : ValidVisits d [] := trivial

theorem validVisits_one_iff (d a : Nat) :
    ValidVisits d [a] ↔ 0 < a ∧ a ≤ d := by
  simp [ValidVisits, ValidVisitsFrom]

theorem validVisits_two_iff (d a b : Nat) :
    ValidVisits d [a, b] ↔ 0 < a ∧ a ≤ d ∧ a < b ∧ b ≤ a + d := by
  simp [ValidVisits, ValidVisitsFrom]

theorem validVisits_three_iff (d a b c : Nat) :
    ValidVisits d [a, b, c] ↔ 0 < a ∧ a ≤ d ∧ a < b ∧ b ≤ a + d ∧ b < c ∧ c ≤ b + d := by
  simp [ValidVisits, ValidVisitsFrom]

theorem validVisitsFrom_gt {prev d : Nat} {vs : List Nat}
    (h : ValidVisitsFrom prev d vs) : ∀ t ∈ vs, prev < t := by
  induction vs generalizing prev with
  | nil => intro t ht; cases ht
  | cons x xs ih =>
    rcases h with ⟨hpx, _, hxs⟩
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hpx
    · exact Nat.lt_trans hpx (ih hxs t ht)

theorem validVisits_pos {d : Nat} {vs : List Nat}
    (h : ValidVisits d vs) : ∀ t ∈ vs, 0 < t :=
  validVisitsFrom_gt h

theorem validVisitsFrom_pairwise_lt {prev d : Nat} {vs : List Nat}
    (h : ValidVisitsFrom prev d vs) : vs.Pairwise (· < ·) := by
  induction vs generalizing prev with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rcases h with ⟨_, _, hxs⟩
    exact List.Pairwise.cons (validVisitsFrom_gt hxs) (ih hxs)

theorem validVisits_nodup {d : Nat} {vs : List Nat}
    (h : ValidVisits d vs) : vs.Nodup :=
  (validVisitsFrom_pairwise_lt h).imp Nat.ne_of_lt

theorem validVisitsFrom_mono {prev d₁ d₂ : Nat} {vs : List Nat}
    (hd : d₁ ≤ d₂) (h : ValidVisitsFrom prev d₁ vs) :
    ValidVisitsFrom prev d₂ vs := by
  induction vs generalizing prev with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hlt, hle, hxs⟩
    exact ⟨hlt, Nat.le_trans hle (Nat.add_le_add_left hd prev), ih hxs⟩

theorem validVisits_mono {d₁ d₂ : Nat} {vs : List Nat}
    (hd : d₁ ≤ d₂) (h : ValidVisits d₁ vs) : ValidVisits d₂ vs :=
  validVisitsFrom_mono hd h

theorem validVisitsFrom_take {prev d : Nat} {vs : List Nat} (m : Nat)
    (h : ValidVisitsFrom prev d vs) : ValidVisitsFrom prev d (vs.take m) := by
  induction vs generalizing prev m with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | zero => simp
    | succ m =>
      rcases h with ⟨hlt, hle, hxs⟩
      exact ⟨hlt, hle, ih m hxs⟩

theorem validVisits_take {d : Nat} {vs : List Nat} (m : Nat)
    (h : ValidVisits d vs) : ValidVisits d (vs.take m) :=
  validVisitsFrom_take m h

/-- Shift all visit dates strictly after an idle day `g` earlier by 1. -/
def shiftAfter (g t : Nat) : Nat :=
  if g < t then t - 1 else t

theorem validVisitsFrom_shiftAfter {prev d g : Nat} {vs : List Nat}
    (hprev : prev ≠ g) (hg : g ∉ vs) (h : ValidVisitsFrom prev d vs) :
    ValidVisitsFrom (shiftAfter g prev) d (vs.map (shiftAfter g)) := by
  induction vs generalizing prev with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hlt, hle, hxs⟩
    have hgx : x ≠ g := fun heq => hg (by simp [heq])
    have hgxs : g ∉ xs := fun hmem => hg (by simp [hmem])
    refine ⟨?_, ?_, ih hgx hgxs hxs⟩
    · unfold shiftAfter
      split <;> split <;> omega
    · unfold shiftAfter
      split <;> split <;> omega

theorem validVisits_shiftAfter {d g : Nat} {vs : List Nat}
    (hgpos : 0 < g) (hg : g ∉ vs) (h : ValidVisits d vs) :
    ValidVisits d (vs.map (shiftAfter g)) := by
  have h0 : shiftAfter g 0 = 0 := by
    unfold shiftAfter
    split <;> omega
  have hres := validVisitsFrom_shiftAfter (prev := 0) (by omega) hg h
  rwa [h0] at hres

/-- A finite pinwheel schedule for tasks `ds` with per-task visit quotas `q`.
Each task `i` receives `q i` valid 1-indexed visit days, and no two tasks share a day. -/
structure MixedSchedule (ds : List Nat) (q : Fin ds.length → Nat) where
  visits : Fin ds.length → List Nat
  length_eq : ∀ i, (visits i).length = q i
  valid : ∀ i, ValidVisits ds[i] (visits i)
  disjoint : ∀ i j, ∀ t ∈ visits i, t ∈ visits j → i = j

/-- A uniform finite `k`-visit schedule for instance `ds`. -/
abbrev Schedule (k : Nat) (ds : List Nat) :=
  MixedSchedule ds (fun _ => k)

/-- Existence of a mixed-quota schedule. -/
def MixedFeasible (ds : List Nat) (q : Fin ds.length → Nat) : Prop :=
  Nonempty (MixedSchedule ds q)

/-- Existence of a uniform `k`-visit schedule. -/
def Feasible (k : Nat) (ds : List Nat) : Prop :=
  Nonempty (Schedule k ds)

/-- A day `t` is used by a schedule if some task is visited on day `t`. -/
def MixedSchedule.UsedDay {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (t : Nat) : Prop :=
  ∃ i, t ∈ S.visits i

/-- The empty schedule for an empty task list. -/
def MixedSchedule.empty (q : Fin 0 → Nat) : MixedSchedule [] q where
  visits i := Fin.elim0 i
  length_eq i := Fin.elim0 i
  valid i := Fin.elim0 i
  disjoint i := Fin.elim0 i

theorem feasible_nil (k : Nat) : Feasible k [] :=
  ⟨MixedSchedule.empty _⟩

/-- Truncating every task's visit list to a smaller quota preserves validity. -/
def MixedSchedule.monoQuota {ds : List Nat} {q₁ q₂ : Fin ds.length → Nat}
    (hq : ∀ i, q₁ i ≤ q₂ i) (S : MixedSchedule ds q₂) : MixedSchedule ds q₁ where
  visits i := (S.visits i).take (q₁ i)
  length_eq i := by
    rw [List.length_take, S.length_eq i]
    exact Nat.min_eq_left (hq i)
  valid i := validVisits_take (q₁ i) (S.valid i)
  disjoint i j t hi hj :=
    S.disjoint i j t (List.mem_of_mem_take hi) (List.mem_of_mem_take hj)

theorem feasible_mono_quota {k₁ k₂ : Nat} {ds : List Nat}
    (hk : k₁ ≤ k₂) (h : Feasible k₂ ds) : Feasible k₁ ds :=
  let ⟨S⟩ := h
  ⟨S.monoQuota (fun _ => hk)⟩

/-- Reindexing a schedule along an injective map `f` from `ds₁` to `ds₂` whose target
deadlines are at most the source deadlines. This unifies deadline monotonicity,
permutation invariance, and task-subset restriction. -/
def MixedSchedule.reindex {ds₁ ds₂ : List Nat} {q₁ : Fin ds₁.length → Nat}
    {q₂ : Fin ds₂.length → Nat}
    (f : Fin ds₁.length → Fin ds₂.length)
    (hinj : ∀ i j, f i = f j → i = j)
    (hd : ∀ i, ds₂[f i] ≤ ds₁[i])
    (hq : ∀ i, q₁ i ≤ q₂ (f i))
    (S : MixedSchedule ds₂ q₂) : MixedSchedule ds₁ q₁ where
  visits i := (S.visits (f i)).take (q₁ i)
  length_eq i := by
    rw [List.length_take, S.length_eq (f i)]
    exact Nat.min_eq_left (hq i)
  valid i := validVisits_mono (hd i) (validVisits_take (q₁ i) (S.valid (f i)))
  disjoint i j t hi hj :=
    hinj i j (S.disjoint (f i) (f j) t (List.mem_of_mem_take hi) (List.mem_of_mem_take hj))

/-- Increasing deadlines preserves schedule feasibility. -/
theorem feasible_mono_deadlines {k : Nat} {ds₁ ds₂ : List Nat}
    (hlen : ds₁.length = ds₂.length)
    (hle : ∀ i : Fin ds₁.length, ds₁[i] ≤ ds₂[i.cast hlen])
    (h : Feasible k ds₁) : Feasible k ds₂ := by
  rcases h with ⟨S⟩
  refine ⟨S.reindex (fun i => i.cast hlen.symm) ?_ ?_ (fun _ => Nat.le_refl k)⟩
  · intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val hij)
  · intro i
    have hi := hle (i.cast hlen.symm)
    simpa using hi

/-- Helper: a list permutation yields an index bijection preserving elements. -/
theorem perm_exists_bij {α : Type u} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ f : Fin l₁.length → Fin l₂.length,
      (∀ i j, f i = f j → i = j) ∧
      (∀ i, l₂[f i] = l₁[i]) := by
  induction hp with
  | nil =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons x _ ih =>
    rcases ih with ⟨f, hinj, hget⟩
    refine ⟨fun i => Fin.cases ⟨0, Nat.succ_pos _⟩ (fun j => (f j).succ) i, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact absurd (congrArg Fin.val hij) (by simp)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd (congrArg Fin.val hij) (by simp)
        | succ j =>
          simp only [Fin.cases_succ, Fin.succ_inj] at hij
          rw [hinj i j hij]
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using hget i
  | swap x y l =>
    let f : Fin (l.length + 2) → Fin (l.length + 2) := fun i =>
      if i.val = 0 then ⟨1, by omega⟩
      else if i.val = 1 then ⟨0, by omega⟩
      else i
    refine ⟨f, ?_, ?_⟩
    · intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij
      have hval := congrArg Fin.val hij
      dsimp only [f] at hval
      apply Fin.ext
      dsimp only
      split at hval <;> split at hval <;>
        (try split at hval) <;> (try split at hval) <;> simp at hval <;> omega
    · intro ⟨iv, hiv⟩
      dsimp only [f]
      match iv, hiv with
      | 0, _ => simp
      | 1, _ => simp
      | iv + 2, hiv => simp
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨f, hf_inj, hf_get⟩
    rcases ih₂ with ⟨g, hg_inj, hg_get⟩
    refine ⟨fun i => g (f i), ?_, ?_⟩
    · intro i j hij
      exact hf_inj i j (hg_inj (f i) (f j) hij)
    · intro i
      rw [hg_get, hf_get]

/-- Feasibility is invariant under permuting the task list. -/
theorem feasible_perm {k : Nat} {ds₁ ds₂ : List Nat} (hp : ds₁.Perm ds₂) :
    Feasible k ds₁ ↔ Feasible k ds₂ := by
  constructor
  · intro ⟨S⟩
    rcases perm_exists_bij hp.symm with ⟨f, hinj, hget⟩
    exact ⟨S.reindex f hinj (fun i => Nat.le_of_eq (hget i)) (fun _ => Nat.le_refl k)⟩
  · intro ⟨S⟩
    rcases perm_exists_bij hp with ⟨f, hinj, hget⟩
    exact ⟨S.reindex f hinj (fun i => Nat.le_of_eq (hget i)) (fun _ => Nat.le_refl k)⟩

/-- Deleting an unused positive day `g` and shifting all later visits earlier by 1
produces a valid schedule with the same quotas. -/
def MixedSchedule.deleteIdleDay {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (g : Nat) (hgpos : 0 < g) (hg : ¬ S.UsedDay g) :
    MixedSchedule ds q where
  visits i := (S.visits i).map (shiftAfter g)
  length_eq i := by rw [List.length_map, S.length_eq i]
  valid i := validVisits_shiftAfter hgpos (fun hmem => hg ⟨i, hmem⟩) (S.valid i)
  disjoint i j t hi hj := by
    rw [List.mem_map] at hi hj
    rcases hi with ⟨a, ha, rfl⟩
    rcases hj with ⟨b, hb, hba⟩
    have hag : a ≠ g := fun h => hg ⟨i, h ▸ ha⟩
    have hbg : b ≠ g := fun h => hg ⟨j, h ▸ hb⟩
    have hab : a = b := by
      unfold shiftAfter at hba
      split at hba <;> split at hba <;> omega
    exact S.disjoint i j a ha (hab ▸ hb)

/-- Sum of all visit dates in a schedule, used as a termination measure for compaction. -/
def MixedSchedule.visitSum {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) : Nat :=
  (List.finRange ds.length).foldl (fun acc i => acc + (S.visits i).sum) 0

/-- A schedule is compact (gap-free) if whenever a day `t` is used, every earlier
positive day `1 ≤ g < t` is also used. -/
def MixedSchedule.IsCompact {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) : Prop :=
  ∀ t, S.UsedDay t → ∀ g, 0 < g → g < t → S.UsedDay g

private theorem list_sum_map_shiftAfter_le (g : Nat) (vs : List Nat) :
    (vs.map (shiftAfter g)).sum ≤ vs.sum := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : shiftAfter g x ≤ x := by
      unfold shiftAfter; split <;> omega
    omega

private theorem list_sum_map_shiftAfter_lt {g t : Nat} {vs : List Nat}
    (ht : t ∈ vs) (hgt : g < t) :
    (vs.map (shiftAfter g)).sum < vs.sum := by
  induction vs with
  | nil => cases ht
  | cons x xs ih =>
    simp only [List.mem_cons] at ht
    simp only [List.map_cons, List.sum_cons]
    rcases ht with rfl | ht
    · have hx : shiftAfter g t < t := by
        unfold shiftAfter; split <;> omega
      have hxs := list_sum_map_shiftAfter_le g xs
      omega
    · have hx : shiftAfter g x ≤ x := by
        unfold shiftAfter; split <;> omega
      have hxs := ih ht
      omega

private theorem foldl_add_le {α : Type u} (l : List α) (f₁ f₂ : α → Nat) (init₁ init₂ : Nat)
    (hinit : init₁ ≤ init₂) (hf : ∀ x ∈ l, f₁ x ≤ f₂ x) :
    l.foldl (fun acc x => acc + f₁ x) init₁ ≤ l.foldl (fun acc x => acc + f₂ x) init₂ := by
  induction l generalizing init₁ init₂ with
  | nil => exact hinit
  | cons a as ih =>
    simp only [List.foldl_cons]
    apply ih
    · have := hf a (by simp)
      omega
    · intro x hx
      exact hf x (by simp [hx])

private theorem foldl_add_lt {α : Type u} (l : List α) (f₁ f₂ : α → Nat) (init₁ init₂ : Nat)
    (hinit : init₁ ≤ init₂) (hf : ∀ x ∈ l, f₁ x ≤ f₂ x)
    (x₀ : α) (hx₀ : x₀ ∈ l) (hstrict : f₁ x₀ < f₂ x₀) :
    l.foldl (fun acc x => acc + f₁ x) init₁ < l.foldl (fun acc x => acc + f₂ x) init₂ := by
  induction l generalizing init₁ init₂ with
  | nil => cases hx₀
  | cons a as ih =>
    simp only [List.mem_cons] at hx₀
    simp only [List.foldl_cons]
    rcases hx₀ with rfl | hx₀
    · have hle := foldl_add_le as f₁ f₂ (init₁ + f₁ x₀ + 1) (init₂ + f₂ x₀)
        (by omega) (fun x hx => hf x (by simp [hx]))
      have hshift : ∀ (xs : List α) (k : Nat),
          xs.foldl (fun acc x => acc + f₁ x) (k + 1) =
          xs.foldl (fun acc x => acc + f₁ x) k + 1 := by
        intro xs
        induction xs with
        | nil => intro k; rfl
        | cons b bs ihb =>
          intro k
          simp only [List.foldl_cons]
          have : k + 1 + f₁ b = (k + f₁ b) + 1 := by omega
          rw [this, ihb]
      rw [hshift] at hle
      omega
    · apply ih
      · have := hf a (by simp)
        omega
      · intro x hx
        exact hf x (by simp [hx])
      · exact hx₀

private theorem visitSum_deleteIdleDay_lt {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) {g t : Nat} (hgpos : 0 < g) (hg : ¬ S.UsedDay g)
    (ht : S.UsedDay t) (hgt : g < t) :
    (S.deleteIdleDay g hgpos hg).visitSum < S.visitSum := by
  rcases ht with ⟨i, hi⟩
  unfold MixedSchedule.visitSum MixedSchedule.deleteIdleDay
  exact foldl_add_lt (List.finRange ds.length)
    (fun j => ((S.visits j).map (shiftAfter g)).sum)
    (fun j => (S.visits j).sum)
    0 0 (Nat.le_refl 0)
    (fun j _ => list_sum_map_shiftAfter_le g (S.visits j))
    i (List.mem_finRange i)
    (list_sum_map_shiftAfter_lt hi hgt)

/-- Compaction theorem: every finite schedule can be compacted into a gap-free
schedule with the same quotas (closing all idle days before the last visit). -/
theorem exists_compact_schedule {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) :
    ∃ S' : MixedSchedule ds q, S'.IsCompact := by
  suffices ∀ n (S : MixedSchedule ds q), S.visitSum ≤ n →
      ∃ S' : MixedSchedule ds q, S'.IsCompact from
    this S.visitSum S (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro S hS
    refine ⟨S, fun t ⟨i, hi⟩ g hgpos hgt => ?_⟩
    have htpos : 0 < t := validVisits_pos (S.valid i) t hi
    have hsum : 0 < (S.visits i).sum := by
      have : ∀ (l : List Nat), t ∈ l → 0 < t → 0 < l.sum := by
        intro l hmem hpos
        induction l with
        | nil => cases hmem
        | cons x xs ih =>
          simp only [List.mem_cons] at hmem
          simp only [List.sum_cons]
          rcases hmem with rfl | hmem
          · omega
          · have := ih hmem; omega
      exact this (S.visits i) hi htpos
    have hlt := foldl_add_lt (List.finRange ds.length)
      (fun _ => 0) (fun j => (S.visits j).sum) 0 0 (Nat.le_refl 0)
      (fun _ _ => Nat.zero_le _) i (List.mem_finRange i) hsum
    have hzero : (List.finRange ds.length).foldl (fun acc (_ : Fin ds.length) => acc + 0) 0 = 0 := by
      have : ∀ (l : List (Fin ds.length)) (k : Nat),
          l.foldl (fun acc (_ : Fin ds.length) => acc + 0) k = k := by
        intro l; induction l with
        | nil => intro k; rfl
        | cons _ _ ih => intro k; simp only [List.foldl_cons, Nat.add_zero]; exact ih k
      exact this _ 0
    rw [hzero] at hlt
    change 0 < S.visitSum at hlt
    omega
  | succ n ih =>
    intro S hS
    by_cases hc : S.IsCompact
    · exact ⟨S, hc⟩
    · unfold MixedSchedule.IsCompact at hc
      have hgap : ∃ t, S.UsedDay t ∧ ∃ g, 0 < g ∧ g < t ∧ ¬ S.UsedDay g := by
        apply Classical.byContradiction
        intro h
        apply hc
        intro t ht g hgpos hgt
        apply Classical.byContradiction
        intro hng
        exact h ⟨t, ht, g, hgpos, hgt, hng⟩
      rcases hgap with ⟨t, ht, g, hgpos, hgt, hng⟩
      have hlt := visitSum_deleteIdleDay_lt S hgpos hng ht hgt
      exact ih (S.deleteIdleDay g hgpos hng) (by omega)

end Pinwheel
