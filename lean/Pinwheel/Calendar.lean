import Pinwheel.Basic
import Pinwheel.Schedule

namespace Pinwheel

/-- A calendar (word) assigns at most one task to each 0-indexed day `t : Nat`.
Day `t` corresponds to 1-indexed visit date `t + 1`. -/
abbrev Calendar (n : Nat) := Nat → Option (Fin n)

/-- A perpetual pinwheel schedule for instance `ds`: every window `[s, s + ds[i])`
of length `ds[i]` contains at least one visit to task `i`. -/
structure PerpetualSchedule (ds : List Nat) where
  cal : Calendar ds.length
  window : ∀ (i : Fin ds.length) (s : Nat), ∃ t, s ≤ t ∧ t < s + ds[i] ∧ cal t = some i

/-- Existence of a perpetual pinwheel schedule. -/
def PerpetualFeasible (ds : List Nat) : Prop :=
  Nonempty (PerpetualSchedule ds)

theorem perpetualFeasible_nil : PerpetualFeasible [] :=
  ⟨⟨fun _ => none, fun i => Fin.elim0 i⟩⟩

/-- Any perpetually feasible instance has strictly positive deadlines. -/
theorem PerpetualSchedule.allPos {ds : List Nat} (P : PerpetualSchedule ds) : AllPos ds := by
  intro d hd
  rcases List.getElem_of_mem hd with ⟨idx, hidx, rfl⟩
  rcases P.window ⟨idx, hidx⟩ 0 with ⟨t, _, hlt, _⟩
  simp only [Nat.zero_add] at hlt
  exact Nat.lt_of_le_of_lt (Nat.zero_le t) hlt

/-- Reindex a perpetual schedule along a map `g : Fin ds₂.length → Option (Fin ds₁.length)`
that is a left inverse to an injection `f : Fin ds₁.length → Fin ds₂.length`
with `ds₂[f i] ≤ ds₁[i]`. -/
def PerpetualSchedule.reindex {ds₁ ds₂ : List Nat}
    (f : Fin ds₁.length → Fin ds₂.length)
    (g : Fin ds₂.length → Option (Fin ds₁.length))
    (hfg : ∀ i, g (f i) = some i)
    (hd : ∀ i, ds₂[f i] ≤ ds₁[i])
    (P : PerpetualSchedule ds₂) : PerpetualSchedule ds₁ where
  cal t := (P.cal t).bind g
  window i s := by
    rcases P.window (f i) s with ⟨t, hst, hlt, hcal⟩
    refine ⟨t, hst, Nat.lt_of_lt_of_le hlt (Nat.add_le_add_left (hd i) s), ?_⟩
    simp [hcal, hfg i]

/-- Increasing deadlines preserves perpetual feasibility. -/
theorem perpetualFeasible_mono_deadlines {ds₁ ds₂ : List Nat}
    (hlen : ds₁.length = ds₂.length)
    (hle : ∀ i : Fin ds₁.length, ds₁[i] ≤ ds₂[i.cast hlen])
    (h : PerpetualFeasible ds₁) : PerpetualFeasible ds₂ := by
  rcases h with ⟨P⟩
  refine ⟨P.reindex (fun i => i.cast hlen.symm) (fun j => some (j.cast hlen)) ?_ ?_⟩
  · intro i
    simp
  · intro i
    have hi := hle (i.cast hlen.symm)
    simpa using hi

/-- Perpetual feasibility is invariant under permuting the task list. -/
theorem perpetualFeasible_perm {ds₁ ds₂ : List Nat} (hp : ds₁.Perm ds₂) :
    PerpetualFeasible ds₁ ↔ PerpetualFeasible ds₂ := by
  have forward : ∀ {a b : List Nat}, a.Perm b → PerpetualFeasible a → PerpetualFeasible b := by
    intro a b hab ⟨P⟩
    rcases perm_exists_bij hab.symm with ⟨f, hinj, hget⟩
    let g : Fin a.length → Option (Fin b.length) := fun j =>
      (List.finRange b.length).find? (fun i => f i == j)
    refine ⟨P.reindex f g ?_ (fun i => Nat.le_of_eq (hget i))⟩
    intro i
    dsimp only [g]
    have hmem : i ∈ List.finRange b.length := List.mem_finRange i
    cases hfind : (List.finRange b.length).find? (fun k => f k == f i) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind i hmem
      simp at hnone
    | some k =>
      have hpred := List.find?_some hfind
      simp only [beq_iff_eq] at hpred
      rw [hinj k i hpred]
  exact ⟨forward hp, forward hp.symm⟩

/-- Constructively search `[s, s + len)` for the earliest visit to task `i`. -/
def findVisit {n : Nat} (c : Calendar n) (i : Fin n) : Nat → Nat → Option Nat
  | _, 0 => none
  | s, len + 1 => if c s = some i then some s else findVisit c i (s + 1) len

theorem findVisit_spec {n : Nat} (c : Calendar n) (i : Fin n) (s len : Nat)
    (hex : ∃ t, s ≤ t ∧ t < s + len ∧ c t = some i) :
    ∃ t, findVisit c i s len = some t ∧ s ≤ t ∧ t < s + len ∧ c t = some i := by
  induction len generalizing s with
  | zero =>
    rcases hex with ⟨t, hst, hlt, _⟩
    omega
  | succ len ih =>
    unfold findVisit
    by_cases h : c s = some i
    · refine ⟨s, by simp [h], Nat.le_refl s, by omega, h⟩
    · simp only [h, ↓reduceIte]
      have hex' : ∃ t, s + 1 ≤ t ∧ t < (s + 1) + len ∧ c t = some i := by
        rcases hex with ⟨t, hst, hlt, hct⟩
        have hne : t ≠ s := fun heq => h (heq ▸ hct)
        exact ⟨t, by omega, by omega, hct⟩
      rcases ih (s + 1) hex' with ⟨t, hfind, hst, hlt, hct⟩
      exact ⟨t, hfind, by omega, by omega, hct⟩

/-- Extract `m` valid 1-indexed visit dates for task `i` from a perpetual schedule,
starting after 1-indexed date `prev`. -/
def extractVisits {ds : List Nat} (P : PerpetualSchedule ds) (i : Fin ds.length) :
    Nat → Nat → List Nat
  | _, 0 => []
  | prev, m + 1 =>
    match findVisit P.cal i prev ds[i] with
    | some t => (t + 1) :: extractVisits P i (t + 1) m
    | none => []

theorem extractVisits_length {ds : List Nat} (P : PerpetualSchedule ds) (i : Fin ds.length)
    (prev m : Nat) : (extractVisits P i prev m).length = m := by
  induction m generalizing prev with
  | zero => rfl
  | succ m ih =>
    unfold extractVisits
    rcases findVisit_spec P.cal i prev ds[i] (P.window i prev) with ⟨t, hfind, _, _, _⟩
    rw [hfind]
    simp [ih]

theorem extractVisits_valid {ds : List Nat} (P : PerpetualSchedule ds) (i : Fin ds.length)
    (prev m : Nat) : ValidVisitsFrom prev ds[i] (extractVisits P i prev m) := by
  induction m generalizing prev with
  | zero => trivial
  | succ m ih =>
    unfold extractVisits
    rcases findVisit_spec P.cal i prev ds[i] (P.window i prev) with ⟨t, hfind, hst, hlt, _⟩
    rw [hfind]
    exact ⟨by omega, by omega, ih (t + 1)⟩

theorem extractVisits_cal {ds : List Nat} (P : PerpetualSchedule ds) (i : Fin ds.length)
    (prev m u : Nat) (hu : u ∈ extractVisits P i prev m) :
    ∃ t, u = t + 1 ∧ P.cal t = some i := by
  induction m generalizing prev with
  | zero => cases hu
  | succ m ih =>
    unfold extractVisits at hu
    rcases findVisit_spec P.cal i prev ds[i] (P.window i prev) with ⟨t, hfind, _, _, hct⟩
    rw [hfind] at hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨t, rfl, hct⟩
    · exact ih (t + 1) hu

/-- Truncating a perpetual schedule yields a finite schedule for any quota `q`. -/
def PerpetualSchedule.toMixedSchedule {ds : List Nat} (P : PerpetualSchedule ds)
    (q : Fin ds.length → Nat) : MixedSchedule ds q where
  visits i := extractVisits P i 0 (q i)
  length_eq i := extractVisits_length P i 0 (q i)
  valid i := extractVisits_valid P i 0 (q i)
  disjoint i j u hi hj := by
    rcases extractVisits_cal P i 0 (q i) u hi with ⟨t₁, rfl, hc₁⟩
    rcases extractVisits_cal P j 0 (q j) (t₁ + 1) hj with ⟨t₂, ht, hc₂⟩
    have hteq : t₁ = t₂ := by omega
    rw [← hteq, hc₁] at hc₂
    exact Option.some.inj hc₂

/-- Truncating a perpetual schedule yields a finite `k`-visit schedule for every `k`. -/
def PerpetualSchedule.toSchedule {ds : List Nat} (P : PerpetualSchedule ds) (k : Nat) :
    Schedule k ds :=
  P.toMixedSchedule (fun _ => k)

theorem perpetualFeasible_implies_feasible {ds : List Nat} (k : Nat)
    (h : PerpetualFeasible ds) : Feasible k ds :=
  let ⟨P⟩ := h
  ⟨P.toSchedule k⟩

/-- Convert a finite schedule into a 0-indexed calendar. -/
def MixedSchedule.toCalendar {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) : Calendar ds.length :=
  fun t => (List.finRange ds.length).find? (fun i => decide (t + 1 ∈ S.visits i))

theorem MixedSchedule.toCalendar_eq_some_iff {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (t : Nat) (i : Fin ds.length) :
    S.toCalendar t = some i ↔ t + 1 ∈ S.visits i := by
  unfold MixedSchedule.toCalendar
  constructor
  · intro h
    have hpred := List.find?_some h
    exact of_decide_eq_true hpred
  · intro hmem
    cases hfind : (List.finRange ds.length).find? (fun j => decide (t + 1 ∈ S.visits j)) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simp [hmem] at hnone
    | some j =>
      have hpred := List.find?_some hfind
      have hj : t + 1 ∈ S.visits j := of_decide_eq_true hpred
      rw [S.disjoint j i (t + 1) hj hmem]

end Pinwheel
