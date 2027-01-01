import Pinwheel.KVisits.Tail
import Pinwheel.KVisits.Exceptional
import Pinwheel.KVisits.Isolation
import Pinwheel.ThreeVisits.ExchangeCommon

namespace Pinwheel.KVisits

theorem sorted_endpoint (pw : PinwheelBounds) {k : Nat} (hk : 54 ≤ k)
    {ds : List Nat} (pos : AllPos ds) (ord : Sorted ds) (fit : density ds ≤ threshold k) :
    Outcome k ds := by
  by_cases pair : ∃ ts, ds = 2 :: 3 :: ts
  · obtain ⟨ts, rfl⟩ := pair
    exact core_tail pw hk (xs := [2,3]) (ys := ts) (.inl rfl)
      (allPos_cons.mp (allPos_cons.mp pos).2).2 ord.tail.tail fit
  by_cases triple : ∃ ts, ds = 3 :: 4 :: 4 :: ts
  · obtain ⟨ts, rfl⟩ := triple
    exact core_tail pw hk (xs := [3,4,4]) (ys := ts) (.inr rfl)
      (allPos_cons.mp (allPos_cons.mp (allPos_cons.mp pos).2).2).2 ord.tail.tail.tail fit
  by_cases special : ∃ ts, ds = 3 :: 4 :: 7 :: 9 :: ts
  · obtain ⟨ts, rfl⟩ := special
    have h : AllPos (prefix3479 ++ ts) := pos
    exact .inl (exceptional_tail pw hk (allPos_append.mp h).2 fit)
  have nc : Noncore ds :=
    ⟨fun ts h => pair ⟨ts, h⟩, fun ts h => triple ⟨ts, h⟩, fun ts h => special ⟨ts, h⟩⟩
  exact .inl (perpetualFeasible_implies_feasible k
    (isolation pw pos ord (Rat.le_trans fit (threshold_anti (by decide) hk)) nc))

/-- Sort by deadline and transport the result back to the original task identifiers. -/
theorem classification (pw : PinwheelBounds) {k : Nat} (hk : 54 ≤ k)
    {ds : List Nat} (pos : AllPos ds) (fit : density ds ≤ threshold k) :
    Feasible k ds ∨ ds.Perm (bad k) := by
  let le := fun a b : Nat => decide (a ≤ b)
  have perm := List.mergeSort_perm ds le
  have sorted : Sorted (ds.mergeSort le) := by
    have h := List.pairwise_mergeSort (le := le)
      (by simp [le]; intro a b c; omega) (by simp [le]; intro a b; omega) ds
    exact h.imp (fun hab => of_decide_eq_true hab)
  rcases sorted_endpoint pw hk ((allPos_perm perm).mpr pos) sorted
      (by rw [density_perm perm]; exact fit) with ok | eq
  · exact .inl ((feasible_perm perm).mp ok)
  · exact .inr (eq ▸ perm.symm)

/-- Every positive instance strictly below the threshold admits k visits. -/
theorem below_threshold (pw : PinwheelBounds) {k : Nat} (hk : 54 ≤ k)
    {ds : List Nat} (pos : AllPos ds) (lt : density ds < threshold k) : Feasible k ds := by
  rcases classification pw hk pos (Rat.le_of_lt lt) with ok | perm
  · exact ok
  · rw [density_perm perm, bad, density_four_task_boundary] at lt
    exact (Rat.lt_irrefl lt).elim

/-- The visit-date counterpart of the exact-length word in Agda. Each task
already has exactly k visits in a Schedule, and no day is shared. -/
theorem feasible_iff_packed {k : Nat} {ds : List Nat} :
    Feasible k ds ↔ ∃ S : Schedule k ds, ∀ t, S.UsedDay t ↔ 1 ≤ t ∧ t ≤ k * ds.length := by
  constructor
  · rintro ⟨S⟩
    obtain ⟨T, hc⟩ := exists_compact_schedule S
    have total : TwoVisits.totalQuota (ds := ds) (fun _ => k) = k * ds.length := by
      rw [TwoVisits.totalQuota, List.map_const', List.sum_replicate_nat,
          List.length_finRange, Nat.mul_comm]
    refine ⟨T, fun t => ?_⟩
    rw [← total]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨validVisits_pos (T.valid i) t hi, TwoVisits.compact_visit_le_totalQuota T hc i t hi⟩
    · exact fun h => ThreeVisits.compact_used_all T hc h.1 h.2
  · rintro ⟨S, _⟩
    exact ⟨S⟩

theorem below_threshold_packed (pw : PinwheelBounds) {k : Nat} (hk : 54 ≤ k)
    {ds : List Nat} (pos : AllPos ds) (lt : density ds < threshold k) :
    ∃ S : Schedule k ds, ∀ t, S.UsedDay t ↔ 1 ≤ t ∧ t ≤ k * ds.length :=
  feasible_iff_packed.mp (below_threshold pw hk pos lt)

def Guarantee (k : Nat) (q : Rat) : Prop :=
  ∀ ds : List Nat, AllPos ds → density ds ≤ q → Feasible k ds

/-- The obstruction direction needs no perpetual scheduling assumptions. -/
theorem guarantee_lt {k : Nat} (hk : 2 ≤ k) {q : Rat} (h : Guarantee k q) :
    q < threshold k := by
  obtain ⟨ds, pos, cost, no⟩ := upper_bound hk
  exact Rat.not_le.mp (fun le => no (h ds pos (by rw [cost]; exact le)))

/-- The rational uniform guarantee has an open upper endpoint. -/
theorem sharp_threshold (pw : PinwheelBounds) {k : Nat} (hk : 54 ≤ k) (q : Rat) :
    Guarantee k q ↔ q < threshold k := by
  refine ⟨guarantee_lt (by omega), ?_⟩
  intro lt ds pos fit
  exact below_threshold pw hk pos (Rat.not_le.mp
    (fun h => Rat.not_le.mpr lt (Rat.le_trans h fit)))

/-- Through the endpoint, exactly the permutations of the four-task witness fail. -/
theorem unique_obstruction (pw : PinwheelBounds) {k : Nat} (hk : 54 ≤ k)
    {ds : List Nat} (pos : AllPos ds) (fit : density ds ≤ threshold k) :
    ¬ Feasible k ds ↔ ds.Perm (bad k) := by
  constructor
  · exact fun no => (classification pw hk pos fit).resolve_left no
  · exact fun perm ok => four_task_infeasible_boundary (k := k) (by omega)
      ((feasible_perm perm).mp ok)

end Pinwheel.KVisits
