import Pinwheel.KVisits.Scale
import Pinwheel.TwoVisits.Calendar

namespace Pinwheel.KVisits

private theorem shift_valid {L d : Nat} {vs : List Nat} (h : ValidVisits (d - L) vs) :
    ValidVisits d (vs.map (L + ·)) := by
  have aux : ∀ {p : Nat} {xs : List Nat}, ValidVisitsFrom p (d - L) xs →
      ValidVisitsFrom (L + p) d (xs.map (L + ·)) := by
    intro p xs
    induction xs generalizing p with
    | nil => exact fun _ => trivial
    | cons t ts ih =>
      rintro ⟨hlt, hle, htail⟩
      exact ⟨by dsimp; omega, by dsimp; omega, ih htail⟩
  cases vs with
  | nil => trivial
  | cons t ts =>
    rcases h with ⟨hlt, hle, htail⟩
    exact ⟨by dsimp; omega, by dsimp; omega, aux htail⟩

/-- Combine a core with a tail scheduled on an injective stream of unused days. -/
theorem append_on_stream {k : Nat} {xs ys : List Nat} (X : Schedule k xs)
    (f date : Nat → Nat) (inj : ∀ {u v}, date u = date v → u = v)
    (free : ∀ u, 0 < u → ¬ X.UsedDay (date u))
    (lift : ∀ {d vs}, ValidVisits (f d) vs → ValidVisits d (vs.map date))
    (hy : Feasible k (ys.map f)) : Feasible k (xs ++ ys) := by
  obtain ⟨Y⟩ := hy
  let idx (i : Fin (xs ++ ys).length) (hi : ¬ i.val < xs.length) :
      Fin (ys.map f).length :=
    ⟨i.val - xs.length, by rw [List.length_map]; have := i.isLt; simp at this; omega⟩
  refine ⟨{
    visits := fun i => if h : i.val < xs.length then X.visits ⟨i.val, h⟩
      else (Y.visits (idx i h)).map date
    length_eq := fun i => by
      split
      · exact X.length_eq _
      · rw [List.length_map, Y.length_eq]
    valid := fun i => by
      change ValidVisits ((xs ++ ys)[i.val]) _
      split
      · rename_i h
        rw [List.getElem_append_left h]
        exact X.valid ⟨i.val, h⟩
      · rename_i h
        rw [List.getElem_append_right (Nat.le_of_not_lt h)]
        have v := Y.valid (idx i h)
        change ValidVisits ((ys.map f)[(idx i h).val]) _ at v
        rw [List.getElem_map] at v
        exact lift v
    disjoint := fun i j t => by
      split <;> split
      · intro hi hj
        have e := congrArg Fin.val (X.disjoint _ _ t hi hj)
        exact Fin.ext e
      · rename_i _ h
        intro hi hj
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hj
        exact (free u (validVisits_pos (Y.valid (idx j h)) u hu) ⟨_, hi⟩).elim
      · rename_i h _
        intro hi hj
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
        exact (free u (validVisits_pos (Y.valid (idx i h)) u hu) ⟨_, hj⟩).elim
      · intro hi hj
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
        obtain ⟨v, hv, eq⟩ := List.mem_map.mp hj
        have : v = u := inj eq
        subst v
        have he := congrArg Fin.val (Y.disjoint _ _ u hu hv)
        simp only [idx] at he
        exact Fin.ext (by omega)
  }⟩

/-- Compact the prefix, then translate a schedule for the shortened tail.
The two date ranges are disjoint even when some deadlines coincide. -/
theorem append_shrunk {k L : Nat} {xs ys : List Nat}
    (hx : Feasible k xs) (hlen : k * xs.length ≤ L)
    (hy : Feasible k (ys.map (· - L))) : Feasible k (xs ++ ys) := by
  obtain ⟨X₀⟩ := hx
  obtain ⟨X, hc⟩ := exists_compact_schedule X₀
  have bound (i) (t) (ht : t ∈ X.visits i) : t ≤ L := by
    have h := TwoVisits.compact_visit_le_totalQuota X hc i t ht
    rw [TwoVisits.totalQuota, List.map_const', List.sum_replicate_nat,
        List.length_finRange, Nat.mul_comm] at h
    exact Nat.le_trans h hlen
  apply append_on_stream X (· - L) (L + ·) (fun h => Nat.add_left_cancel h) _ shift_valid hy
  rintro u hu ⟨i, hi⟩
  have := bound i _ hi
  omega

/-- A tail of density at most 1/108 fits after a prefix of length L if
every shortened deadline retains at least a sixteenth of its value. -/
theorem append_tail (pw : PinwheelBounds) {k L gap : Nat} {xs ys : List Nat}
    (hx : Feasible k xs) (hlen : k * xs.length ≤ L)
    (cap : density ys ≤ 1 / 108) (gp : 0 < gap) (spare : L ≤ 15 * gap)
    (space : ∀ d ∈ ys, L + gap ≤ d) : Feasible k (xs ++ ys) := by
  have pos : AllPos ys := fun d hd => by have := space d hd; omega
  have hp : ∀ d ∈ ys, 0 < d - L := fun d hd => by have := space d hd; omega
  apply append_shrunk hx hlen
  apply perpetualFeasible_implies_feasible
  apply pw.fiveSixths
  · intro x hx'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx'
    exact hp d hd
  · have h := compressed_density (a := 16) (b := 1) (f := (· - L)) (by decide)
      pos hp (fun d hd => by have := space d hd; omega)
    exact Rat.le_trans h (Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left cap (by decide +kernel)) (by decide +kernel))

end Pinwheel.KVisits
