import Pinwheel.KVisits.Append
import Pinwheel.KVisits.Template

namespace Pinwheel.KVisits

def prefix3479 : List Nat := [3,4,7,9]

/- Rotate ABDABC so that A occupies the positive multiples of three.
After its first k visits these days are available to the tail. -/
private def frame : Pattern := ⟨2, [4,1,2,3,1]⟩

private def coreSchedule : PerpetualSchedule prefix3479 where
  cal t := if h : frame.slot t - 1 < prefix3479.length then some ⟨_, h⟩ else none
  window i s := by
    have cert : ∀ j : Fin prefix3479.length,
        0 < frame.guaranteed (j.val+1) prefix3479[j] := by decide +kernel
    obtain ⟨t, l, u, hit, _⟩ := frame.locate (i.val+1) s prefix3479[i] 0
      (Nat.lt_of_lt_of_le (cert i) (frame.lower _ _ _))
    exact ⟨t, l, u, by simp [hit, i.isLt]⟩

theorem prefix3479_perpetual : PerpetualFeasible prefix3479 := ⟨coreSchedule⟩

private theorem visit_bound {d t p : Nat} {vs : List Nat}
    (h : ValidVisitsFrom p d vs) (ht : t ∈ vs) : t ≤ p + d * vs.length := by
  induction vs generalizing p with
  | nil => cases ht
  | cons x xs ih =>
    rcases h with ⟨_, hx, tail⟩
    rw [List.length_cons, Nat.mul_succ]
    rcases List.mem_cons.mp ht with rfl | hm
    · omega
    · have := ih tail hm; omega

private theorem released (k u : Nat) (hu : 0 < u) :
    ¬ (coreSchedule.toSchedule k).UsedDay (3 * (k+u)) := by
  rintro ⟨i, hi⟩
  obtain ⟨t, eq, cal⟩ := extractVisits_cal coreSchedule i 0 k _ hi
  have hit : frame.slot t = 1 := by
    have phases : t % 6 = 2 ∨ t % 6 = 5 := by omega
    unfold Pattern.slot
    change [2,4,1,2,3,1][t % 6]'(by simp; omega) = 1
    rcases phases with h | h <;> simp [h]
  change (if h : frame.slot t - 1 < prefix3479.length then some ⟨_, h⟩ else none) =
    some i at cal
  have ei : i = ⟨0, by decide⟩ := by
    simp [hit, prefix3479] at cal
    exact Option.some.inj cal.symm
  have bound := visit_bound ((coreSchedule.toSchedule k).valid i) hi
  rw [(coreSchedule.toSchedule k).length_eq, ei] at bound
  change 3 * (k+u) ≤ 0 + 3 * k at bound
  omega

private theorem lift_released {k d : Nat} {vs : List Nat}
    (h : ValidVisits (d / 3 - k) vs) :
    ValidVisits d (vs.map (fun u => 3 * (k+u))) := by
  have aux : ∀ {p : Nat} {xs : List Nat}, ValidVisitsFrom p (d / 3 - k) xs →
      ValidVisitsFrom (3 * (k+p)) d (xs.map (fun u => 3 * (k+u))) := by
    intro p xs
    induction xs generalizing p with
    | nil => exact fun _ => trivial
    | cons t ts ih =>
      rintro ⟨hlt, hle, tail⟩
      exact ⟨by dsimp; omega, by dsimp; omega, ih tail⟩
  cases vs with
  | nil => trivial
  | cons t ts =>
    rcases h with ⟨hlt, hle, tail⟩
    exact ⟨by dsimp; omega, by dsimp; omega, aux tail⟩

private theorem tail_cap {k j b : Nat} {ts : List Nat} (hj : 0 < j) (hjk : j ≤ k)
    (test : threshold j ≤ density prefix3479 + 1 / (b : Rat))
    (fit : density (prefix3479 ++ ts) ≤ threshold k) : density ts ≤ 1 / (b : Rat) := by
  rw [density_append] at fit
  exact (Rat.add_le_add_left (c := density prefix3479)).mp
    (Rat.le_trans fit (Rat.le_trans (threshold_anti hj hjk) test))

/-- Use the smallest quota of each band to lower-bound all physical
deadlines, and the largest quota to bound the cost of the initial delay. -/
private theorem release_ratio {k d : Nat} {ts : List Nat} (hk : 54 ≤ k)
    (fit : density (prefix3479 ++ ts) ≤ threshold k) (hd : d ∈ ts) (dp : 0 < d) :
    d ≤ 64 * (d / 3 - k) := by
  have lower {j b : Nat} (hj : 0 < j) (hb : 0 < b) (le : j ≤ k)
      (test : threshold j ≤ density prefix3479 + 1 / (b : Rat)) : b ≤ d :=
    cost_floor hb (tail_cap hj le test fit) hd dp
  by_cases h : k < 59
  · have := lower (by decide) (b := 189) (by decide) hk (by decide +kernel)
    omega
  by_cases h' : k < 66
  · have := lower (j := 59) (b := 216) (by decide) (by decide) (by omega) (by decide +kernel)
    omega
  by_cases h'' : k < 78
  · have := lower (j := 66) (b := 276) (by decide) (by decide) (by omega) (by decide +kernel)
    omega
  by_cases h''' : k < 126
  · have := lower (j := 78) (b := 408) (by decide) (by decide) (by omega) (by decide +kernel)
    omega
  have zero : density ts ≤ 0 := by
    rw [density_append] at fit
    apply (Rat.add_le_add_left (c := density prefix3479)).mp
    exact Rat.le_trans fit (Rat.le_trans (threshold_anti (j := 126) (by decide)
      (by omega)) (by decide +kernel))
  have pos : (0 : Rat) < 1 / d := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr dp)
  exact (Rat.not_le.mpr pos (Rat.le_trans (member_cost hd) zero)).elim

theorem exceptional_tail (pw : PinwheelBounds) {k : Nat} (hk : 54 ≤ k)
    {ts : List Nat} (pos : AllPos ts) (fit : density (prefix3479 ++ ts) ≤ threshold k) :
    Feasible k (prefix3479 ++ ts) := by
  let f := fun d : Nat => d / 3 - k
  have ratio (d) (hd : d ∈ ts) : d ≤ 64 * f d := release_ratio hk fit hd (pos d hd)
  have hp (d) (hd : d ∈ ts) : 0 < f d := by have := ratio d hd; have := pos d hd; omega
  apply append_on_stream (coreSchedule.toSchedule k) f (fun u => 3 * (k+u))
    (by intro u v h; omega) (released k) lift_released
  apply perpetualFeasible_implies_feasible
  apply pw.fiveSixths
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hp d hd
  · have cap := tail_cap (b := 189) (by decide) hk (by decide +kernel) fit
    have comp := compressed_density (a := 64) (b := 1) (f := f) (by decide) pos hp
      (fun d hd => by rw [Nat.mul_one, Nat.mul_comm]; exact ratio d hd)
    exact Rat.le_trans comp (Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left cap (by decide +kernel)) (by decide +kernel))

end Pinwheel.KVisits
