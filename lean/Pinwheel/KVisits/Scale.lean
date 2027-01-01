import Pinwheel.Calendar
import Pinwheel.Density

namespace Pinwheel.KVisits

/-- The two perpetual scheduling inputs, as in KVisits.Density in Agda. -/
structure PinwheelBounds : Prop where
  fiveSixths : ∀ ds, AllPos ds → density ds ≤ 5 / 6 → PerpetualFeasible ds
  seventeenTwentieths : ∀ ds, (∀ d ∈ ds, 4 ≤ d) →
    density ds ≤ 17 / 20 → PerpetualFeasible ds

/-- Space needed before the tail, with or without one extra task. -/
structure Scale (k : Nat) where
  m : Nat
  gap : Nat
  mPos : 0 < m
  gapPos : 0 < gap
  isolated : 108 ≤ boundary k
  budget : 4 * m ≤ boundary k
  three : k * 3 + gap ≤ 7 * m
  four : k * 4 + gap ≤ 9 * m
  spare : k * 4 ≤ 15 * gap

/-- Closed form of the Agda two-step recurrence, including the tight odd quotas. -/
def geometry {k : Nat} (hk : 54 ≤ k) : Scale k where
  m := k / 2
  gap := k / 2 - 4
  mPos := by omega
  gapPos := by omega
  isolated := by unfold boundary; omega
  budget := by unfold boundary; omega
  three := by omega
  four := by omega
  spare := by omega

theorem threshold_anti {j k : Nat} (hj : 0 < j) (h : j ≤ k) :
    threshold k ≤ threshold j :=
  Rat.add_le_add_left.mpr (rat_inv_nat_anti (boundary_pos hj) (boundary_mono h))

theorem member_cost {ds : List Nat} {d : Nat} (hd : d ∈ ds) :
    (1 : Rat) / d ≤ density ds := by
  induction ds with
  | nil => cases hd
  | cons e es ih =>
    rw [density_cons]
    rcases List.mem_cons.mp hd with rfl | h
    · simpa only [Rat.add_zero] using
        (Rat.add_le_add_left (c := (1 : Rat) / d)).mpr (density_nonneg es)
    · exact Rat.le_trans (ih h) (by
        simpa only [Rat.zero_add] using
          (Rat.add_le_add_right (c := density es)).mpr (rat_inv_nat_nonneg e))

theorem cost_floor {ds : List Nat} {b d : Nat} (hb : 0 < b)
    (cap : density ds ≤ 1 / (b : Rat)) (hd : d ∈ ds) (dp : 0 < d) : b ≤ d := by
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (member_cost hd) cap)
    (Rat.le_of_lt (Rat.mul_pos (Rat.natCast_pos.mpr dp) (Rat.natCast_pos.mpr hb)))
  rw [← Rat.mul_assoc, Rat.div_mul_cancel (rat_natCast_ne_zero dp), Rat.one_mul,
      Rat.mul_comm (d : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (rat_natCast_ne_zero hb),
      Rat.one_mul] at h
  exact Rat.natCast_le_natCast.mp h

theorem density_pos {e : Nat} (he : 0 < e) (ds : List Nat) :
    0 < density (e :: ds) := by
  refine Rat.not_le.mp (fun h => Rat.not_le.mpr ?_ (Rat.le_trans
    (member_cost (show e ∈ e :: ds by simp)) h))
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr he)

/-- Density after compressing each deadline, given a uniform ratio bound.
Used for both shifted finite tails and periodic free slots. -/
theorem compressed_density {f : Nat → Nat} {a b : Nat} (hb : 0 < b)
    {ds : List Nat} (pos : AllPos ds) (pos' : ∀ d ∈ ds, 0 < f d)
    (ratio : ∀ d ∈ ds, d * b ≤ f d * a) :
    density (ds.map f) ≤ (a : Rat) / b * density ds := by
  induction ds with
  | nil => simp [Rat.mul_zero]
  | cons d ds ih =>
    have hd := pos d (by simp)
    have hf := pos' d (by simp)
    have one : (1 : Rat) / f d ≤ (a : Rat) / b * (1 / d) := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hd)
      rw [Rat.mul_assoc ((a : Rat) / b), Rat.div_mul_cancel (rat_natCast_ne_zero hd),
          Rat.mul_one]
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hb)
      rw [Rat.div_mul_cancel (rat_natCast_ne_zero hb), Rat.mul_assoc]
      apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hf)
      rw [← Rat.mul_assoc, Rat.mul_comm (f d : Rat) (1 / _),
          Rat.div_mul_cancel (rat_natCast_ne_zero hf), Rat.one_mul,
          ← Rat.natCast_mul, ← Rat.natCast_mul]
      exact Rat.natCast_le_natCast.mpr (ratio d (by simp))
    rw [List.map_cons, density_cons, density_cons, Rat.mul_add]
    exact Rat.le_trans (Rat.add_le_add_right.mpr one)
      (Rat.add_le_add_left.mpr (ih (allPos_cons.mp pos).2
        (fun x hx => pos' x (List.mem_cons_of_mem _ hx))
        (fun x hx => ratio x (List.mem_cons_of_mem _ hx))))

end Pinwheel.KVisits
