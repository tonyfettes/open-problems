import Pinwheel.KVisits.Append
import Pinwheel.KVisits.Pair
import Pinwheel.KVisits.FourTask

namespace Pinwheel.KVisits

def bad (k : Nat) : List Nat := [3,4,4,boundary k]

def Outcome (k : Nat) (ds : List Nat) : Prop := Feasible k ds ∨ ds = bad k

theorem drop_core {k : Nat} {xs ys : List Nat} (cost : density xs = 5 / 6)
    (fit : density (xs ++ ys) ≤ threshold k) :
    density ys ≤ 1 / (boundary k : Rat) := by
  rw [density_append, cost, threshold] at fit
  exact Rat.add_le_add_left.mp fit

private theorem cancel_scale (n m : Nat) (hm : 0 < m) :
    (1 : Rat) / (↑(n * m) : Rat) * m = 1 / (n : Rat) := by
  rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
      Rat.inv_mul_rev, Rat.mul_comm (↑m : Rat)⁻¹, Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_natCast_ne_zero hm), Rat.mul_one]

theorem collision {m : Nat} (hm : 0 < m) :
    (1 : Rat) / ↑(4*m) < 1 / ↑(7*m) + 1 / ↑(9*m) := by
  apply (Rat.mul_lt_mul_right (Rat.natCast_pos.mpr hm)).mp
  rw [Rat.add_mul, cancel_scale _ _ hm, cancel_scale _ _ hm, cancel_scale _ _ hm]
  decide +kernel

/-- Paying for one short extra task forces all the others past 9m. -/
theorem separate {k e : Nat} {ds : List Nat} (s : Scale k)
    (he : 0 < e) (short : e ≤ 7*s.m)
    (cap : density (e :: ds) ≤ 1 / (boundary k : Rat))
    {d : Nat} (hd : d ∈ ds) (dp : 0 < d) : 9*s.m < d := by
  have hm := s.mPos
  apply Nat.lt_of_not_ge
  intro low
  apply Rat.not_le.mpr (collision hm)
  exact Rat.le_trans (Rat.add_le_add_right.mpr (rat_inv_nat_anti he short))
    (Rat.le_trans (Rat.add_le_add_left.mpr
      (Rat.le_trans (rat_inv_nat_anti dp low) (member_cost hd)))
      (Rat.le_trans cap (rat_inv_nat_anti (by omega) s.budget)))

theorem core_tail (pw : PinwheelBounds) {k : Nat} (hk : 54 ≤ k)
    {xs ys : List Nat} (core : xs = [2,3] ∨ xs = [3,4,4])
    (pos : AllPos ys) (ord : Sorted ys) (fit : density (xs ++ ys) ≤ threshold k) :
    Outcome k (xs ++ ys) := by
  let s := geometry hk
  have cost : density xs = 5 / 6 := by rcases core with rfl | rfl <;> decide +kernel
  have base : Feasible k xs := perpetualFeasible_implies_feasible k
    (pw.fiveSixths xs (by rcases core with rfl | rfl <;> simp [AllPos]) (by rw [cost]; exact Rat.le_refl))
  have len : xs.length ≤ 3 := by rcases core with rfl | rfl <;> decide
  have cap := drop_core cost fit
  have iso := s.isolated
  have lim : density ys ≤ 1 / 108 :=
    Rat.le_trans cap (rat_inv_nat_anti (a := 108) (by decide) iso)
  cases ys with
  | nil => exact .inl (by simpa using base)
  | cons e ds =>
    obtain ⟨ep, dp⟩ := allPos_cons.mp pos
    by_cases big : 7*s.m ≤ e
    · left
      refine append_tail pw base (Nat.mul_le_mul_left k len) lim s.gapPos
        (by have := s.spare; omega) ?_
      intro d hd
      have ed : e ≤ d := by
        rcases List.mem_cons.mp hd with rfl | h
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp ord).1 d h
      have := s.three
      omega
    have le := cost_floor (by omega) cap (List.mem_cons_self) ep
    have extra : Feasible k (xs ++ [e]) ∨ (xs = [3,4,4] ∧ e = boundary k) := by
      rcases core with rfl | rfl
      · exact .inl (pair_feasible (by omega) le)
      · by_cases eq : e = boundary k
        · exact .inr ⟨rfl, eq⟩
        · exact .inl (four_task_feasible (by omega) (by omega))
    rcases extra with ok | ⟨rfl, rfl⟩
    · have rem : density ds ≤ 1 / 108 := by
        apply Rat.le_trans _ lim
        simpa only [Rat.zero_add, density_cons] using
          (Rat.add_le_add_right (c := density ds)).mpr (rat_inv_nat_nonneg e)
      left
      change Feasible k (xs ++ ([e] ++ ds))
      rw [← List.append_assoc]
      refine append_tail pw ok (Nat.mul_le_mul_left k (show (xs ++ [e]).length ≤ 4 by
        simp; omega)) rem s.gapPos s.spare ?_
      intro d hd
      exact Nat.le_trans s.four (Nat.le_of_lt (separate s ep (by omega) cap hd (dp d hd)))
    · cases ds with
      | nil => exact .inr rfl
      | cons d ds =>
        have h := (Rat.add_lt_add_left (c := (1 : Rat) / boundary k)).mpr
          (density_pos (allPos_cons.mp dp).1 ds)
        rw [Rat.add_zero] at h
        exact (Rat.not_le.mpr h cap).elim

end Pinwheel.KVisits
