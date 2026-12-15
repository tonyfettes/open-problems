import Pinwheel.Basic
import Pinwheel.Density
import Pinwheel.Schedule

namespace Pinwheel.TwoVisits

/-- Pigeonhole principle for `Fin`: there is no injective map `Fin (d + 1) → Fin d`. -/
private theorem no_inj_fin_succ {d : Nat} (f : Fin (d + 1) → Fin d)
    (hinj : ∀ i j, f i = f j → i = j) : False := by
  induction d with
  | zero => exact Fin.elim0 (f ⟨0, Nat.succ_pos 0⟩)
  | succ d ih =>
    -- Let `last = f ⟨d + 1, _⟩`. Map `i : Fin (d + 1)` into `Fin d` by collapsing `last`.
    let last := f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
    let g : Fin (d + 1) → Fin d := fun i =>
      let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      if h : y.val < last.val then
        ⟨y.val, by omega⟩
      else
        ⟨y.val - 1, by
          have hne : y ≠ last := fun heq => by
            have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ heq
            have hval := congrArg Fin.val this
            simp at hval
            omega
          have hval_ne : y.val ≠ last.val := fun h' => hne (Fin.ext h')
          omega⟩
    apply ih g
    intro i j hij
    have hval := congrArg Fin.val hij
    dsimp only [g] at hval
    have hne_i : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ last.val := by
      intro h'
      have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ (Fin.ext h')
      have := congrArg Fin.val this
      simp at this
      omega
    have hne_j : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ last.val := by
      intro h'
      have := hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ (Fin.ext h')
      have := congrArg Fin.val this
      simp at this
      omega
    have hfeq : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
      split at hval <;> split at hval <;> simp at hval <;> omega
    have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.ext hfeq)
    exact Fin.ext (by simpa using congrArg Fin.val this)

/-- `d + 1` tasks with deadline `d` cannot all receive even a single visit in time,
so they are infeasible for every `k ≥ 1`. -/
theorem not_feasible_replicate_succ (k d : Nat) (hk : 1 ≤ k) :
    ¬ Feasible k (List.replicate (d + 1) d) := by
  rintro ⟨S⟩
  have hlen : (List.replicate (d + 1) d).length = d + 1 := List.length_replicate
  -- Extract the first visit of each task `i : Fin (d + 1)` as an element of `Fin d`.
  let firstDay (i : Fin (d + 1)) : Fin d :=
    let idx : Fin (List.replicate (d + 1) d).length := i.cast hlen.symm
    have hpos : 0 < (S.visits idx).length := by
      rw [S.length_eq idx]; omega
    let a := (S.visits idx)[0]'hpos
    have ha_bounds : 0 < a ∧ a ≤ d := by
      have hv := S.valid idx
      cases hvs : S.visits idx with
      | nil => rw [hvs] at hpos; simp at hpos
      | cons x xs =>
        rw [hvs] at hv
        rcases hv with ⟨h1, h2, _⟩
        have hget : (List.replicate (d + 1) d)[idx] = d := by simp
        rw [hget] at h2
        have hax : a = x := by simp [a, hvs]
        rw [hax]
        omega
    ⟨a - 1, by omega⟩
  apply no_inj_fin_succ firstDay
  intro i j hij
  let idx_i : Fin (List.replicate (d + 1) d).length := i.cast hlen.symm
  let idx_j : Fin (List.replicate (d + 1) d).length := j.cast hlen.symm
  have hpos_i : 0 < (S.visits idx_i).length := by rw [S.length_eq idx_i]; omega
  have hpos_j : 0 < (S.visits idx_j).length := by rw [S.length_eq idx_j]; omega
  have hval := congrArg Fin.val hij
  dsimp only [firstDay] at hval
  have hmem_i : (S.visits idx_i)[0]'hpos_i ∈ S.visits idx_i := List.getElem_mem hpos_i
  have hmem_j : (S.visits idx_j)[0]'hpos_j ∈ S.visits idx_j := List.getElem_mem hpos_j
  have hgt_i : 0 < (S.visits idx_i)[0]'hpos_i := validVisits_pos (S.valid idx_i) _ hmem_i
  have hgt_j : 0 < (S.visits idx_j)[0]'hpos_j := validVisits_pos (S.valid idx_j) _ hmem_j
  have heq_day : (S.visits idx_i)[0]'hpos_i = (S.visits idx_j)[0]'hpos_j := by
    change (S.visits idx_i)[0]'hpos_i - 1 = (S.visits idx_j)[0]'hpos_j - 1 at hval
    omega
  have hidx_eq : idx_i = idx_j := S.disjoint idx_i idx_j _ hmem_i (heq_day ▸ hmem_j)
  exact Fin.ext (by simpa [idx_i, idx_j] using congrArg Fin.val hidx_eq)

/-- Classic 2-Visits obstruction: `d + 1` tasks with deadline `d` admit no 2-visit schedule. -/
theorem overload (d : Nat) : ¬ Feasible 2 (List.replicate (d + 1) d) :=
  not_feasible_replicate_succ 2 d (by omega)

/-- The density of `d + 1` tasks of deadline `d` is `(d + 1) / d`. -/
theorem density_replicate_succ (d : Nat) :
    density (List.replicate (d + 1) d) = ((d + 1 : Nat) : Rat) / (d : Rat) := by
  rw [density_replicate, Rat.div_def, Rat.div_def, Rat.one_mul]

/-- Sharp upper bound for 2-Visits (`θ₂ ≤ 1`): for every rational `r > 1`, there exists
a positive-deadline instance with `1 < density ds ≤ r` that admits no 2-visit schedule. -/
theorem upper_bound {r : Rat} (hr : 1 < r) :
    ∃ ds : List Nat, AllPos ds ∧ 1 < density ds ∧ density ds ≤ r ∧ ¬ Feasible 2 ds := by
  let d := r.den
  have hd_pos : 0 < d := r.den_pos
  let ds := List.replicate (d + 1) d
  refine ⟨ds, ?_, ?_, ?_, overload d⟩
  · intro x hx
    rw [List.mem_replicate] at hx
    rw [hx.2]
    exact hd_pos
  · rw [density_replicate_succ]
    have hd' : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd_pos
    have hd_ne : (d : Rat) ≠ 0 := rat_natCast_ne_zero hd_pos
    have hlt : (d : Rat) < ((d + 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self d)
    have hmul := Rat.mul_lt_mul_of_pos_right hlt (Rat.inv_pos.mpr hd')
    rw [Rat.mul_inv_cancel (d : Rat) hd_ne] at hmul
    rwa [Rat.div_def]
  · rw [density_replicate_succ]
    have hr_eq : r = (r.num : Rat) / (d : Rat) :=
      (Rat.mkRat_self r).symm.trans (Rat.mkRat_eq_div r.num d)
    have hd' : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd_pos
    have hd_ne : (d : Rat) ≠ 0 := rat_natCast_ne_zero hd_pos
    have hnum_gt : (d : Int) < r.num := by
      have h1 : (1 : Rat) * (d : Rat) < r * (d : Rat) :=
        Rat.mul_lt_mul_of_pos_right hr hd'
      rw [Rat.one_mul, hr_eq, Rat.div_mul_cancel hd_ne, ← Rat.intCast_natCast d] at h1
      exact Rat.intCast_lt_intCast.mp h1
    have hnum_ge : ((d + 1 : Nat) : Int) ≤ r.num := by omega
    have hnum_ge_rat : ((d + 1 : Nat) : Rat) ≤ (r.num : Rat) := by
      rw [← Rat.intCast_natCast (d + 1)]
      exact Rat.intCast_le_intCast.mpr hnum_ge
    rw [hr_eq, Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right hnum_ge_rat (Rat.le_of_lt (Rat.inv_pos.mpr hd'))

end Pinwheel.TwoVisits
