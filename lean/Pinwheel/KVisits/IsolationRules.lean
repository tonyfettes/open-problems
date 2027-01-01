import Pinwheel.KVisits.Template

namespace Pinwheel.KVisits

def Noncore (ds : List Nat) : Prop :=
  (∀ ts, ds ≠ 2 :: 3 :: ts) ∧
  (∀ ts, ds ≠ 3 :: 4 :: 4 :: ts) ∧
  (∀ ts, ds ≠ 3 :: 4 :: 7 :: 9 :: ts)

namespace Isolation

/-- The part of the isolation proof with a fixed prefix and a lower bound
on every remaining deadline. The budget is 5/6 + 1/108. -/
def Branch (xs : List Nat) (lo : Nat) : Prop :=
  ∀ ts : List Nat, Sorted ts → (∀ d ∈ ts, lo ≤ d) →
    density (xs ++ ts) ≤ threshold 54 → Noncore (xs ++ ts) →
    PerpetualFeasible (xs ++ ts)

theorem splitNext {xs : List Nat} {lo : Nat}
    (eq : Branch (xs ++ [lo]) lo) (gt : Branch xs (lo+1)) : Branch xs lo := by
  intro ts ord ge
  cases ts with
  | nil => exact gt [] ord (by simp)
  | cons e es =>
    obtain ⟨emin, sorted⟩ := List.pairwise_cons.mp ord
    have le := ge e (by simp)
    by_cases h : lo = e
    · subst e
      simpa only [List.append_assoc, List.singleton_append] using eq es sorted emin
    · apply gt _ ord
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · omega
      · have := emin d hd; omega

theorem skip {xs : List Nat} {lo last : Nat} (lp : 0 < lo)
    (over : threshold 54 < density xs + 1 / (last : Rat))
    (next : Branch xs (last+1)) : Branch xs lo := by
  intro ts ord ge fit
  apply next ts ord _ fit
  intro d hd
  apply Nat.lt_of_not_ge
  intro low
  rw [density_append] at fit
  exact Rat.not_le.mpr over (Rat.le_trans
    (Rat.add_le_add_left.mpr (Rat.le_trans
      (rat_inv_nat_anti (Nat.lt_of_lt_of_le lp (ge d hd)) low) (member_cost hd))) fit)

inductive Bound where
  | classic
  | minimumFour

def Bound.floor : Bound → Nat
  | .classic => 1
  | .minimumFour => 4

def Bound.cap : Bound → Rat
  | .classic => 5 / 6
  | .minimumFour => 17 / 20

theorem Bound.apply (th : Bound) (pw : PinwheelBounds) (ds : List Nat) :
    (∀ d ∈ ds, th.floor ≤ d) → density ds ≤ th.cap → PerpetualFeasible ds := by
  cases th with
  | classic => exact pw.fiveSixths ds
  | minimumFour => exact pw.seventeenTwentieths ds

/-- The word reserves xs. Pay for es exactly in free slots, then use a/b
as a uniform compression bound for the unknown remainder. -/
abbrev Certificate (th : Bound) (p : Pattern) (xs es : List Nat) (lo a b : Nat) : Prop :=
  (∀ i : Fin xs.length, 0 < p.guaranteed (i.val+1) xs[i]) ∧
  0 < lo ∧ 0 < b ∧
  p.period * b ≤ p.free p.period * a ∧
  (∀ j : Fin p.period, (lo+j.val) * b ≤ p.free (lo+j.val) * a) ∧
  th.floor ≤ p.free lo ∧
  (∀ d ∈ es.map p.free, th.floor ≤ d) ∧
  density (es.map p.free) + (a : Rat) / b * (threshold 54 - density (xs ++ es)) ≤ th.cap

theorem leaf (pw : PinwheelBounds) (th : Bound) (p : Pattern)
    (xs es : List Nat) (lo a b : Nat) (cert : Certificate th p xs es lo a b) :
    Branch (xs ++ es) lo := by
  obtain ⟨core, lp, bp, per, base, fl, paid, budget⟩ := cert
  intro ts _ ge fit _
  rw [density_append, Rat.add_comm] at fit
  have cap := Rat.add_le_iff_le_sub.mp fit
  have floor (d) (hd : d ∈ ts) := Nat.le_trans fl (p.free_mono (ge d hd))
  have fp : 0 < th.floor := by cases th <;> decide
  have comp := compressed_density (f := p.free) (a := a) bp
    (show AllPos ts from fun d hd => Nat.lt_of_lt_of_le lp (ge d hd))
    (fun d hd => Nat.lt_of_lt_of_le fp (floor d hd))
    (fun d hd => p.all_widths per base d (ge d hd))
  rw [List.append_assoc]
  apply p.lift core
  rw [List.map_append]
  apply th.apply pw
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact paid d h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact floor e he
  · rw [density_append]
    have nn : 0 ≤ (a : Rat) / b := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr bp)))
    exact Rat.le_trans (Rat.add_le_add_left.mpr
      (Rat.le_trans comp (Rat.mul_le_mul_of_nonneg_left cap nn))) budget

end Isolation
end Pinwheel.KVisits
