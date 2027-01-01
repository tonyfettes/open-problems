import Pinwheel.KVisits.IsolationTable

namespace Pinwheel.KVisits

theorem isolation (pw : PinwheelBounds) {ds : List Nat}
    (pos : AllPos ds) (ord : Sorted ds) (fit : density ds ≤ threshold 54)
    (nc : Noncore ds) : PerpetualFeasible ds := by
  cases ds with
  | nil => exact perpetualFeasible_nil
  | cons e es =>
    have ep := (allPos_cons.mp pos).1
    obtain ⟨ge, sorted⟩ := List.pairwise_cons.mp ord
    match e with
    | 0 => omega
    | 1 =>
      have h := Rat.le_trans (member_cost (List.mem_cons_self (a := 1) (l := es))) fit
      exact (Rat.not_le.mpr (by decide +kernel) h).elim
    | 2 => exact Isolation.at2_from2 pw es sorted ge fit nc
    | 3 => exact Isolation.at3_from3 pw es sorted ge fit nc
    | n+4 =>
      apply pw.seventeenTwentieths _ _ (Rat.le_trans fit (by decide +kernel))
      intro d hd
      rcases List.mem_cons.mp hd with rfl | h
      · omega
      · have := ge d h; omega

end Pinwheel.KVisits
