import Pinwheel.Schedule

namespace Pinwheel.KVisits

/-! A direct schedule for [2,3,M]. For k = n+3 use
(AB)^n AABAXBB X^(n+2). The first X occurs on day 2k-1. -/

private def run (s step : Nat) : Nat → List Nat → List Nat
  | 0, rest => rest
  | n+1, rest => s :: run (s + step) step n rest

private theorem run_length (s step n : Nat) (rest : List Nat) :
    (run s step n rest).length = n + rest.length := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => simp only [run, List.length_cons, ih]; omega

private theorem run_mem {s step n t : Nat} {rest : List Nat}
    (ht : t ∈ run s step n rest) :
    (∃ j < n, t = s + step * j) ∨ t ∈ rest := by
  induction n generalizing s with
  | zero => exact .inr ht
  | succ n ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact .inl ⟨0, by omega, by simp⟩
    rcases ih h with ⟨j, hj, eq⟩ | h'
    · exact .inl ⟨j+1, by omega, by rw [Nat.mul_succ]; omega⟩
    · exact .inr h'

private theorem run_valid {s step n d p : Nat} {rest : List Nat}
    (first : p < s ∧ s ≤ p + d) (inc : 0 < step ∧ step ≤ d)
    (tail : ValidVisitsFrom (if n = 0 then p else s + step * n - step) d rest) :
    ValidVisitsFrom p d (run s step n rest) := by
  induction n generalizing s p with
  | zero => simpa only [run, ↓reduceIte] using tail
  | succ n ih =>
    refine ⟨first.1, first.2, ih ⟨by omega, by omega⟩ ?_⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.mul_succ] at tail
    rw [show (if n = 0 then s else s + step + step * n - step) =
        s + (step * n + step) - step by split <;> subst_vars <;> omega]
    exact tail

private theorem pair_large {k M : Nat} (hk : 3 ≤ k) (hM : boundary k ≤ M) :
    Feasible k [2, 3, M] := by
  unfold boundary at hM
  let n := k - 3
  have hk' : k = n + 3 := by omega
  let A := run 1 2 n [2*n+1, 2*n+2, 2*n+4]
  let B := run 2 2 n [2*n+3, 2*n+6, 2*n+7]
  let X := (2*n+5) :: run (2*n+8) 1 (n+2) []
  have va : ValidVisits 2 A := by
    apply run_valid (by decide) (by decide)
    simp only [ValidVisitsFrom, and_true]; split <;> omega
  have vb : ValidVisits 3 B := by
    apply run_valid (by decide) (by decide)
    simp only [ValidVisitsFrom, and_true]; split <;> omega
  have vx : ValidVisits M X := by
    exact ⟨by omega, by omega, run_valid ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ trivial⟩
  have sep (t : Nat) : (t ∈ A → t ∈ B → False) ∧
      (t ∈ A → t ∈ X → False) ∧ (t ∈ B → t ∈ X → False) := by
    have a : t ∈ A → (t ≤ 2*n ∧ t % 2 = 1) ∨ t = 2*n+1 ∨ t = 2*n+2 ∨ t = 2*n+4 := by
      intro ht
      rcases run_mem ht with ⟨j, hj, eq⟩ | h
      · omega
      · exact .inr (by simpa using h)
    have b : t ∈ B → (t ≤ 2*n ∧ t % 2 = 0) ∨ t = 2*n+3 ∨ t = 2*n+6 ∨ t = 2*n+7 := by
      intro ht
      rcases run_mem ht with ⟨j, hj, eq⟩ | h
      · omega
      · exact .inr (by simpa using h)
    have x : t ∈ X → t = 2*n+5 ∨ t ≥ 2*n+8 := by
      intro ht
      rcases List.mem_cons.mp ht with h | h
      · exact .inl h
      rcases run_mem h with ⟨j, hj, eq⟩ | h'
      · omega
      · cases h'
    exact ⟨fun ha hb => by have := a ha; have := b hb; omega,
           fun ha hx => by have := a ha; have := x hx; omega,
           fun hb hx => by have := b hb; have := x hx; omega⟩
  refine ⟨{
    visits := fun i => match i with
      | ⟨0, _⟩ => A
      | ⟨1, _⟩ => B
      | ⟨2, _⟩ => X
    length_eq := fun ⟨i, hi⟩ => by
      match i, hi with
      | 0, _ | 1, _ | 2, _ => simp only [A, B, X, run_length, List.length_cons, List.length_nil]; omega
    valid := fun ⟨i, hi⟩ => by
      match i, hi with
      | 0, _ => exact va
      | 1, _ => exact vb
      | 2, _ => exact vx
    disjoint := fun ⟨i, hi⟩ ⟨j, hj⟩ t h g => by
      obtain ⟨ab, ax, bx⟩ := sep t
      match i, hi, j, hj with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
      | 0, _, 1, _ => exact (ab h g).elim
      | 1, _, 0, _ => exact (ab g h).elim
      | 0, _, 2, _ => exact (ax h g).elim
      | 2, _, 0, _ => exact (ax g h).elim
      | 1, _, 2, _ => exact (bx h g).elim
      | 2, _, 1, _ => exact (bx g h).elim
  }⟩

/-- Unlike the [3,4,4] core, [2,3] can accommodate a task at the boundary. -/
theorem pair_feasible {k M : Nat} (hk : 2 ≤ k) (hM : boundary k ≤ M) :
    Feasible k [2, 3, M] := by
  by_cases large : 3 ≤ k
  · exact pair_large large hM
  have eq : k = 2 := by omega
  subst k
  change 4 ≤ M at hM
  -- ABAXBX
  refine ⟨{
    visits := fun i => match i with
      | ⟨0, _⟩ => [1, 3]
      | ⟨1, _⟩ => [2, 5]
      | ⟨2, _⟩ => [4, 6]
    length_eq := fun ⟨i, hi⟩ => by
      match i, hi with
      | 0, _ | 1, _ | 2, _ => rfl
    valid := fun ⟨i, hi⟩ => by
      match i, hi with
      | 0, _ => exact (validVisits_two_iff 2 1 3).mpr (by decide)
      | 1, _ => exact (validVisits_two_iff 3 2 5).mpr (by decide)
      | 2, _ => exact (validVisits_two_iff M 4 6).mpr (by omega)
    disjoint := by
      intro ⟨i, hi⟩ ⟨j, hj⟩ t
      match i, hi, j, hj with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => intros; rfl
      | 0, _, 1, _ | 1, _, 0, _ | 0, _, 2, _ | 2, _, 0, _
      | 1, _, 2, _ | 2, _, 1, _ => simp; omega
  }⟩

end Pinwheel.KVisits
