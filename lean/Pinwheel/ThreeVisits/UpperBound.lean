import Pinwheel.Basic
import Pinwheel.Density
import Pinwheel.Schedule

namespace Pinwheel.ThreeVisits

/-! ## Elementary combinatorial helpers -/

/-- Removing an element from a `Nodup` list decreases its length by 1. -/
private theorem nodup_length_le_of_bounds {N : Nat} {l : List Nat}
    (hnodup : l.Nodup) (hbounds : ∀ x ∈ l, 1 ≤ x ∧ x ≤ N) :
    l.length ≤ N := by
  induction N generalizing l with
  | zero =>
    cases l with
    | nil => exact Nat.le_refl 0
    | cons x xs =>
      have := hbounds x (by simp)
      omega
  | succ N ih =>
    by_cases hmem : N + 1 ∈ l
    · let l' := l.filter (fun x => decide (x ≠ N + 1))
      have hl'_nodup : l'.Nodup := hnodup.filter _
      have hl'_bounds : ∀ x ∈ l', 1 ≤ x ∧ x ≤ N := by
        intro x hx
        rw [List.mem_filter] at hx
        have hne : x ≠ N + 1 := of_decide_eq_true hx.2
        have hb := hbounds x hx.1
        omega
      have hl'_len : l'.length + 1 = l.length := by
        clear ih hbounds hl'_nodup hl'_bounds
        induction l with
        | nil => cases hmem
        | cons x xs ihs =>
          rw [List.nodup_cons] at hnodup
          simp only [List.mem_cons] at hmem
          dsimp only [l'] at *
          simp only [List.filter_cons]
          rcases hmem with rfl | hmem
          · have hfalse : decide (N + 1 ≠ N + 1) = false := by simp
            have hkeep : xs.filter (fun y => decide (y ≠ N + 1)) = xs := by
              rw [List.filter_eq_self]
              intro y hy
              rw [decide_eq_true_iff]
              intro heq
              exact hnodup.1 (heq ▸ hy)
            rw [hfalse, hkeep]
            simp
          · have hne : x ≠ N + 1 := fun heq => hnodup.1 (heq ▸ hmem)
            have htrue : decide (x ≠ N + 1) = true := decide_eq_true hne
            simp only [htrue, ↓reduceIte, List.length_cons]
            have := ihs hnodup.2 hmem
            omega
      have hle := ih hl'_nodup hl'_bounds
      omega
    · have hbounds' : ∀ x ∈ l, 1 ≤ x ∧ x ≤ N := by
        intro x hx
        have hb := hbounds x hx
        have hne : x ≠ N + 1 := fun heq => hmem (heq ▸ hx)
        omega
      exact Nat.le_trans (ih hnodup hbounds') (Nat.le_succ N)

private theorem nodup_map_pred {l : List Nat} (hnodup : l.Nodup) (hge : ∀ x ∈ l, 2 ≤ x) :
    (l.map (· - 1)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnodup.2 (fun y hy => hge y (by simp [hy]))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    have hx := hge x (by simp)
    have hy' := hge y (by simp [hy])
    have heq : y = x := by omega
    exact hnodup.1 (heq ▸ hy)

private theorem sum_map_pred {l : List Nat} (hpos : ∀ x ∈ l, 1 ≤ x) :
    (l.map (· - 1)).sum + l.length = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := hpos x (by simp)
    have hxs := ih (fun y hy => hpos y (by simp [hy]))
    omega

/-- The sum of `m` distinct positive integers is at least `m (m + 1) / 2`. -/
private theorem two_mul_sum_ge_of_nodup_pos {l : List Nat}
    (hnodup : l.Nodup) (hpos : ∀ x ∈ l, 0 < x) :
    l.length * (l.length + 1) ≤ 2 * l.sum := by
  suffices ∀ s (l : List Nat), l.sum ≤ s → l.Nodup → (∀ x ∈ l, 0 < x) →
      l.length * (l.length + 1) ≤ 2 * l.sum from
    this l.sum l (Nat.le_refl _) hnodup hpos
  intro s
  induction s with
  | zero =>
    intro l hsum _ hpos
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [List.sum_cons] at hsum
      have := hpos x (by simp)
      omega
  | succ s ih =>
    intro l hsum hnodup hpos
    cases l with
    | nil => simp
    | cons x xs =>
      by_cases h1 : 1 ∈ x :: xs
      · let l' := (x :: xs).filter (fun y => decide (y ≠ 1))
        have hl'_nodup : l'.Nodup := hnodup.filter _
        have hl'_ge2 : ∀ y ∈ l', 2 ≤ y := by
          intro y hy
          rw [List.mem_filter] at hy
          have hne : y ≠ 1 := of_decide_eq_true hy.2
          have hp := hpos y hy.1
          omega
        have hl'_len_sum : l'.length + 1 = (x :: xs).length ∧ l'.sum + 1 = (x :: xs).sum := by
          clear ih hsum hl'_nodup hl'_ge2 hpos
          dsimp only [l']
          generalize hl : x :: xs = ls at hnodup h1 ⊢
          clear hl
          induction ls with
          | nil => cases h1
          | cons a as iha =>
            rw [List.nodup_cons] at hnodup
            simp only [List.mem_cons] at h1
            simp only [List.filter_cons]
            rcases h1 with rfl | h1
            · have hkeep : as.filter (fun y => decide (y ≠ 1)) = as := by
                rw [List.filter_eq_self]
                intro y hy
                rw [decide_eq_true_iff]
                intro heq
                exact hnodup.1 (heq ▸ hy)
              have hdec : decide (1 ≠ 1) = false := rfl
              rw [hdec]
              simp only [Bool.false_eq_true, ↓reduceIte, hkeep, List.length_cons, List.sum_cons]
              exact ⟨trivial, Nat.add_comm as.sum 1⟩
            · have hne : a ≠ 1 := fun heq => hnodup.1 (heq ▸ h1)
              have htrue : decide (a ≠ 1) = true := decide_eq_true hne
              simp only [htrue, ↓reduceIte, List.length_cons, List.sum_cons]
              have := iha hnodup.2 h1
              omega
        let l'' := l'.map (· - 1)
        have hl''_nodup : l''.Nodup := nodup_map_pred hl'_nodup hl'_ge2
        have hl''_pos : ∀ y ∈ l'', 0 < y := by
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨z, hz, rfl⟩
          have := hl'_ge2 z hz
          omega
        have hl''_sum : l''.sum + l'.length = l'.sum :=
          sum_map_pred (fun y hy => by have := hl'_ge2 y hy; omega)
        have hih := ih l'' (by omega) hl''_nodup hl''_pos
        rw [List.length_map] at hih
        have hmul : (l'.length + 1) * (l'.length + 1 + 1) =
            l'.length * (l'.length + 1) + 2 * (l'.length + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        rw [← hl'_len_sum.1, hmul]
        omega
      · have hge2 : ∀ y ∈ x :: xs, 2 ≤ y := by
          intro y hy
          have hp := hpos y hy
          have hne : y ≠ 1 := fun heq => h1 (heq ▸ hy)
          omega
        let l' := (x :: xs).map (· - 1)
        have hl'_nodup : l'.Nodup := nodup_map_pred hnodup hge2
        have hl'_pos : ∀ y ∈ l', 0 < y := by
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨z, hz, rfl⟩
          have := hge2 z hz
          omega
        have hl'_sum : l'.sum + (x :: xs).length = (x :: xs).sum :=
          sum_map_pred (fun y hy => by have := hge2 y hy; omega)
        have hih := ih l' (by simp only [List.length_cons] at hl'_sum; omega) hl'_nodup hl'_pos
        rw [List.length_map] at hih
        omega

/-! ## The fixed-count obstruction family `E_n` -/

/-- The `n`-task obstruction family for 3-Visits (`n ≥ 2`):
`E_2 = [1, 3]` and `E_n = [n - 1, n, ..., n, n + 1]` (`n - 2` copies of `n`) for `n ≥ 3`. -/
def obstruction (n : Nat) : List Nat :=
  (n - 1) :: (List.replicate (n - 2) n ++ [n + 1])

/-- The fixed-count density threshold `β_n = 1 + 2 / ((n - 1) n (n + 1))`. -/
def beta (n : Nat) : Rat :=
  1 + (2 : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat)

theorem obstruction_length {n : Nat} (hn : 2 ≤ n) : (obstruction n).length = n := by
  unfold obstruction
  simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
  omega

theorem obstruction_allPos {n : Nat} (hn : 2 ≤ n) : AllPos (obstruction n) := by
  unfold obstruction
  intro d hd
  simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | ⟨_, rfl⟩ | rfl <;> omega

theorem obstruction_getElem_zero {n : Nat} (hn : 2 ≤ n) :
    (obstruction n)[0]'(by rw [obstruction_length hn]; omega) = n - 1 := rfl

theorem obstruction_getElem_mid {n i : Nat} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i < n - 1) :
    (obstruction n)[i]'(by rw [obstruction_length hn]; omega) = n := by
  cases i with
  | zero => omega
  | succ j =>
    unfold obstruction
    simp only [List.getElem_cons_succ]
    rw [List.getElem_append_left (by rw [List.length_replicate]; omega)]
    simp

theorem obstruction_getElem_last {n : Nat} (hn : 2 ≤ n) :
    (obstruction n)[n - 1]'(by rw [obstruction_length hn]; omega) = n + 1 := by
  have hsub : n - 1 = (n - 2) + 1 := by omega
  unfold obstruction
  simp only [hsub, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [List.length_replicate]; exact Nat.le_refl _)]
  simp

/-- The density of `E_n` is exactly `β_n = 1 + 2 / ((n - 1) n (n + 1))` for all `n ≥ 2`. -/
theorem density_obstruction {n : Nat} (hn : 2 ≤ n) :
    density (obstruction n) = beta n := by
  unfold obstruction beta
  rw [density_cons, density_append, density_replicate, density_cons, density_nil, Rat.add_zero]
  have h1 : 0 < n - 1 := by omega
  have h2 : 0 < n := by omega
  have h3 : 0 < n + 1 := by omega
  have hprod_pos : 0 < (n - 1) * n * (n + 1) := Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hn1 : ((n - 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero h1
  have hn2 : (n : Rat) ≠ 0 := rat_natCast_ne_zero h2
  have hn3 : ((n + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero h3
  have hP : (((n - 1) * n * (n + 1) : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero hprod_pos
  have hP_eq : (((n - 1) * n * (n + 1) : Nat) : Rat) =
      ((n - 1 : Nat) : Rat) * (n : Rat) * ((n + 1 : Nat) : Rat) := by
    rw [Rat.natCast_mul, Rat.natCast_mul]
  -- Multiply both sides by `P = (n - 1) * n * (n + 1)`.
  have hmul :
      ((1 : Rat) / ((n - 1 : Nat) : Rat) +
        (((n - 2 : Nat) : Rat) * ((1 : Rat) / (n : Rat)) + (1 : Rat) / ((n + 1 : Nat) : Rat))) *
        (((n - 1) * n * (n + 1) : Nat) : Rat) =
      (1 + (2 : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat)) *
        (((n - 1) * n * (n + 1) : Nat) : Rat) := by
    rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.div_mul_cancel hP]
    have t1 : (1 : Rat) / ((n - 1 : Nat) : Rat) * (((n - 1) * n * (n + 1) : Nat) : Rat) =
        ((n * (n + 1) : Nat) : Rat) := by
      rw [hP_eq, Rat.mul_assoc ((n - 1 : Nat) : Rat), ← Rat.mul_assoc,
          Rat.div_mul_cancel hn1, Rat.one_mul, Rat.natCast_mul]
    have t2 : ((n - 2 : Nat) : Rat) * ((1 : Rat) / (n : Rat)) *
        (((n - 1) * n * (n + 1) : Nat) : Rat) =
        (((n - 2) * ((n - 1) * (n + 1)) : Nat) : Rat) := by
      have hcomm : (((n - 1) * n * (n + 1) : Nat) : Rat) =
          (n : Rat) * (((n - 1) * (n + 1) : Nat) : Rat) := by
        rw [hP_eq, Rat.natCast_mul, Rat.mul_comm ((n - 1 : Nat) : Rat) (n : Rat), Rat.mul_assoc]
      rw [hcomm, Rat.mul_assoc ((n - 2 : Nat) : Rat), ← Rat.mul_assoc ((1 : Rat) / (n : Rat)),
          Rat.div_mul_cancel hn2, Rat.one_mul, ← Rat.natCast_mul]
    have t3 : (1 : Rat) / ((n + 1 : Nat) : Rat) * (((n - 1) * n * (n + 1) : Nat) : Rat) =
        (((n - 1) * n : Nat) : Rat) := by
      have hcomm : (((n - 1) * n * (n + 1) : Nat) : Rat) =
          ((n + 1 : Nat) : Rat) * (((n - 1) * n : Nat) : Rat) := by
        rw [Rat.natCast_mul, Rat.mul_comm]
      rw [hcomm, ← Rat.mul_assoc, Rat.div_mul_cancel hn3, Rat.one_mul]
    rw [t1, t2, t3]
    change (((n * (n + 1) : Nat) : Rat) +
        ((((n - 2) * ((n - 1) * (n + 1)) : Nat) : Rat) + (((n - 1) * n : Nat) : Rat))) =
      (((n - 1) * n * (n + 1) : Nat) : Rat) + ((2 : Nat) : Rat)
    rw [← Rat.natCast_add, ← Rat.natCast_add, ← Rat.natCast_add]
    congr 1
    -- Pure `Nat` polynomial identity for `n ≥ 2`:
    -- `n(n+1) + (n-2)(n-1)(n+1) + (n-1)n = (n-1)n(n+1) + 2`.
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm1 : m + 2 - 1 = m + 1 := by omega
    have hm2 : m + 2 - 2 = m := by omega
    rw [hm1, hm2]
    have hL : (m + 2) * (m + 2 + 1) + (m * ((m + 1) * (m + 2 + 1)) + (m + 1) * (m + 2)) =
        m * (m * m) + 6 * (m * m) + 11 * m + 8 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have h1 : m * (m * 2) = 2 * (m * m) := by rw [← Nat.mul_assoc, Nat.mul_comm (m * m) 2]
      have h2 : m * (2 * m) = 2 * (m * m) := Nat.mul_left_comm m 2 m
      have h3 : m * 2 = 2 * m := Nat.mul_comm m 2
      have h4 : m * (m * 1) = m * m := by rw [Nat.mul_one]
      omega
    have hR : (m + 1) * (m + 2) * (m + 2 + 1) + 2 =
        m * (m * m) + 6 * (m * m) + 11 * m + 8 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have h0 : m * m * m = m * (m * m) := Nat.mul_assoc m m m
      have h1 : m * m * 2 = 2 * (m * m) := Nat.mul_comm (m * m) 2
      have h2 : m * 2 * m = 2 * (m * m) := by rw [Nat.mul_comm m 2, Nat.mul_assoc]
      have h3 : m * 2 = 2 * m := Nat.mul_comm m 2
      omega
    rw [hL, hR]
  have h' := congrArg (· * (((n - 1) * n * (n + 1) : Nat) : Rat)⁻¹) hmul
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hP, Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ hP, Rat.mul_one] at h'
  exact h'

/-! ## Core obstruction and infeasibility of `E_n` -/

/-- Helper: given a 3-visit list `[a, b, c]` with `a < t < c` and `t ∉ [a, b, c]`,
there exist consecutive visits `p < t < q` with `q ≤ p + d`. -/
private theorem three_visit_straddle {d t a b c : Nat}
    (hv : ValidVisits d [a, b, c]) (hat : a < t) (htc : t < c) (hbt : b ≠ t) :
    ∃ p q, (p = a ∨ p = b) ∧ (q = b ∨ q = c) ∧ p < t ∧ t < q ∧ q ≤ p + d := by
  rw [validVisits_three_iff] at hv
  rcases hv with ⟨_, _, _, hab_d, _, hbc_d⟩
  by_cases hbt_lt : b < t
  · exact ⟨b, c, Or.inr rfl, Or.inr rfl, hbt_lt, htc, hbc_d⟩
  · exact ⟨a, b, Or.inl rfl, Or.inl rfl, hat, by omega, hab_d⟩

/-- Helper: sum of `f i` over `Fin m`. -/
private def finSum {m : Nat} (f : Fin m → Nat) : Nat :=
  ((List.finRange m).map f).sum

private theorem finSum_add {m : Nat} (f g : Fin m → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  unfold finSum
  have : ∀ (l : List (Fin m)), (l.map (fun i => f i + g i)).sum =
      (l.map f).sum + (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  exact this (List.finRange m)

private theorem finSum_le {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  unfold finSum
  have : ∀ (l : List (Fin m)), (l.map f).sum ≤ (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have := h x
      omega
  exact this (List.finRange m)

private theorem nodup_map_of_inj {m : Nat} {f : Fin m → Nat}
    (hinj : ∀ i j, f i = f j → i = j) : ((List.finRange m).map f).Nodup := by
  have hfin : (List.finRange m).Nodup := List.nodup_finRange m
  have : ∀ (l : List (Fin m)), l.Nodup → (l.map f).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      exact hl.1 (hinj y x hyx ▸ hy)
  exact this _ hfin

private theorem finSum_core_deadlines {n : Nat} (hn : 3 ≤ n) :
    finSum (fun i : Fin (n - 1) =>
      (obstruction n)[i.val]'(by rw [obstruction_length (by omega)]; omega)) =
    n * (n - 1) - 1 := by
  have h1 : ∀ (k : Nat) (hk : k ≤ n - 1),
      ((List.finRange (n - 1)).take k |>.map (fun i : Fin (n - 1) =>
        (obstruction n)[i.val]'(by rw [obstruction_length (by omega)]; omega))).sum =
      if k = 0 then 0 else k * n - 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt : k < (List.finRange (n - 1)).length := by simp; omega
      have htake : (List.finRange (n - 1)).take (k + 1) =
          (List.finRange (n - 1)).take k ++ [(List.finRange (n - 1))[k]'hlt] :=
        List.take_succ_eq_append_getElem hlt
      rw [htake, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hval : ((List.finRange (n - 1))[k]'hlt).val = k := by simp
      simp only [hval]
      cases k with
      | zero =>
        simp only [↓reduceIte, Nat.zero_add, Nat.one_mul]
        exact obstruction_getElem_zero (by omega)
      | succ k =>
        have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
        have hne' : k + 1 + 1 ≠ 0 := Nat.succ_ne_zero (k + 1)
        simp only [hne, hne', ↓reduceIte]
        rw [obstruction_getElem_mid (by omega) (by omega) (by omega)]
        have hmul : (k + 1 + 1) * n = (k + 1) * n + n := by
          rw [Nat.add_mul, Nat.one_mul]
        have hge : 1 ≤ (k + 1) * n := Nat.mul_pos (Nat.succ_pos k) (by omega)
        omega
  unfold finSum
  have hfull : (List.finRange (n - 1)).take (n - 1) = List.finRange (n - 1) := by
    rw [List.take_of_length_le (by simp)]
  rw [← hfull, h1 (n - 1) (Nat.le_refl _)]
  have hne : n - 1 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Nat.mul_comm]

/-- Core obstruction lemma: if every core task `i < n - 1` has a visit before `t`
and a visit after `t`, where `t` is assigned to task `X` (index `n - 1`), then
the sum of gaps across `t` is at least `n(n-1)`, exceeding the core deadline sum `n(n-1) - 1`. -/
private theorem core_obstruction {n : Nat} (hn : 3 ≤ n)
    (S : Schedule 3 (obstruction n)) {t : Nat}
    (htX : t ∈ S.visits ⟨n - 1, by rw [obstruction_length (by omega)]; omega⟩)
    (hbefore : ∀ i : Fin (n - 1),
      ∃ u ∈ S.visits ⟨i.val, by rw [obstruction_length (by omega)]; omega⟩, u < t)
    (hafter : ∀ i : Fin (n - 1),
      ∃ u ∈ S.visits ⟨i.val, by rw [obstruction_length (by omega)]; omega⟩, t < u) :
    False := by
  -- For each core task `i : Fin (n - 1)`, pick straddling visits `p i < t < q i`.
  have hstraddle : ∀ i : Fin (n - 1),
      ∃ p q, p ∈ S.visits ⟨i.val, by rw [obstruction_length (by omega)]; omega⟩ ∧
        q ∈ S.visits ⟨i.val, by rw [obstruction_length (by omega)]; omega⟩ ∧
        p < t ∧ t < q ∧
        q ≤ p + (obstruction n)[i.val]'(by rw [obstruction_length (by omega)]; omega) := by
    intro i
    let idx : Fin (obstruction n).length := ⟨i.val, by rw [obstruction_length (by omega)]; omega⟩
    have hlen : (S.visits idx).length = 3 := S.length_eq idx
    match hvs : S.visits idx with
    | [a, b, c] =>
      have hv := S.valid idx
      rw [hvs] at hv
      have hnot : t ∉ [a, b, c] := by
        intro hmem
        have := S.disjoint idx ⟨n - 1, by rw [obstruction_length (by omega)]; omega⟩ t
          (hvs ▸ hmem) htX
        have hval := congrArg Fin.val this
        simp [idx] at hval
        omega
      have hat : a < t := by
        rcases hbefore i with ⟨u, hu, hut⟩
        rw [hvs] at hu
        rw [validVisits_three_iff] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> omega
      have htc : t < c := by
        rcases hafter i with ⟨u, hu, htu⟩
        rw [hvs] at hu
        rw [validVisits_three_iff] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> omega
      have hbt : b ≠ t := fun h => hnot (by simp [h])
      rcases three_visit_straddle hv hat htc hbt with ⟨p, q, hp, hq, h1, h2, h3⟩
      refine ⟨p, q, ?_, ?_, h1, h2, h3⟩
      · rcases hp with rfl | rfl <;> simp
      · rcases hq with rfl | rfl <;> simp
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      rw [hvs] at hlen; simp at hlen
  let p : Fin (n - 1) → Nat := fun i => (hstraddle i).choose
  let q : Fin (n - 1) → Nat := fun i => (hstraddle i).choose_spec.choose
  have hspec : ∀ i : Fin (n - 1),
      p i ∈ S.visits ⟨i.val, by rw [obstruction_length (by omega)]; omega⟩ ∧
      q i ∈ S.visits ⟨i.val, by rw [obstruction_length (by omega)]; omega⟩ ∧
      p i < t ∧ t < q i ∧
      q i ≤ p i + (obstruction n)[i.val]'(by rw [obstruction_length (by omega)]; omega) :=
    fun i => (hstraddle i).choose_spec.choose_spec
  let leftGap : Fin (n - 1) → Nat := fun i => t - p i
  let rightGap : Fin (n - 1) → Nat := fun i => q i - t
  have hleft_inj : ∀ i j, leftGap i = leftGap j → i = j := by
    intro i j hij
    have hi := (hspec i).2.2.1
    have hj := (hspec j).2.2.1
    have hpeq : p i = p j := by dsimp only [leftGap] at hij; omega
    have hd := S.disjoint
      ⟨i.val, by rw [obstruction_length (by omega)]; omega⟩
      ⟨j.val, by rw [obstruction_length (by omega)]; omega⟩
      (p i) (hspec i).1 (hpeq ▸ (hspec j).1)
    exact Fin.ext (by simpa using congrArg Fin.val hd)
  have hright_inj : ∀ i j, rightGap i = rightGap j → i = j := by
    intro i j hij
    have hi := (hspec i).2.2.2.1
    have hj := (hspec j).2.2.2.1
    have hqeq : q i = q j := by dsimp only [rightGap] at hij; omega
    have hd := S.disjoint
      ⟨i.val, by rw [obstruction_length (by omega)]; omega⟩
      ⟨j.val, by rw [obstruction_length (by omega)]; omega⟩
      (q i) (hspec i).2.1 (hqeq ▸ (hspec j).2.1)
    exact Fin.ext (by simpa using congrArg Fin.val hd)
  have hleft_sum : (n - 1) * n ≤ 2 * finSum leftGap := by
    have h := two_mul_sum_ge_of_nodup_pos (nodup_map_of_inj hleft_inj) (by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      have := (hspec i).2.2.1
      dsimp only [leftGap]; omega)
    simp only [List.length_map, List.length_finRange] at h
    have hsucc : n - 1 + 1 = n := by omega
    rwa [hsucc] at h
  have hright_sum : (n - 1) * n ≤ 2 * finSum rightGap := by
    have h := two_mul_sum_ge_of_nodup_pos (nodup_map_of_inj hright_inj) (by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      have := (hspec i).2.2.2.1
      dsimp only [rightGap]; omega)
    simp only [List.length_map, List.length_finRange] at h
    have hsucc : n - 1 + 1 = n := by omega
    rwa [hsucc] at h
  have hsum_le : finSum leftGap + finSum rightGap ≤
      finSum (fun i : Fin (n - 1) =>
        (obstruction n)[i.val]'(by rw [obstruction_length (by omega)]; omega)) := by
    rw [← finSum_add]
    apply finSum_le
    intro i
    have hs := hspec i
    dsimp only [leftGap, rightGap]
    omega
  rw [finSum_core_deadlines hn] at hsum_le
  have hcomm : (n - 1) * n = n * (n - 1) := Nat.mul_comm (n - 1) n
  have hpos_prod : 1 ≤ n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Every `E_n` (`n ≥ 2`) is infeasible for 3-Visits. -/
theorem obstruction_infeasible {n : Nat} (hn : 2 ≤ n) :
    ¬ Feasible 3 (obstruction n) := by
  -- Handle `n = 2` directly: `[1, 3]`.
  by_cases hn2 : n = 2
  · subst hn2
    rintro ⟨S⟩
    have hlen0 : (S.visits ⟨0, by decide⟩).length = 3 := S.length_eq ⟨0, by decide⟩
    have hlen1 : (S.visits ⟨1, by decide⟩).length = 3 := S.length_eq ⟨1, by decide⟩
    match h0 : S.visits ⟨0, by decide⟩, h1 : S.visits ⟨1, by decide⟩ with
    | [a₁, a₂, a₃], [b₁, b₂, b₃] =>
      have hv0 := S.valid ⟨0, by decide⟩; rw [h0] at hv0
      have hv1 := S.valid ⟨1, by decide⟩; rw [h1] at hv1
      rw [validVisits_three_iff] at hv0 hv1
      change 0 < a₁ ∧ a₁ ≤ 1 ∧ a₁ < a₂ ∧ a₂ ≤ a₁ + 1 ∧ a₂ < a₃ ∧ a₃ ≤ a₂ + 1 at hv0
      change 0 < b₁ ∧ b₁ ≤ 3 ∧ b₁ < b₂ ∧ b₂ ≤ b₁ + 3 ∧ b₂ < b₃ ∧ b₃ ≤ b₂ + 3 at hv1
      have hdisj : ∀ u ∈ [a₁, a₂, a₃], u ∈ [b₁, b₂, b₃] → False := by
        intro u hu0 hu1
        have := S.disjoint ⟨0, by decide⟩ ⟨1, by decide⟩ u (h0 ▸ hu0) (h1 ▸ hu1)
        exact absurd (congrArg Fin.val this) (by decide)
      have h1_ne : b₁ ≠ a₁ := fun h => hdisj a₁ (by simp) (h ▸ by simp)
      have h2_ne : b₁ ≠ a₂ := fun h => hdisj a₂ (by simp) (h ▸ by simp)
      have h3_ne : b₁ ≠ a₃ := fun h => hdisj a₃ (by simp) (h ▸ by simp)
      omega
    | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => rw [h0] at hlen0; simp at hlen0
    | _, [] | _, [_] | _, [_, _] | _, _ :: _ :: _ :: _ :: _ => rw [h1] at hlen1; simp at hlen1
  -- Case `n ≥ 3`.
  have hn3 : 3 ≤ n := by omega
  rintro ⟨S⟩
  have hlen_obs : (obstruction n).length = n := obstruction_length hn
  let idxOf (i : Fin n) : Fin (obstruction n).length := i.cast hlen_obs.symm
  -- Extract the 3 visits `a i < b i < c i` of each task `i : Fin n`.
  let a (i : Fin n) : Nat := (S.visits (idxOf i))[0]'(by rw [S.length_eq]; omega)
  let b (i : Fin n) : Nat := (S.visits (idxOf i))[1]'(by rw [S.length_eq]; omega)
  let c (i : Fin n) : Nat := (S.visits (idxOf i))[2]'(by rw [S.length_eq]; omega)
  have habc : ∀ i : Fin n,
      S.visits (idxOf i) = [a i, b i, c i] ∧
      ValidVisits ((obstruction n)[idxOf i]) [a i, b i, c i] := by
    intro i
    have hlen : (S.visits (idxOf i)).length = 3 := S.length_eq (idxOf i)
    match hvs : S.visits (idxOf i) with
    | [x, y, z] =>
      have ha : a i = x := by simp [a, hvs]
      have hb : b i = y := by simp [b, hvs]
      have hc : c i = z := by simp [c, hvs]
      rw [ha, hb, hc]
      exact ⟨rfl, hvs ▸ S.valid (idxOf i)⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rw [hvs] at hlen; simp at hlen
  have hmem_a : ∀ i : Fin n, a i ∈ S.visits (idxOf i) := fun i => by rw [(habc i).1]; simp
  have hmem_b : ∀ i : Fin n, b i ∈ S.visits (idxOf i) := fun i => by rw [(habc i).1]; simp
  have hmem_c : ∀ i : Fin n, c i ∈ S.visits (idxOf i) := fun i => by rw [(habc i).1]; simp
  have hcore_d : ∀ i : Fin (n - 1),
      (obstruction n)[idxOf ⟨i.val, by omega⟩] ≤ n := by
    rintro ⟨i, hi⟩
    cases i with
    | zero =>
      change (obstruction n)[0]'(by rw [hlen_obs]; omega) ≤ n
      rw [obstruction_getElem_zero hn]; omega
    | succ i =>
      change (obstruction n)[i + 1]'(by rw [hlen_obs]; omega) ≤ n
      rw [obstruction_getElem_mid hn (by omega) hi]; exact Nat.le_refl n
  have hX_d : (obstruction n)[idxOf ⟨n - 1, by omega⟩] = n + 1 :=
    obstruction_getElem_last hn
  have hcore_a : ∀ i : Fin (n - 1), 1 ≤ a ⟨i.val, by omega⟩ ∧ a ⟨i.val, by omega⟩ ≤ n := by
    intro i
    have hv := (habc ⟨i.val, by omega⟩).2
    rw [validVisits_three_iff] at hv
    have hd := hcore_d i
    omega
  have hcore_b : ∀ i : Fin (n - 1), b ⟨i.val, by omega⟩ ≤ 2 * n := by
    intro i
    have hv := (habc ⟨i.val, by omega⟩).2
    rw [validVisits_three_iff] at hv
    have hd := hcore_d i
    omega
  have hX_abc : 1 ≤ a ⟨n - 1, by omega⟩ ∧ a ⟨n - 1, by omega⟩ ≤ n + 1 ∧
      a ⟨n - 1, by omega⟩ < b ⟨n - 1, by omega⟩ ∧
      b ⟨n - 1, by omega⟩ ≤ a ⟨n - 1, by omega⟩ + (n + 1) := by
    have hv := (habc ⟨n - 1, by omega⟩).2
    rw [hX_d, validVisits_three_iff] at hv
    omega
  -- Helper: no core task can finish by day `n` (i.e., `c i > n` for all core `i`).
  have hcore_c_gt_n : ∀ i : Fin (n - 1), n < c ⟨i.val, by omega⟩ := by
    intro i₀
    apply Classical.byContradiction
    intro hle
    -- Collect `a i` for all `i : Fin (n - 1)` together with `b i₀` and `c i₀`:
    -- `n + 1` distinct visits in `[1, n]`, impossible!
    let l : List Nat := b ⟨i₀.val, by omega⟩ :: c ⟨i₀.val, by omega⟩ ::
      (List.finRange (n - 1)).map (fun i => a ⟨i.val, by omega⟩)
    have hnodup_map : ((List.finRange (n - 1)).map (fun i => a ⟨i.val, by omega⟩)).Nodup := by
      apply nodup_map_of_inj
      intro i j hij
      have hmem_i : a ⟨i.val, by omega⟩ ∈ S.visits (idxOf ⟨i.val, by omega⟩) := by
        rw [(habc _).1]; simp
      have hmem_j : a ⟨j.val, by omega⟩ ∈ S.visits (idxOf ⟨j.val, by omega⟩) := by
        rw [(habc _).1]; simp
      have hd := S.disjoint _ _ _ hmem_i (hij ▸ hmem_j)
      exact Fin.ext (by simpa [idxOf] using congrArg Fin.val hd)
    have hbc_lt : a ⟨i₀.val, by omega⟩ < b ⟨i₀.val, by omega⟩ ∧
        b ⟨i₀.val, by omega⟩ < c ⟨i₀.val, by omega⟩ := by
      have hv := (habc ⟨i₀.val, by omega⟩).2
      rw [validVisits_three_iff] at hv
      omega
    have hnot_in_map : ∀ v, v ∈ S.visits (idxOf ⟨i₀.val, by omega⟩) →
        v ≠ a ⟨i₀.val, by omega⟩ →
        v ∉ (List.finRange (n - 1)).map (fun i => a ⟨i.val, by omega⟩) := by
      intro v hv hne hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, _, hjv⟩
      have hmem_j : a ⟨j.val, by omega⟩ ∈ S.visits (idxOf ⟨j.val, by omega⟩) := by
        rw [(habc _).1]; simp
      have hd := S.disjoint _ _ _ hv (hjv ▸ hmem_j)
      have hj_eq : i₀.val = j.val := by simpa [idxOf] using congrArg Fin.val hd
      have hveq : v = a ⟨i₀.val, by omega⟩ := by
        rw [← hjv]; congr 1; exact Fin.ext hj_eq.symm
      exact hne hveq
    have hl_nodup : l.Nodup := by
      dsimp only [l]
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hnodup_map⟩
      · simp only [List.mem_cons]
        rintro (heq | hmem)
        · omega
        · exact hnot_in_map _ (by rw [(habc _).1]; simp) (by omega) hmem
      · exact hnot_in_map _ (by rw [(habc _).1]; simp) (by omega)
    have hl_bounds : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n := by
      intro x hx
      dsimp only [l] at hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | rfl | ⟨j, _, rfl⟩
      · have := hcore_a i₀; omega
      · have := hcore_a i₀; omega
      · exact hcore_a j
    have hlen := nodup_length_le_of_bounds hl_nodup hl_bounds
    simp only [l, List.length_cons, List.length_map, List.length_finRange] at hlen
    omega
  -- Step 1: Rule out `a X ≥ n` (covers both `a X = n + 1` and `a X = n` at once!).
  have hXa_lt_n : a ⟨n - 1, by omega⟩ < n := by
    apply Classical.byContradiction
    intro hge
    apply core_obstruction hn3 S (t := a ⟨n - 1, by omega⟩)
    · change a ⟨n - 1, by omega⟩ ∈ S.visits (idxOf ⟨n - 1, by omega⟩)
      rw [(habc ⟨n - 1, by omega⟩).1]; simp
    · intro i
      refine ⟨a ⟨i.val, by omega⟩, ?_, ?_⟩
      · change a ⟨i.val, by omega⟩ ∈ S.visits (idxOf ⟨i.val, by omega⟩)
        rw [(habc ⟨i.val, by omega⟩).1]; simp
      · have ha := (hcore_a i).2
        have hne : a ⟨i.val, by omega⟩ ≠ a ⟨n - 1, by omega⟩ := by
          intro heq
          have hd := S.disjoint (idxOf ⟨i.val, by omega⟩) (idxOf ⟨n - 1, by omega⟩)
            (a ⟨i.val, by omega⟩) (hmem_a ⟨i.val, by omega⟩) (heq.symm ▸ hmem_a ⟨n - 1, by omega⟩)
          have hv := congrArg Fin.val hd
          simp [idxOf] at hv
          omega
        omega
    · intro i
      refine ⟨c ⟨i.val, by omega⟩, ?_, ?_⟩
      · change c ⟨i.val, by omega⟩ ∈ S.visits (idxOf ⟨i.val, by omega⟩)
        rw [(habc ⟨i.val, by omega⟩).1]; simp
      · have hc := hcore_c_gt_n i
        have hne : c ⟨i.val, by omega⟩ ≠ a ⟨n - 1, by omega⟩ := by
          intro heq
          have hd := S.disjoint (idxOf ⟨i.val, by omega⟩) (idxOf ⟨n - 1, by omega⟩)
            (c ⟨i.val, by omega⟩) (hmem_c ⟨i.val, by omega⟩) (heq.symm ▸ hmem_a ⟨n - 1, by omega⟩)
          have hv := congrArg Fin.val hd
          simp [idxOf] at hv
          omega
        omega
  -- Step 2: Now `a X ≤ n - 1`, so all `n` first visits lie in `[1, n]` and
  -- all `2n` first+second visits lie in `[1, 2n]`.
  have hXb_gt_n : n < b ⟨n - 1, by omega⟩ := by
    apply Classical.byContradiction
    intro hle
    -- `b X` plus all `n` first visits `a i` give `n + 1` distinct visits in `[1, n]`.
    let l : List Nat := b ⟨n - 1, by omega⟩ :: (List.finRange n).map a
    have hnodup_map : ((List.finRange n).map a).Nodup := by
      apply nodup_map_of_inj
      intro i j hij
      have hd := S.disjoint (idxOf i) (idxOf j) (a i) (hmem_a i) (hij ▸ hmem_a j)
      exact Fin.ext (by simpa [idxOf] using congrArg Fin.val hd)
    have hl_nodup : l.Nodup := by
      dsimp only [l]
      rw [List.nodup_cons]
      refine ⟨?_, hnodup_map⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, _, hjb⟩
      have hd := S.disjoint (idxOf ⟨n - 1, by omega⟩) (idxOf j) (a j)
        (hjb ▸ hmem_b ⟨n - 1, by omega⟩) (hmem_a j)
      have hj_eq : j = ⟨n - 1, by omega⟩ :=
        Fin.ext (by simpa [idxOf] using (congrArg Fin.val hd).symm)
      rw [hj_eq] at hjb
      omega
    have hl_bounds : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n := by
      intro x hx
      dsimp only [l] at hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨⟨j, hj_lt⟩, _, rfl⟩
      · omega
      · by_cases hj : j < n - 1
        · exact hcore_a ⟨j, hj⟩
        · have hj_eq : (⟨j, hj_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; omega
    have hlen := nodup_length_le_of_bounds hl_nodup hl_bounds
    simp only [l, List.length_cons, List.length_map, List.length_finRange] at hlen
    omega
  have hXb_le_2n : b ⟨n - 1, by omega⟩ ≤ 2 * n := by omega
  have hcore_c_gt_2n : ∀ i : Fin (n - 1), 2 * n < c ⟨i.val, by omega⟩ := by
    intro i₀
    apply Classical.byContradiction
    intro hle
    -- `c i₀` plus all `n` first visits `a i` and all `n` second visits `b i`
    -- give `2n + 1` distinct visits in `[1, 2n]`.
    let la := (List.finRange n).map a
    let lb := (List.finRange n).map b
    let l : List Nat := c ⟨i₀.val, by omega⟩ :: (la ++ lb)
    have hna : la.Nodup := by
      apply nodup_map_of_inj
      intro i j hij
      have hd := S.disjoint (idxOf i) (idxOf j) (a i) (hmem_a i) (hij ▸ hmem_a j)
      exact Fin.ext (by simpa [idxOf] using congrArg Fin.val hd)
    have hnb : lb.Nodup := by
      apply nodup_map_of_inj
      intro i j hij
      have hd := S.disjoint (idxOf i) (idxOf j) (b i) (hmem_b i) (hij ▸ hmem_b j)
      exact Fin.ext (by simpa [idxOf] using congrArg Fin.val hd)
    have hlt_ab : ∀ j : Fin n, a j < b j ∧ b j < c j := by
      intro j
      have hv := (habc j).2
      rw [validVisits_three_iff] at hv
      omega
    have hab_disj : ∀ x ∈ la, x ∉ lb := by
      intro x hxa hxb
      rw [List.mem_map] at hxa hxb
      rcases hxa with ⟨i, _, rfl⟩
      rcases hxb with ⟨j, _, hji⟩
      have hd := S.disjoint (idxOf i) (idxOf j) (b j) (hji ▸ hmem_a i) (hmem_b j)
      have hij : i = j := Fin.ext (by simpa [idxOf] using congrArg Fin.val hd)
      subst hij
      have := (hlt_ab i).1
      omega
    have hl_nodup : l.Nodup := by
      dsimp only [l]
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, hna, hnb, fun x hxa y hyb hxy => hab_disj x hxa (hxy ▸ hyb)⟩
      rw [List.mem_append]
      rintro (hmem | hmem)
      · rw [List.mem_map] at hmem
        rcases hmem with ⟨j, _, hjc⟩
        have hd := S.disjoint (idxOf ⟨i₀.val, by omega⟩) (idxOf j) (a j)
          (hjc ▸ hmem_c ⟨i₀.val, by omega⟩) (hmem_a j)
        have hj_eq : j = ⟨i₀.val, by omega⟩ :=
          Fin.ext (by simpa [idxOf] using (congrArg Fin.val hd).symm)
        rw [hj_eq] at hjc
        have := hlt_ab ⟨i₀.val, by omega⟩
        omega
      · rw [List.mem_map] at hmem
        rcases hmem with ⟨j, _, hjc⟩
        have hd := S.disjoint (idxOf ⟨i₀.val, by omega⟩) (idxOf j) (b j)
          (hjc ▸ hmem_c ⟨i₀.val, by omega⟩) (hmem_b j)
        have hj_eq : j = ⟨i₀.val, by omega⟩ :=
          Fin.ext (by simpa [idxOf] using (congrArg Fin.val hd).symm)
        rw [hj_eq] at hjc
        have := hlt_ab ⟨i₀.val, by omega⟩
        omega
    have hl_bounds : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 2 * n := by
      intro x hx
      dsimp only [l, la, lb] at hx
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hx
      rcases hx with rfl | ⟨⟨j, hj_lt⟩, _, rfl⟩ | ⟨⟨j, hj_lt⟩, _, rfl⟩
      · have := hcore_a i₀; have := hlt_ab ⟨i₀.val, by omega⟩; omega
      · by_cases hj : j < n - 1
        · have h1 := hcore_a ⟨j, hj⟩; dsimp only at h1; omega
        · have hj_eq : (⟨j, hj_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; omega
      · by_cases hj : j < n - 1
        · have h1 := hcore_a ⟨j, hj⟩; dsimp only at h1
          have h2 := hcore_b ⟨j, hj⟩; dsimp only at h2
          have h3 := hlt_ab ⟨j, hj_lt⟩
          omega
        · have hj_eq : (⟨j, hj_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; omega
    have hlen := nodup_length_le_of_bounds hl_nodup hl_bounds
    simp only [l, la, lb, List.length_cons, List.length_append, List.length_map,
               List.length_finRange] at hlen
    omega
  -- Step 3: Apply the core obstruction at `t = b X`!
  apply core_obstruction hn3 S (t := b ⟨n - 1, by omega⟩)
  · change b ⟨n - 1, by omega⟩ ∈ S.visits (idxOf ⟨n - 1, by omega⟩)
    rw [(habc ⟨n - 1, by omega⟩).1]; simp
  · intro i
    refine ⟨a ⟨i.val, by omega⟩, ?_, ?_⟩
    · change a ⟨i.val, by omega⟩ ∈ S.visits (idxOf ⟨i.val, by omega⟩)
      rw [(habc ⟨i.val, by omega⟩).1]; simp
    · have := (hcore_a i).2
      omega
  · intro i
    refine ⟨c ⟨i.val, by omega⟩, ?_, ?_⟩
    · change c ⟨i.val, by omega⟩ ∈ S.visits (idxOf ⟨i.val, by omega⟩)
      rw [(habc ⟨i.val, by omega⟩).1]; simp
    · have := hcore_c_gt_2n i
      omega

/-- Classic 3-Visits upper bound (`θ₃ ≤ 1`): for every rational `r > 1`, there exists
a positive-deadline instance `E_n` with `1 < density ds ≤ r` that admits no 3-visit schedule. -/
theorem upper_bound {r : Rat} (hr : 1 < r) :
    ∃ ds : List Nat, AllPos ds ∧ 1 < density ds ∧ density ds ≤ r ∧ ¬ Feasible 3 ds := by
  let d := r.den
  have hd_pos : 0 < d := r.den_pos
  let n := d + 2
  have hn : 2 ≤ n := by omega
  refine ⟨obstruction n, obstruction_allPos hn, ?_, ?_, obstruction_infeasible hn⟩
  · rw [density_obstruction hn]
    unfold beta
    have hP_pos : 0 < (n - 1) * n * (n + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hP' : (0 : Rat) < (((n - 1) * n * (n + 1) : Nat) : Rat) :=
      Rat.natCast_pos.mpr hP_pos
    have hterm : (0 : Rat) < (2 : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr hP')
    have hlt : (1 : Rat) + 0 < 1 + (2 : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat) :=
      Rat.add_lt_add_left.mpr hterm
    rwa [Rat.add_zero] at hlt
  · rw [density_obstruction hn]
    unfold beta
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
    have hstep1 : (1 : Rat) + (1 : Rat) / (d : Rat) ≤ r := by
      have h1 : (1 : Rat) + (1 : Rat) / (d : Rat) = ((d + 1 : Nat) : Rat) / (d : Rat) := by
        rw [Rat.div_def, Rat.div_def, Rat.natCast_add, Rat.add_mul,
            Rat.mul_inv_cancel (d : Rat) hd_ne, Rat.one_mul,
            show ((1 : Nat) : Rat) = (1 : Rat) from rfl, Rat.one_mul]
      rw [h1, hr_eq, Rat.div_def, Rat.div_def]
      have hnum_ge_rat : ((d + 1 : Nat) : Rat) ≤ (r.num : Rat) := by
        rw [← Rat.intCast_natCast (d + 1)]
        exact Rat.intCast_le_intCast.mpr hnum_ge
      exact Rat.mul_le_mul_of_nonneg_right hnum_ge_rat (Rat.le_of_lt (Rat.inv_pos.mpr hd'))
    have h2d_le : 2 * d ≤ (n - 1) * n * (n + 1) := by
      have h1 : n - 1 = d + 1 := by omega
      have h2 : n = d + 2 := rfl
      have h3 : n + 1 = d + 3 := by omega
      rw [h1, h2, h3]
      have hge1 : 1 ≤ d + 1 := by omega
      have hge2 : 2 ≤ d + 2 := by omega
      have hge3 : d ≤ d + 3 := by omega
      calc 2 * d = 1 * 2 * d := by omega
        _ ≤ (d + 1) * (d + 2) * (d + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul hge1 hge2) hge3
    have hstep2 : (2 : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat) ≤ (1 : Rat) / (d : Rat) := by
      have hP_pos : 0 < (n - 1) * n * (n + 1) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hP_ne : (((n - 1) * n * (n + 1) : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero hP_pos
      have hprod_pos : (0 : Rat) < (((n - 1) * n * (n + 1) : Nat) : Rat) * (d : Rat) :=
        Rat.mul_pos (Rat.natCast_pos.mpr hP_pos) hd'
      have hmul : (2 : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat) *
            ((((n - 1) * n * (n + 1) : Nat) : Rat) * (d : Rat)) ≤
          (1 : Rat) / (d : Rat) *
            ((((n - 1) * n * (n + 1) : Nat) : Rat) * (d : Rat)) := by
        rw [← Rat.mul_assoc, Rat.div_mul_cancel hP_ne]
        rw [Rat.mul_comm (((n - 1) * n * (n + 1) : Nat) : Rat) (d : Rat),
            ← Rat.mul_assoc, Rat.div_mul_cancel hd_ne, Rat.one_mul]
        change ((2 : Nat) : Rat) * (d : Rat) ≤ (((n - 1) * n * (n + 1) : Nat) : Rat)
        rw [← Rat.natCast_mul]
        exact Rat.natCast_le_natCast.mpr h2d_le
      have hinv := Rat.le_of_lt (Rat.inv_pos.mpr hprod_pos)
      have h' := Rat.mul_le_mul_of_nonneg_right hmul hinv
      have hprod_ne : (((n - 1) * n * (n + 1) : Nat) : Rat) * (d : Rat) ≠ 0 :=
        fun h => Rat.lt_irrefl (h ▸ hprod_pos)
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hprod_ne, Rat.mul_one,
          Rat.mul_assoc, Rat.mul_inv_cancel _ hprod_ne, Rat.mul_one] at h'
      exact h'
    exact Rat.le_trans (Rat.add_le_add_left.mpr hstep2) hstep1

end Pinwheel.ThreeVisits
