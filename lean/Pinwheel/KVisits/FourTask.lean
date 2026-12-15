import Pinwheel.Basic
import Pinwheel.Density
import Pinwheel.Schedule
import Pinwheel.Calendar

namespace Pinwheel.KVisits

/-! ## Calendar counting and window lemmas -/

/-- Number of days in `[s, s + len)` assigned to task `i` in calendar `c`. -/
def calCount {n : Nat} (c : Calendar n) (i : Fin n) : Nat → Nat → Nat
  | _, 0 => 0
  | s, len + 1 => (if c s = some i then 1 else 0) + calCount c i (s + 1) len

theorem calCount_add {n : Nat} (c : Calendar n) (i : Fin n) (s a b : Nat) :
    calCount c i s (a + b) = calCount c i s a + calCount c i (s + a) b := by
  induction a generalizing s with
  | zero => simp [calCount]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1, calCount, calCount, ih (s + 1)]
    have h2 : s + 1 + a = s + (a + 1) := by omega
    rw [h2]
    omega

theorem calCount_succ_right {n : Nat} (c : Calendar n) (i : Fin n) (s len : Nat) :
    calCount c i s (len + 1) = calCount c i s len + (if c (s + len) = some i then 1 else 0) := by
  rw [calCount_add, calCount, calCount]
  omega

theorem calCount_mono_len {n : Nat} (c : Calendar n) (i : Fin n) (s : Nat) {a b : Nat}
    (h : a ≤ b) : calCount c i s a ≤ calCount c i s b := by
  have hb : b = a + (b - a) := by omega
  rw [hb, calCount_add]
  omega

theorem calCount_pos_iff {n : Nat} (c : Calendar n) (i : Fin n) (s len : Nat) :
    1 ≤ calCount c i s len ↔ ∃ t, s ≤ t ∧ t < s + len ∧ c t = some i := by
  induction len generalizing s with
  | zero =>
    simp only [calCount, Nat.add_zero]
    constructor
    · intro h; omega
    · rintro ⟨t, h1, h2, _⟩; omega
  | succ len ih =>
    rw [calCount]
    by_cases h : c s = some i
    · simp only [h, ↓reduceIte]
      constructor
      · intro _; exact ⟨s, Nat.le_refl s, by omega, h⟩
      · intro _; omega
    · simp only [h, ↓reduceIte, Nat.zero_add, ih (s + 1)]
      constructor
      · rintro ⟨t, h1, h2, h3⟩
        exact ⟨t, by omega, by omega, h3⟩
      · rintro ⟨t, h1, h2, h3⟩
        have hne : t ≠ s := fun heq => h (heq ▸ h3)
        exact ⟨t, by omega, by omega, h3⟩

/-- For a 4-task calendar, the sum of visits across all 4 tasks in any window
of length `len` is at most `len`. -/
theorem calCount_sum_four (c : Calendar 4) (s len : Nat) :
    calCount c 0 s len + calCount c 1 s len + calCount c 2 s len + calCount c 3 s len ≤ len := by
  induction len generalizing s with
  | zero => simp [calCount]
  | succ len ih =>
    simp only [calCount]
    have hstep : (if c s = some 0 then 1 else 0) + (if c s = some 1 then 1 else 0) +
                 (if c s = some 2 then 1 else 0) + (if c s = some 3 then 1 else 0) ≤ 1 := by
      cases h : c s with
      | none => simp
      | some v =>
        rcases v with ⟨v, hv⟩
        match v, hv with
        | 0, _ => simp
        | 1, _ => simp
        | 2, _ => simp
        | 3, _ => simp
    have hrec := ih (s + 1)
    omega

private theorem countP_range_succ {vs : List Nat} (hnodup : vs.Nodup) (s len : Nat) :
    vs.countP (fun t => decide (s + 1 ≤ t ∧ t ≤ s + (len + 1))) =
    vs.countP (fun t => decide (s + 1 ≤ t ∧ t ≤ s + len)) +
      (if s + len + 1 ∈ vs then 1 else 0) := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.countP_cons, ih hnodup.2, List.mem_cons]
    by_cases hxeq : s + len + 1 = x
    · have h1 : decide (s + 1 ≤ x ∧ x ≤ s + (len + 1)) = true := by
        rw [decide_eq_true_iff]; omega
      have h2 : decide (s + 1 ≤ x ∧ x ≤ s + len) = false := by
        rw [decide_eq_false_iff_not]; omega
      simp [h1, h2, hxeq, hnodup.1]
    · have hiff : (s + 1 ≤ x ∧ x ≤ s + (len + 1)) ↔ (s + 1 ≤ x ∧ x ≤ s + len) := by omega
      have hdec : decide (s + 1 ≤ x ∧ x ≤ s + (len + 1)) = decide (s + 1 ≤ x ∧ x ≤ s + len) := by
        by_cases hp : s + 1 ≤ x ∧ x ≤ s + len
        · simp [hp, hiff.mpr hp]
        · have hp' : ¬ (s + 1 ≤ x ∧ x ≤ s + (len + 1)) := fun h => hp (hiff.mp h)
          simp [hp, hp']
      simp [hdec, hxeq]
      omega

/-- Exact correspondence between calendar counts and `countP` on a task's visit list. -/
theorem calCount_toCalendar {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (i : Fin ds.length) (s len : Nat) :
    calCount S.toCalendar i s len =
    (S.visits i).countP (fun t => decide (s + 1 ≤ t ∧ t ≤ s + len)) := by
  induction len with
  | zero =>
    rw [calCount]
    symm
    rw [List.countP_eq_zero]
    intro x _
    simp only [decide_eq_true_iff]
    omega
  | succ len ih =>
    rw [calCount_succ_right, ih, countP_range_succ (validVisits_nodup (S.valid i)) s len]
    have hiff := S.toCalendar_eq_some_iff (s + len) i
    by_cases hmem : s + len + 1 ∈ S.visits i
    · simp [hmem, hiff.mpr hmem]
    · have hne : S.toCalendar (s + len) ≠ some i := fun h => hmem (hiff.mp h)
      simp [hmem, hne]

theorem calCount_le_quota {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (i : Fin ds.length) (s len : Nat) :
    calCount S.toCalendar i s len ≤ q i := by
  rw [calCount_toCalendar, ← S.length_eq i]
  exact List.countP_le_length

theorem calCount_eq_quota_of_all_le {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (i : Fin ds.length) (H : Nat)
    (hfin : ∀ t ∈ S.visits i, t ≤ H) :
    calCount S.toCalendar i 0 H = q i := by
  rw [calCount_toCalendar, ← S.length_eq i, List.countP_eq_length]
  intro t ht
  rw [decide_eq_true_iff]
  exact ⟨validVisits_pos (S.valid i) t ht, by have := hfin t ht; omega⟩

/-- If a valid visit sequence starting after `prev < lo` contains a visit `≥ lo`,
then it contains a visit in `[lo, lo + d - 1]`. -/
private theorem validVisitsFrom_window {prev d lo : Nat} {vs : List Nat}
    (hvalid : ValidVisitsFrom prev d vs) (hprev : prev < lo)
    (hex : ∃ u ∈ vs, lo ≤ u) :
    ∃ v ∈ vs, lo ≤ v ∧ v ≤ lo + d - 1 := by
  induction vs generalizing prev with
  | nil =>
    rcases hex with ⟨u, hu, _⟩
    cases hu
  | cons x xs ih =>
    rcases hvalid with ⟨hlt, hle, hxs⟩
    by_cases hx : lo ≤ x
    · exact ⟨x, by simp, hx, by omega⟩
    · have hex' : ∃ u ∈ xs, lo ≤ u := by
        rcases hex with ⟨u, hu, hlo⟩
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · omega
        · exact ⟨u, hu, hlo⟩
      rcases ih hxs (by omega) hex' with ⟨v, hv, h1, h2⟩
      exact ⟨v, by simp [hv], h1, h2⟩

/-- If task `i` has a visit strictly after `s + d`, then it has at least one visit
in the calendar window `[s, s + d)`. -/
theorem calCount_window_of_unfinished {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (i : Fin ds.length) (s : Nat)
    (hunf : ∃ u ∈ S.visits i, s + ds[i] < u) :
    1 ≤ calCount S.toCalendar i s ds[i] := by
  rw [calCount_pos_iff]
  have hex : ∃ u ∈ S.visits i, s + 1 ≤ u := by
    rcases hunf with ⟨u, hu, hgt⟩
    exact ⟨u, hu, by omega⟩
  rcases validVisitsFrom_window (S.valid i) (Nat.succ_pos s) hex with ⟨v, hv, h1, h2⟩
  refine ⟨v - 1, by omega, by omega, ?_⟩
  rw [S.toCalendar_eq_some_iff]
  have hvpos : 0 < v := validVisits_pos (S.valid i) v hv
  have hv1 : v - 1 + 1 = v := by omega
  rwa [hv1]

/-- If task `i` is unfinished at `s + j * ds[i]`, it has at least `j` visits in `[s, s + j * ds[i])`. -/
theorem calCount_blocks_of_unfinished {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (i : Fin ds.length) (s j : Nat)
    (hunf : ∃ u ∈ S.visits i, s + j * ds[i] < u) :
    j ≤ calCount S.toCalendar i s (j * ds[i]) := by
  induction j generalizing s with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hmul : (j + 1) * ds[i] = ds[i] + j * ds[i] := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul, calCount_add]
    have hunf1 : ∃ u ∈ S.visits i, s + ds[i] < u := by
      rcases hunf with ⟨u, hu, hgt⟩
      exact ⟨u, hu, by omega⟩
    have hunf2 : ∃ u ∈ S.visits i, (s + ds[i]) + j * ds[i] < u := by
      rcases hunf with ⟨u, hu, hgt⟩
      exact ⟨u, hu, by omega⟩
    have h1 := calCount_window_of_unfinished S i s hunf1
    have h2 := ih (s + ds[i]) hunf2
    omega

/-- In the prefix `[0, j * ds[i])`, task `i` receives at least `min j (q i)` visits. -/
theorem min_le_calCount_prefix {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (i : Fin ds.length) (j : Nat) :
    min j (q i) ≤ calCount S.toCalendar i 0 (j * ds[i]) := by
  by_cases hfin : ∀ u ∈ S.visits i, u ≤ j * ds[i]
  · rw [calCount_eq_quota_of_all_le S i (j * ds[i]) hfin]
    exact Nat.min_le_right j (q i)
  · have hunf : ∃ u ∈ S.visits i, 0 + j * ds[i] < u := by
      apply Classical.byContradiction
      intro hno
      apply hfin
      intro u hu
      apply Classical.byContradiction
      intro hgt
      exact hno ⟨u, hu, by omega⟩
    have hge := calCount_blocks_of_unfinished S i 0 j hunf
    exact Nat.le_trans (Nat.min_le_left j (q i)) hge

/-- Straddling lemma: if a valid visit sequence has a visit strictly after `t`,
does not visit `t` itself, and `d ≤ t`, then there are consecutive visits
`v₁ < t < v₂` with `v₂ ≤ v₁ + d`. -/
private theorem validVisitsFrom_straddle {prev d t : Nat} {vs : List Nat}
    (hvalid : ValidVisitsFrom prev d vs)
    (hprev_lt : prev < t)
    (hprev_zero : prev = 0 → d ≤ t)
    (hnot : t ∉ vs)
    (hex : ∃ u ∈ vs, t < u) :
    ∃ v₁ v₂, (v₁ = prev ∨ v₁ ∈ vs) ∧ v₂ ∈ vs ∧ v₁ < t ∧ t < v₂ ∧ v₂ ≤ v₁ + d := by
  induction vs generalizing prev with
  | nil =>
    rcases hex with ⟨u, hu, _⟩
    cases hu
  | cons x xs ih =>
    rcases hvalid with ⟨hlt, hle, hxs⟩
    have hxne : x ≠ t := fun h => hnot (by simp [h])
    by_cases hxt : t < x
    · exact ⟨prev, x, Or.inl rfl, by simp, hprev_lt, hxt, hle⟩
    · have hx_lt_t : x < t := by omega
      have hex' : ∃ u ∈ xs, t < u := by
        rcases hex with ⟨u, hu, hgt⟩
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · omega
        · exact ⟨u, hu, hgt⟩
      have hnot' : t ∉ xs := fun h => hnot (by simp [h])
      rcases ih hxs hx_lt_t (fun h0 => by omega) hnot' hex' with
        ⟨v₁, v₂, hv₁, hv₂, h1, h2, h3⟩
      refine ⟨v₁, v₂, ?_, by simp [hv₂], h1, h2, h3⟩
      rcases hv₁ with rfl | hv₁
      · exact Or.inr (by simp)
      · exact Or.inr (by simp [hv₁])

private theorem validVisits_straddle {d t : Nat} {vs : List Nat}
    (hvalid : ValidVisits d vs) (ht : 0 < t) (hd : d ≤ t) (hnot : t ∉ vs) (hex : ∃ u ∈ vs, t < u) :
    ∃ v₁ ∈ vs, ∃ v₂ ∈ vs, v₁ < t ∧ t < v₂ ∧ v₂ ≤ v₁ + d := by
  rcases validVisitsFrom_straddle hvalid ht (fun _ => hd) hnot hex with
    ⟨v₁, v₂, hv₁, hv₂, h1, h2, h3⟩
  rcases hv₁ with rfl | hv₁
  · omega
  · exact ⟨v₁, hv₁, v₂, hv₂, h1, h2, h3⟩

/-! ## Four-task necessity: `(3, 4, 4, boundary k)` is infeasible for `k ≥ 2` -/

/-- Seven-day local lemma: if task `X` is visited on day `t ≥ 4`, then at least one
of `A, B, C` (with deadlines `3, 4, 4`) must already be finished by day `t`. -/
private theorem seven_day_lemma {k M : Nat} (S : Schedule k [3, 4, 4, M]) {t : Nat}
    (ht4 : 4 ≤ t) (htX : t ∈ S.visits 3)
    (hunfA : ∃ u ∈ S.visits 0, t < u)
    (hunfB : ∃ u ∈ S.visits 1, t < u)
    (hunfC : ∃ u ∈ S.visits 2, t < u) : False := by
  have hnotA : t ∉ S.visits 0 := fun h => by
    have := S.disjoint 0 3 t h htX; cases this
  have hnotB : t ∉ S.visits 1 := fun h => by
    have := S.disjoint 1 3 t h htX; cases this
  have hnotC : t ∉ S.visits 2 := fun h => by
    have := S.disjoint 2 3 t h htX; cases this
  rcases validVisits_straddle (S.valid 0) (by omega) (by change 3 ≤ t; omega) hnotA hunfA with
    ⟨a₁, ha₁, a₂, ha₂, ha1_lt, ha2_gt, ha_gap⟩
  rcases validVisits_straddle (S.valid 1) (by omega) (by change 4 ≤ t; omega) hnotB hunfB with
    ⟨b₁, hb₁, b₂, hb₂, hb1_lt, hb2_gt, hb_gap⟩
  rcases validVisits_straddle (S.valid 2) (by omega) (by change 4 ≤ t; omega) hnotC hunfC with
    ⟨c₁, hc₁, c₂, hc₂, hc1_lt, hc2_gt, hc_gap⟩
  change a₂ ≤ a₁ + 3 at ha_gap
  change b₂ ≤ b₁ + 4 at hb_gap
  change c₂ ≤ c₁ + 4 at hc_gap
  have hab1 : a₁ ≠ b₁ := fun h => by
    have := S.disjoint 0 1 a₁ ha₁ (h ▸ hb₁); cases this
  have hac1 : a₁ ≠ c₁ := fun h => by
    have := S.disjoint 0 2 a₁ ha₁ (h ▸ hc₁); cases this
  have hbc1 : b₁ ≠ c₁ := fun h => by
    have := S.disjoint 1 2 b₁ hb₁ (h ▸ hc₁); cases this
  have hab2 : a₂ ≠ b₂ := fun h => by
    have := S.disjoint 0 1 a₂ ha₂ (h ▸ hb₂); cases this
  have hac2 : a₂ ≠ c₂ := fun h => by
    have := S.disjoint 0 2 a₂ ha₂ (h ▸ hc₂); cases this
  have hbc2 : b₂ ≠ c₂ := fun h => by
    have := S.disjoint 1 2 b₂ hb₂ (h ▸ hc₂); cases this
  -- `a₁, b₁, c₁` are three distinct days in `[t - 3, t - 1]`, so their sum is `3t - 6`.
  -- `a₂, b₂, c₂` are three distinct days `≥ t + 1`, so their sum is `≥ 3t + 6`.
  -- Yet `a₂ + b₂ + c₂ ≤ (a₁ + 3) + (b₁ + 4) + (c₁ + 4) = 3t + 5`, contradiction!
  omega

/-- Five-day local lemma: in any `k`-visit schedule (`k ≥ 2`) for `[3, 4, 4, b]`,
if `x₁` is the first visit of `X` and `s = if x₁ ≤ 3 then x₁ else 0`, then:
- `s ≤ 2`,
- `A` has no visit in `[1, s]`,
- there is a visit `t` of `X` with `4 ≤ t ≤ s + b`, and
- `X` has at least `(if s = 0 then 1 else 2)` visits in `[1, s + b]`. -/
private theorem five_day_lemma {k b : Nat} (hk : 2 ≤ k) (S : Schedule k [3, 4, 4, b]) :
    ∃ s, s ≤ 2 ∧
      calCount S.toCalendar 0 0 s = 0 ∧
      (∃ t ∈ S.visits 3, 4 ≤ t ∧ t ≤ s + b) ∧
      (if s = 0 then 1 else 2) ≤ calCount S.toCalendar 3 0 (s + b) := by
  -- Extract the first two visits of `A` and `X`, and first visits of `B` and `C`.
  have hA2 : 2 ≤ (S.visits 0).length := by rw [S.length_eq]; omega
  have hB2 : 2 ≤ (S.visits 1).length := by rw [S.length_eq]; omega
  have hC2 : 2 ≤ (S.visits 2).length := by rw [S.length_eq]; omega
  have hX2 : 2 ≤ (S.visits 3).length := by rw [S.length_eq]; omega
  match hA : S.visits 0, hB : S.visits 1, hC : S.visits 2, hX : S.visits 3 with
  | a₁ :: a₂ :: as, b₁ :: b₂ :: bs, c₁ :: c₂ :: cs, x₁ :: x₂ :: xs =>
    have hvA := S.valid 0; rw [hA] at hvA
    have hvB := S.valid 1; rw [hB] at hvB
    have hvC := S.valid 2; rw [hC] at hvC
    have hvX := S.valid 3; rw [hX] at hvX
    rcases hvA with ⟨ha1_pos, ha1_le, ha12, ha2_le, _⟩
    rcases hvB with ⟨hb1_pos, hb1_le, hb12, hb2_le, _⟩
    rcases hvC with ⟨hc1_pos, hc1_le, hc12, hc2_le, _⟩
    rcases hvX with ⟨hx1_pos, hx1_le, hx12, hx2_le, _⟩
    change a₁ ≤ 0 + 3 at ha1_le
    change a₂ ≤ a₁ + 3 at ha2_le
    change b₁ ≤ 0 + 4 at hb1_le
    change b₂ ≤ b₁ + 4 at hb2_le
    change c₁ ≤ 0 + 4 at hc1_le
    change c₂ ≤ c₁ + 4 at hc2_le
    change x₁ ≤ 0 + b at hx1_le
    change x₂ ≤ x₁ + b at hx2_le
    -- Pairwise distinctness of visits among different tasks.
    have hdisj : ∀ {i j : Fin 4} {u : Nat}, i ≠ j → u ∈ S.visits i → u ∈ S.visits j → False := by
      intro i j u hij hi hj; exact hij (S.disjoint i j u hi hj)
    have ha1_mem : a₁ ∈ S.visits 0 := by rw [hA]; simp
    have ha2_mem : a₂ ∈ S.visits 0 := by rw [hA]; simp
    have hb1_mem : b₁ ∈ S.visits 1 := by rw [hB]; simp
    have hb2_mem : b₂ ∈ S.visits 1 := by rw [hB]; simp
    have hc1_mem : c₁ ∈ S.visits 2 := by rw [hC]; simp
    have hc2_mem : c₂ ∈ S.visits 2 := by rw [hC]; simp
    have hx1_mem : x₁ ∈ S.visits 3 := by rw [hX]; simp
    have hx2_mem : x₂ ∈ S.visits 3 := by rw [hX]; simp
    have hab1 : a₁ ≠ b₁ := fun h => hdisj (by intro e; cases e) ha1_mem (h ▸ hb1_mem)
    have hac1 : a₁ ≠ c₁ := fun h => hdisj (by intro e; cases e) ha1_mem (h ▸ hc1_mem)
    have hax1 : a₁ ≠ x₁ := fun h => hdisj (by intro e; cases e) ha1_mem (h ▸ hx1_mem)
    have hax2 : a₁ ≠ x₂ := fun h => hdisj (by intro e; cases e) ha1_mem (h ▸ hx2_mem)
    have ha2b1 : a₂ ≠ b₁ := fun h => hdisj (by intro e; cases e) ha2_mem (h ▸ hb1_mem)
    have ha2c1 : a₂ ≠ c₁ := fun h => hdisj (by intro e; cases e) ha2_mem (h ▸ hc1_mem)
    have ha2x1 : a₂ ≠ x₁ := fun h => hdisj (by intro e; cases e) ha2_mem (h ▸ hx1_mem)
    have ha2b2 : a₂ ≠ b₂ := fun h => hdisj (by intro e; cases e) ha2_mem (h ▸ hb2_mem)
    have ha2c2 : a₂ ≠ c₂ := fun h => hdisj (by intro e; cases e) ha2_mem (h ▸ hc2_mem)
    have hbc1 : b₁ ≠ c₁ := fun h => hdisj (by intro e; cases e) hb1_mem (h ▸ hc1_mem)
    have hbx1 : b₁ ≠ x₁ := fun h => hdisj (by intro e; cases e) hb1_mem (h ▸ hx1_mem)
    have hbx2 : b₁ ≠ x₂ := fun h => hdisj (by intro e; cases e) hb1_mem (h ▸ hx2_mem)
    have hcx1 : c₁ ≠ x₁ := fun h => hdisj (by intro e; cases e) hc1_mem (h ▸ hx1_mem)
    have hcx2 : c₁ ≠ x₂ := fun h => hdisj (by intro e; cases e) hc1_mem (h ▸ hx2_mem)
    have hb2a1 : b₂ ≠ a₁ := fun h => hdisj (by intro e; cases e) hb2_mem (h ▸ ha1_mem)
    have hb2c1 : b₂ ≠ c₁ := fun h => hdisj (by intro e; cases e) hb2_mem (h ▸ hc1_mem)
    have hb2x1 : b₂ ≠ x₁ := fun h => hdisj (by intro e; cases e) hb2_mem (h ▸ hx1_mem)
    have hc2a1 : c₂ ≠ a₁ := fun h => hdisj (by intro e; cases e) hc2_mem (h ▸ ha1_mem)
    have hc2b1 : c₂ ≠ b₁ := fun h => hdisj (by intro e; cases e) hc2_mem (h ▸ hb1_mem)
    have hc2x1 : c₂ ≠ x₁ := fun h => hdisj (by intro e; cases e) hc2_mem (h ▸ hx1_mem)
    by_cases hx1_3 : x₁ ≤ 3
    · -- Case `x₁ ≤ 3`: set `s = x₁`.
      -- `omega` directly eliminates `x₁ = 3`, `a₁ < x₁`, and `x₂ ≤ 3` from the first 5 days!
      have hs_le2 : x₁ ≤ 2 := by omega
      have hxa : x₁ < a₁ := by omega
      have hx2_ge4 : 4 ≤ x₂ := by omega
      refine ⟨x₁, hs_le2, ?_, ⟨x₂, by simp, hx2_ge4, hx2_le⟩, ?_⟩
      · rw [calCount_toCalendar, List.countP_eq_zero]
        intro u hu
        simp only [decide_eq_true_iff]
        have hu_ge : a₁ ≤ u := by
          rw [hA] at hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact Nat.le_refl _
          · have hvA' := S.valid 0; rw [hA] at hvA'
            have hgtA := validVisitsFrom_gt hvA'.2.2 u (List.mem_cons.mpr hu)
            omega
        omega
      · have hne0 : x₁ ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        rw [calCount_toCalendar, hX]
        simp only [List.countP_cons]
        have hd1 : decide (0 + 1 ≤ x₁ ∧ x₁ ≤ 0 + (x₁ + b)) = true := by
          rw [decide_eq_true_iff]; omega
        have hd2 : decide (0 + 1 ≤ x₂ ∧ x₂ ≤ 0 + (x₁ + b)) = true := by
          rw [decide_eq_true_iff]; omega
        simp only [hd1, hd2, ↓reduceIte]
        omega
    · -- Case `x₁ ≥ 4`: set `s = 0`.
      refine ⟨0, by omega, by simp [calCount], ⟨x₁, by simp, by omega, by omega⟩, ?_⟩
      simp only [↓reduceIte]
      rw [calCount_toCalendar, hX]
      simp only [List.countP_cons]
      have hd1 : decide (0 + 1 ≤ x₁ ∧ x₁ ≤ 0 + (0 + b)) = true := by
        rw [decide_eq_true_iff]; omega
      simp only [hd1, ↓reduceIte]
      omega
  | [], _, _, _ | [_], _, _, _ => rw [hA] at hA2; simp at hA2
  | _, [], _, _ | _, [_], _, _ => rw [hB] at hB2; simp at hB2
  | _, _, [], _ | _, _, [_], _ => rw [hC] at hC2; simp at hC2
  | _, _, _, [] | _, _, _, [_] => rw [hX] at hX2; simp at hX2

/-- Core necessity theorem: for every `k ≥ 2`, `(3, 4, 4, boundary k)` admits no `k`-visit schedule. -/
theorem four_task_infeasible_boundary {k : Nat} (hk : 2 ≤ k) :
    ¬ Feasible k [3, 4, 4, boundary k] := by
  rintro ⟨S⟩
  let b := boundary k
  let m := k / 2
  let r := k % 2
  have hm_pos : 1 ≤ m := by omega
  have hk_eq : k = 2 * m + r := by omega
  have hb_eq : b = 4 * m + r := by
    change boundary k = 4 * m + r
    unfold boundary
    omega
  rcases five_day_lemma hk S with ⟨s, hs_le2, hA_zero, ⟨t, htX, ht4, ht_le⟩, hX_cnt⟩
  let H := s + b
  -- Step 1: Prove `B` (and symmetrically `C`) is unfinished at `H`.
  have unfinished_BC : ∀ (i j : Fin 4), (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) →
      ∃ u ∈ S.visits i, H < u := by
    intro i j hij
    apply Classical.byContradiction
    intro hno
    have hfin_i : ∀ u ∈ S.visits i, u ≤ H := by
      intro u hu
      apply Classical.byContradiction
      intro hgt
      exact hno ⟨u, hu, by omega⟩
    have hi_cnt : calCount S.toCalendar i 0 H = k :=
      calCount_eq_quota_of_all_le S i H hfin_i
    have hj_cnt : m ≤ calCount S.toCalendar j 0 H := by
      have h1 := min_le_calCount_prefix S j m
      have hds_j : ([3, 4, 4, boundary k] : List Nat)[j] = 4 := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [hds_j] at h1
      have h2 := calCount_mono_len S.toCalendar j 0 (a := m * 4) (b := H) (by omega)
      omega
    have hA_cnt : (if s = 2 then m + 1 else m) ≤ calCount S.toCalendar 0 0 H := by
      by_cases hs2 : s = 2
      · simp only [hs2, ↓reduceIte]
        have h1 : min (m + 1) k ≤ calCount S.toCalendar 0 0 ((m + 1) * 3) :=
          min_le_calCount_prefix S 0 (m + 1)
        have h2 := calCount_mono_len S.toCalendar 0 0 (a := (m + 1) * 3) (b := H) (by omega)
        omega
      · simp only [hs2, ↓reduceIte]
        have h1 : min m k ≤ calCount S.toCalendar 0 0 (m * 3) :=
          min_le_calCount_prefix S 0 m
        have h2 := calCount_mono_len S.toCalendar 0 0 (a := m * 3) (b := H) (by omega)
        omega
    have hsum := calCount_sum_four S.toCalendar 0 H
    have hX_H : (if s = 0 then 1 else 2) ≤ calCount S.toCalendar 3 0 H := hX_cnt
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (split at hX_H <;> split at hA_cnt <;> omega)
  have hunfB_H : ∃ u ∈ S.visits 1, H < u := unfinished_BC 1 2 (Or.inl ⟨rfl, rfl⟩)
  have hunfC_H : ∃ u ∈ S.visits 2, H < u := unfinished_BC 2 1 (Or.inr ⟨rfl, rfl⟩)
  -- Step 2: By the seven-day lemma, `A` must be finished at `t` (hence at `H`).
  have hunfB_t : ∃ u ∈ S.visits 1, t < u := by
    rcases hunfB_H with ⟨u, hu, hgt⟩; exact ⟨u, hu, by omega⟩
  have hunfC_t : ∃ u ∈ S.visits 2, t < u := by
    rcases hunfC_H with ⟨u, hu, hgt⟩; exact ⟨u, hu, by omega⟩
  have hfinA_H : ∀ u ∈ S.visits 0, u ≤ H := by
    intro u hu
    apply Classical.byContradiction
    intro hgt
    exact seven_day_lemma S ht4 htX ⟨u, hu, by omega⟩ hunfB_t hunfC_t
  -- Step 3: Count all visits in the window `[s, s + b)` (1-indexed `[s + 1, s + b]`).
  have hA_win : calCount S.toCalendar 0 s b = k := by
    have htot := calCount_eq_quota_of_all_le S 0 H hfinA_H
    have hsplit : calCount S.toCalendar 0 0 H =
        calCount S.toCalendar 0 0 s + calCount S.toCalendar 0 s b := by
      have := calCount_add S.toCalendar 0 0 s b
      simpa [H] using this
    omega
  have hB_win : m ≤ calCount S.toCalendar 1 s b := by
    have hunfB' : ∃ u ∈ S.visits 1, s + m * ([3, 4, 4, b] : List Nat)[1] < u := by
      rcases hunfB_H with ⟨u, hu, hgt⟩
      exact ⟨u, hu, by simp; omega⟩
    have h1 := calCount_blocks_of_unfinished S 1 s m hunfB'
    have h2 := calCount_mono_len S.toCalendar 1 s (a := m * 4) (b := b) (by omega)
    simpa using Nat.le_trans h1 h2
  have hC_win : m ≤ calCount S.toCalendar 2 s b := by
    have hunfC' : ∃ u ∈ S.visits 2, s + m * ([3, 4, 4, b] : List Nat)[2] < u := by
      rcases hunfC_H with ⟨u, hu, hgt⟩
      exact ⟨u, hu, by simp; omega⟩
    have h1 := calCount_blocks_of_unfinished S 2 s m hunfC'
    have h2 := calCount_mono_len S.toCalendar 2 s (a := m * 4) (b := b) (by omega)
    simpa using Nat.le_trans h1 h2
  have hX_win : 1 ≤ calCount S.toCalendar 3 s b := by
    rw [calCount_pos_iff]
    refine ⟨t - 1, by omega, by omega, ?_⟩
    rw [S.toCalendar_eq_some_iff]
    have : t - 1 + 1 = t := by omega
    rwa [this]
  have hsum := calCount_sum_four S.toCalendar s b
  omega

/-- Necessity for all `M ≤ boundary k`: `(3, 4, 4, M)` is infeasible for `k ≥ 2`. -/
theorem four_task_infeasible {k M : Nat} (hk : 2 ≤ k) (hM : M ≤ boundary k) :
    ¬ Feasible k [3, 4, 4, M] := by
  intro hfeas
  apply four_task_infeasible_boundary hk
  refine feasible_mono_deadlines (ds₁ := [3, 4, 4, M]) (ds₂ := [3, 4, 4, boundary k]) rfl ?_ hfeas
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact Nat.le_refl 3
  | 1, _ => exact Nat.le_refl 4
  | 2, _ => exact Nat.le_refl 4
  | 3, _ => exact hM

/-! ## Four-task sufficiency: `(3, 4, 4, M)` is feasible for `M > boundary k` (`k ≥ 2`) -/

/-- Helper: build an arithmetic progression `[start, start + step, ..., start + (n-1)*step]`. -/
private def arithSeq (start step : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: arithSeq (start + step) step n

private theorem arithSeq_length (start step n : Nat) :
    (arithSeq start step n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [arithSeq, ih]

private theorem arithSeq_mem {start step n x : Nat} :
    x ∈ arithSeq start step n ↔ ∃ j < n, x = start + j * step := by
  induction n generalizing start with
  | zero => simp [arithSeq]
  | succ n ih =>
    simp only [arithSeq, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Nat.succ_pos n, by simp⟩
      · refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; simp
      | succ j =>
        right
        refine ⟨j, Nat.lt_of_succ_lt_succ hj, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega

private theorem validVisitsFrom_arithSeq {prev d start step n : Nat}
    (hfirst : prev < start ∧ start ≤ prev + d)
    (hstep : 0 < step ∧ step ≤ d) :
    ValidVisitsFrom prev d (arithSeq start step n) := by
  induction n generalizing prev start with
  | zero => trivial
  | succ n ih =>
    simp only [arithSeq, ValidVisitsFrom]
    refine ⟨hfirst.1, hfirst.2, ih ⟨by omega, by omega⟩⟩

private theorem validVisitsFrom_append {prev d : Nat} {l₁ l₂ : List Nat}
    (h₁ : ValidVisitsFrom prev d l₁)
    (h₂ : ∀ last, l₁.getLast? = some last → ValidVisitsFrom last d l₂)
    (hnil : l₁ = [] → ValidVisitsFrom prev d l₂) :
    ValidVisitsFrom prev d (l₁ ++ l₂) := by
  induction l₁ generalizing prev with
  | nil => exact hnil rfl
  | cons x xs ih =>
    rcases h₁ with ⟨hlt, hle, hxs⟩
    refine ⟨hlt, hle, ?_⟩
    cases xs with
    | nil =>
      exact h₂ x (by simp)
    | cons y ys =>
      apply ih hxs
      · intro last hlast
        exact h₂ last (by simpa using hlast)
      · intro h; cases h

private theorem arithSeq_getLast? {start step n : Nat} (hn : 1 ≤ n) :
    (arithSeq start step n).getLast? = some (start + (n - 1) * step) := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [arithSeq]
    | succ n =>
      have ih' := ih (start := start + step) (by omega)
      have hcons : (arithSeq start step (n + 1 + 1)).getLast? =
          (arithSeq (start + step) step (n + 1)).getLast? := by
        simp only [arithSeq, List.getLast?_cons_cons]
      rw [hcons, ih']
      congr 1
      have : (n + 1 + 1 - 1) * step = step + (n + 1 - 1) * step := by
        have : n + 1 + 1 - 1 = 1 + (n + 1 - 1) := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      omega

/-- Helper: pairs `[start, start + gap, start + 4, start + 4 + gap, ...]` of length `2 * m`. -/
private def pairSeq (start gap : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => start :: (start + gap) :: pairSeq (start + 4) gap m

private theorem pairSeq_length (start gap m : Nat) :
    (pairSeq start gap m).length = 2 * m := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [pairSeq, List.length_cons, ih]
    omega

private theorem pairSeq_mem {start gap m x : Nat} :
    x ∈ pairSeq start gap m ↔ ∃ j < m, x = start + 4 * j ∨ x = start + 4 * j + gap := by
  induction m generalizing start with
  | zero => simp [pairSeq]
  | succ m ih =>
    simp only [pairSeq, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, h⟩)
      · exact ⟨0, Nat.succ_pos m, Or.inl (by omega)⟩
      · exact ⟨0, Nat.succ_pos m, Or.inr (by omega)⟩
      · refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        rcases h with rfl | rfl
        · left; omega
        · right; omega
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero =>
        rcases h with rfl | rfl
        · left; omega
        · right; left; omega
      | succ j =>
        right; right
        refine ⟨j, Nat.lt_of_succ_lt_succ hj, ?_⟩
        rcases h with rfl | rfl
        · left; omega
        · right; omega

private theorem pairSeq_getLast? {start gap m : Nat} (hm : 1 ≤ m) :
    (pairSeq start gap m).getLast? = some (start + 4 * (m - 1) + gap) := by
  induction m generalizing start with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [pairSeq]
    | succ m =>
      have ih' := ih (start := start + 4) (by omega)
      have hcons : (pairSeq start gap (m + 1 + 1)).getLast? =
          (pairSeq (start + 4) gap (m + 1)).getLast? := by
        simp only [pairSeq, List.getLast?_cons_cons]
      rw [hcons, ih']
      congr 1
      omega

private theorem validVisitsFrom_pairSeq {prev d start gap m : Nat}
    (hfirst : prev < start ∧ start ≤ prev + d)
    (hgap : 0 < gap ∧ gap ≤ d ∧ gap < 4 ∧ 4 - gap ≤ d) :
    ValidVisitsFrom prev d (pairSeq start gap m) := by
  induction m generalizing prev start with
  | zero => trivial
  | succ m ih =>
    simp only [pairSeq, ValidVisitsFrom]
    refine ⟨hfirst.1, hfirst.2, by omega, by omega, ih ⟨by omega, by omega⟩⟩

/-- Explicit schedule for even `k = 2m` (`m ≥ 1`) and `M > 4m`. -/
private def evenFourSchedule (m M : Nat) (hm : 1 ≤ m) (hM : 4 * m < M) :
    Schedule (2 * m) [3, 4, 4, M] where
  visits
    | ⟨0, _⟩ => pairSeq 1 3 m
    | ⟨1, _⟩ => arithSeq 2 4 m ++ arithSeq (4 * m + 2) 3 m
    | ⟨2, _⟩ => arithSeq 3 4 m ++ arithSeq (4 * m + 3) 3 m
    | ⟨3, _⟩ => arithSeq (4 * m + 1) 3 (m + 1) ++ arithSeq (7 * m + 2) 1 (m - 1)
  length_eq i := by
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact pairSeq_length 1 3 m
    | 1, _ => simp [arithSeq_length]; omega
    | 2, _ => simp [arithSeq_length]; omega
    | 3, _ => simp [arithSeq_length]; omega
  valid i := by
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      change ValidVisits 3 (pairSeq 1 3 m)
      exact validVisitsFrom_pairSeq ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
    | 1, _ =>
      change ValidVisits 4 (arithSeq 2 4 m ++ arithSeq (4 * m + 2) 3 m)
      apply validVisitsFrom_append
      · exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro last hlast
        rw [arithSeq_getLast? hm] at hlast
        have hlast_eq : last = 2 + (m - 1) * 4 := (Option.some.inj hlast).symm
        rw [hlast_eq]
        exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro hnil
        have := congrArg List.length hnil
        rw [arithSeq_length] at this; simp at this; omega
    | 2, _ =>
      change ValidVisits 4 (arithSeq 3 4 m ++ arithSeq (4 * m + 3) 3 m)
      apply validVisitsFrom_append
      · exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro last hlast
        rw [arithSeq_getLast? hm] at hlast
        have hlast_eq : last = 3 + (m - 1) * 4 := (Option.some.inj hlast).symm
        rw [hlast_eq]
        exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro hnil
        have := congrArg List.length hnil
        rw [arithSeq_length] at this; simp at this; omega
    | 3, _ =>
      change ValidVisits M (arithSeq (4 * m + 1) 3 (m + 1) ++ arithSeq (7 * m + 2) 1 (m - 1))
      apply validVisitsFrom_append
      · exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro last hlast
        rw [arithSeq_getLast? (by omega)] at hlast
        have hlast_eq : last = (4 * m + 1) + (m + 1 - 1) * 3 := (Option.some.inj hlast).symm
        rw [hlast_eq]
        exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro hnil
        have := congrArg List.length hnil
        rw [arithSeq_length] at this; simp at this
  disjoint i j t hi hj := by
    have hA : t ∈ pairSeq 1 3 m → t ≤ 4 * m ∧ (t % 4 = 1 ∨ t % 4 = 0) := by
      rw [pairSeq_mem]; rintro ⟨k, hk, rfl | rfl⟩ <;> omega
    have hB : t ∈ arithSeq 2 4 m ++ arithSeq (4 * m + 2) 3 m →
        (t ≤ 4 * m ∧ t % 4 = 2) ∨ (4 * m < t ∧ t ≤ 7 * m ∧ (t - 4 * m) % 3 = 2) := by
      rw [List.mem_append, arithSeq_mem, arithSeq_mem]
      rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · left; omega
      · right; omega
    have hC : t ∈ arithSeq 3 4 m ++ arithSeq (4 * m + 3) 3 m →
        (t ≤ 4 * m ∧ t % 4 = 3) ∨ (4 * m < t ∧ t ≤ 7 * m ∧ (t - 4 * m) % 3 = 0) := by
      rw [List.mem_append, arithSeq_mem, arithSeq_mem]
      rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · left; omega
      · right; omega
    have hX : t ∈ arithSeq (4 * m + 1) 3 (m + 1) ++ arithSeq (7 * m + 2) 1 (m - 1) →
        (4 * m < t ∧ (t - 4 * m) % 3 = 1) ∨ 7 * m < t := by
      rw [List.mem_append, arithSeq_mem, arithSeq_mem]
      rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · left; omega
      · right; omega
    rcases i with ⟨i, hi_lt⟩
    rcases j with ⟨j, hj_lt⟩
    match i, hi_lt, j, hj_lt with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 2, _, 2, _ => rfl
    | 3, _, 3, _ => rfl
    | 0, _, 1, _ => have := hA hi; have := hB hj; omega
    | 1, _, 0, _ => have := hB hi; have := hA hj; omega
    | 0, _, 2, _ => have := hA hi; have := hC hj; omega
    | 2, _, 0, _ => have := hC hi; have := hA hj; omega
    | 0, _, 3, _ => have := hA hi; have := hX hj; omega
    | 3, _, 0, _ => have := hX hi; have := hA hj; omega
    | 1, _, 2, _ => have := hB hi; have := hC hj; omega
    | 2, _, 1, _ => have := hC hi; have := hB hj; omega
    | 1, _, 3, _ => have := hB hi; have := hX hj; omega
    | 3, _, 1, _ => have := hX hi; have := hB hj; omega
    | 2, _, 3, _ => have := hC hi; have := hX hj; omega
    | 3, _, 2, _ => have := hX hi; have := hC hj; omega

/-- Explicit schedule for odd `k = 2m + 1` (`m ≥ 1`) and `M > 4m + 1`. -/
private def oddFourSchedule (m M : Nat) (hm : 1 ≤ m) (hM : 4 * m + 1 < M) :
    Schedule (2 * m + 1) [3, 4, 4, M] where
  visits
    | ⟨0, _⟩ => pairSeq 1 1 m ++ [4 * m + 1]
    | ⟨1, _⟩ => arithSeq 3 4 m ++ arithSeq (4 * m + 3) 3 (m + 1)
    | ⟨2, _⟩ => arithSeq 4 4 m ++ arithSeq (4 * m + 4) 3 (m + 1)
    | ⟨3, _⟩ => arithSeq (4 * m + 2) 3 (m + 2) ++ arithSeq (7 * m + 6) 1 (m - 1)
  length_eq i := by
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [pairSeq_length]
    | 1, _ => simp [arithSeq_length]; omega
    | 2, _ => simp [arithSeq_length]; omega
    | 3, _ => simp [arithSeq_length]; omega
  valid i := by
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      change ValidVisits 3 (pairSeq 1 1 m ++ [4 * m + 1])
      apply validVisitsFrom_append
      · exact validVisitsFrom_pairSeq ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      · intro last hlast
        rw [pairSeq_getLast? hm] at hlast
        have hlast_eq : last = 1 + 4 * (m - 1) + 1 := (Option.some.inj hlast).symm
        rw [hlast_eq]
        simp only [ValidVisitsFrom]
        exact ⟨by omega, by omega, trivial⟩
      · intro hnil
        have := congrArg List.length hnil
        rw [pairSeq_length] at this; simp at this; omega
    | 1, _ =>
      change ValidVisits 4 (arithSeq 3 4 m ++ arithSeq (4 * m + 3) 3 (m + 1))
      apply validVisitsFrom_append
      · exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro last hlast
        rw [arithSeq_getLast? hm] at hlast
        have hlast_eq : last = 3 + (m - 1) * 4 := (Option.some.inj hlast).symm
        rw [hlast_eq]
        exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro hnil
        have := congrArg List.length hnil
        rw [arithSeq_length] at this; simp at this; omega
    | 2, _ =>
      change ValidVisits 4 (arithSeq 4 4 m ++ arithSeq (4 * m + 4) 3 (m + 1))
      apply validVisitsFrom_append
      · exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro last hlast
        rw [arithSeq_getLast? hm] at hlast
        have hlast_eq : last = 4 + (m - 1) * 4 := (Option.some.inj hlast).symm
        rw [hlast_eq]
        exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro hnil
        have := congrArg List.length hnil
        rw [arithSeq_length] at this; simp at this; omega
    | 3, _ =>
      change ValidVisits M (arithSeq (4 * m + 2) 3 (m + 2) ++ arithSeq (7 * m + 6) 1 (m - 1))
      apply validVisitsFrom_append
      · exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro last hlast
        rw [arithSeq_getLast? (by omega)] at hlast
        have hlast_eq : last = (4 * m + 2) + (m + 2 - 1) * 3 := (Option.some.inj hlast).symm
        rw [hlast_eq]
        exact validVisitsFrom_arithSeq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro hnil
        have := congrArg List.length hnil
        rw [arithSeq_length] at this; simp at this
  disjoint i j t hi hj := by
    have hA : t ∈ pairSeq 1 1 m ++ [4 * m + 1] →
        t ≤ 4 * m + 1 ∧ (t % 4 = 1 ∨ t % 4 = 2) := by
      rw [List.mem_append, pairSeq_mem, List.mem_singleton]
      rintro (⟨k, hk, rfl | rfl⟩ | rfl) <;> omega
    have hB : t ∈ arithSeq 3 4 m ++ arithSeq (4 * m + 3) 3 (m + 1) →
        (t ≤ 4 * m + 1 ∧ t % 4 = 3) ∨
        (4 * m + 1 < t ∧ t ≤ 7 * m + 4 ∧ (t - (4 * m + 1)) % 3 = 2) := by
      rw [List.mem_append, arithSeq_mem, arithSeq_mem]
      rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · left; omega
      · right; omega
    have hC : t ∈ arithSeq 4 4 m ++ arithSeq (4 * m + 4) 3 (m + 1) →
        (t ≤ 4 * m + 1 ∧ t % 4 = 0) ∨
        (4 * m + 1 < t ∧ t ≤ 7 * m + 4 ∧ (t - (4 * m + 1)) % 3 = 0) := by
      rw [List.mem_append, arithSeq_mem, arithSeq_mem]
      rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · left; omega
      · right; omega
    have hX : t ∈ arithSeq (4 * m + 2) 3 (m + 2) ++ arithSeq (7 * m + 6) 1 (m - 1) →
        (4 * m + 1 < t ∧ (t - (4 * m + 1)) % 3 = 1) ∨ 7 * m + 4 < t := by
      rw [List.mem_append, arithSeq_mem, arithSeq_mem]
      rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · left; omega
      · right; omega
    rcases i with ⟨i, hi_lt⟩
    rcases j with ⟨j, hj_lt⟩
    match i, hi_lt, j, hj_lt with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 2, _, 2, _ => rfl
    | 3, _, 3, _ => rfl
    | 0, _, 1, _ => have := hA hi; have := hB hj; omega
    | 1, _, 0, _ => have := hB hi; have := hA hj; omega
    | 0, _, 2, _ => have := hA hi; have := hC hj; omega
    | 2, _, 0, _ => have := hC hi; have := hA hj; omega
    | 0, _, 3, _ => have := hA hi; have := hX hj; omega
    | 3, _, 0, _ => have := hX hi; have := hA hj; omega
    | 1, _, 2, _ => have := hB hi; have := hC hj; omega
    | 2, _, 1, _ => have := hC hi; have := hB hj; omega
    | 1, _, 3, _ => have := hB hi; have := hX hj; omega
    | 3, _, 1, _ => have := hX hi; have := hB hj; omega
    | 2, _, 3, _ => have := hC hi; have := hX hj; omega
    | 3, _, 2, _ => have := hX hi; have := hC hj; omega

/-- Sufficiency: for every `k ≥ 2` and `M > boundary k`, `(3, 4, 4, M)` admits a `k`-visit schedule. -/
theorem four_task_feasible {k M : Nat} (hk : 2 ≤ k) (hM : boundary k < M) :
    Feasible k [3, 4, 4, M] := by
  let m := k / 2
  have hm : 1 ≤ m := by omega
  by_cases hpar : k % 2 = 0
  · have hk_eq : k = 2 * m := by omega
    have hb_eq : boundary k = 4 * m := by
      rw [hk_eq]; exact boundary_even m
    rw [hk_eq]
    exact ⟨evenFourSchedule m M hm (by omega)⟩
  · have hk_eq : k = 2 * m + 1 := by omega
    have hb_eq : boundary k = 4 * m + 1 := by
      rw [hk_eq]; exact boundary_odd m
    rw [hk_eq]
    exact ⟨oddFourSchedule m M hm (by omega)⟩

/-- Exact feasibility criterion for four tasks `(3, 4, 4, M)` for every `k ≥ 2`:
`(3, 4, 4, M)` admits `k` visits if and only if `M > boundary k`. -/
theorem four_task_iff {k M : Nat} (hk : 2 ≤ k) :
    Feasible k [3, 4, 4, M] ↔ boundary k < M := by
  constructor
  · intro hfeas
    apply Classical.byContradiction
    intro hle
    exact four_task_infeasible hk (by omega) hfeas
  · exact four_task_feasible hk

/-- The density of `[3, 4, 4, boundary k]` is `threshold k = 5/6 + 1/b_k`. -/
theorem density_four_task_boundary (k : Nat) :
    density [3, 4, 4, boundary k] = threshold k := by
  simp only [density, threshold, Rat.add_zero]
  have h56 : (1 : Rat) / ((3 : Nat) : Rat) + ((1 : Rat) / ((4 : Nat) : Rat) + (1 : Rat) / ((4 : Nat) : Rat)) =
      (5 : Rat) / 6 := by
    have hmul :
        ((1 : Rat) / ((3 : Nat) : Rat) + ((1 : Rat) / ((4 : Nat) : Rat) + (1 : Rat) / ((4 : Nat) : Rat))) * 12 =
        ((5 : Rat) / 6) * 12 := by
      have h3 : (1 : Rat) / ((3 : Nat) : Rat) * 12 = 4 := by
        have : (12 : Rat) = ((3 : Nat) : Rat) * ((4 : Nat) : Rat) := by
          rw [← Rat.natCast_mul]; rfl
        rw [this, ← Rat.mul_assoc, Rat.div_mul_cancel (rat_natCast_ne_zero (by omega)), Rat.one_mul]
        rfl
      have h4 : (1 : Rat) / ((4 : Nat) : Rat) * 12 = 3 := by
        have : (12 : Rat) = ((4 : Nat) : Rat) * ((3 : Nat) : Rat) := by
          rw [← Rat.natCast_mul]; rfl
        rw [this, ← Rat.mul_assoc, Rat.div_mul_cancel (rat_natCast_ne_zero (by omega)), Rat.one_mul]
        rfl
      have h6 : (5 : Rat) / 6 * 12 = 10 := by
        have : (12 : Rat) = ((6 : Nat) : Rat) * ((2 : Nat) : Rat) := by
          rw [← Rat.natCast_mul]; rfl
        have h6ne : ((6 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (n := 6) (by omega)
        change ((5 : Nat) : Rat) / ((6 : Nat) : Rat) * 12 = ((10 : Nat) : Rat)
        rw [this, ← Rat.mul_assoc, Rat.div_mul_cancel h6ne, ← Rat.natCast_mul]
      rw [Rat.add_mul, Rat.add_mul, h3, h4, h6]
      change ((4 : Nat) : Rat) + (((3 : Nat) : Rat) + ((3 : Nat) : Rat)) = ((10 : Nat) : Rat)
      rw [← Rat.natCast_add, ← Rat.natCast_add]
    have h12 : (12 : Rat) ≠ 0 := rat_natCast_ne_zero (n := 12) (by omega)
    have h' := congrArg (· * (12 : Rat)⁻¹) hmul
    rw [Rat.mul_assoc, Rat.mul_inv_cancel (12 : Rat) h12, Rat.mul_one,
        Rat.mul_assoc, Rat.mul_inv_cancel (12 : Rat) h12, Rat.mul_one] at h'
    exact h'
  rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_assoc ((1 : Rat) / ((3 : Nat) : Rat)), h56]

/-- Classic `k`-Visits upper bound (`θ_k ≤ 5/6 + 1/b_k`): for every `k ≥ 2`,
the four-task instance `(3, 4, 4, b_k)` has positive deadlines, density exactly
`threshold k = 5/6 + 1/b_k`, and admits no `k`-visit schedule. -/
theorem upper_bound {k : Nat} (hk : 2 ≤ k) :
    ∃ ds : List Nat, AllPos ds ∧ density ds = threshold k ∧ ¬ Feasible k ds := by
  refine ⟨[3, 4, 4, boundary k], ?_, density_four_task_boundary k, four_task_infeasible_boundary hk⟩
  rw [allPos_cons, allPos_cons, allPos_cons, allPos_cons]
  exact ⟨by omega, by omega, by omega, boundary_pos (by omega), allPos_nil⟩

end Pinwheel.KVisits
