import Pinwheel.Density
import Pinwheel.Schedule
import Pinwheel.TwoVisits.Calendar

namespace Pinwheel.ThreeVisits.OuterPressure

/-!
# Common-deadline reductions and outer-pressure setup (`outer_pressure.md`, Sections 1–2)

Deterministic, zero-search helpers for `Rat`, `finSum`, peeling, and the weight function
`weight D x = (3 * x : Rat) / (D + x : Rat)`.
-/

/-! ## Deterministic `Rat` helpers (pure Lean 4 core, no proof search) -/

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) (Rat.le_of_lt h2)
  have hne : a ≠ c := by
    intro heq; subst heq
    have hba : b ≤ a := Rat.le_of_lt h2
    exact (Rat.not_le.mpr h1) hba
  exact Rat.lt_of_le_of_ne hle hne

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  by_cases h : b = c
  · rwa [← h]
  · exact rat_lt_trans h1 (Rat.lt_of_le_of_ne h2 h)

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  by_cases h : a = b
  · rwa [h]
  · exact rat_lt_trans (Rat.lt_of_le_of_ne h1 h) h2

theorem rat_add_lt_add_of_le_of_lt {a b c d : Rat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  rat_lt_of_le_of_lt ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_lt_add_left (c := b)).mpr h2)

theorem rat_add_lt_add_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  rat_lt_of_lt_of_le ((Rat.add_lt_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)

theorem rat_ne_zero_of_pos {a : Rat} (ha : 0 < a) : a ≠ 0 :=
  fun h => (Rat.not_le.mpr ha) (h ▸ Rat.le_refl)

theorem rat_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

theorem rat_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

theorem rat_mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]

theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]

theorem rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, rat_div_mul_cancel hb]

theorem rat_div_mul_eq {a b c d : Rat} (hb : b ≠ 0) (h : a * c = d * b) : (a / b) * c = d := by
  rw [Rat.div_def, rat_mul_right_comm, h, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]

theorem rat_div_eq_of_eq_mul {a b c : Rat} (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  rw [h, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]

theorem rat_nat_div_mul {a b c d : Nat} (hb : 0 < b) (h : a * c = d * b) :
    (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat) := by
  apply rat_div_mul_eq (rat_ne_zero_of_pos (by exact_mod_cast hb))
  rw [← Rat.natCast_mul, ← Rat.natCast_mul, h]

theorem rat_div_le_div_of_le_left {a b c : Rat} (hc : 0 < c) (hab : a ≤ b) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt (Rat.inv_pos.mpr hc))

theorem rat_div_lt_div_of_lt_left {a b c : Rat} (hc : 0 < c) (hab : a < b) :
    a / c < b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_lt_mul_of_pos_right hab (Rat.inv_pos.mpr hc)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem rat_le_of_mul_le_mul_right {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  have hi : 0 ≤ c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
  have hm := Rat.mul_le_mul_of_nonneg_right h hi
  have hne : c ≠ 0 := rat_ne_zero_of_pos hc
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hm
  exact hm

theorem rat_div_le_div_of_le_right {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := rat_lt_of_lt_of_le hb hbc
  have hbc_pos : 0 < b * c := Rat.mul_pos hb hc
  have hne_b : b ≠ 0 := rat_ne_zero_of_pos hb
  have hne_c : c ≠ 0 := rat_ne_zero_of_pos hc
  have h1 : a / c * (b * c) = a * b := by
    rw [Rat.div_def, Rat.mul_comm b c, Rat.mul_assoc, ← Rat.mul_assoc c⁻¹ c b,
      Rat.inv_mul_cancel _ hne_c, Rat.one_mul]
  have h2 : a / b * (b * c) = a * c := by
    rw [Rat.div_def, Rat.mul_assoc, ← Rat.mul_assoc b⁻¹ b c,
      Rat.inv_mul_cancel _ hne_b, Rat.one_mul]
  have hmul : a * b ≤ a * c := Rat.mul_le_mul_of_nonneg_left hbc ha
  exact rat_le_of_mul_le_mul_right hbc_pos (by rw [h1, h2]; exact hmul)

theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hne : b ≠ 0 := rat_ne_zero_of_pos hb
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    rwa [rat_div_mul_cancel hne] at hm
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hb))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one, ← Rat.div_def] at hm

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := rat_ne_zero_of_pos hc
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [rat_div_mul_cancel hne] at hm
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one, ← Rat.div_def] at hm

theorem rat_sub_le_sub_left {a b : Rat} (h : a ≤ b) (c : Rat) : c - b ≤ c - a := by
  have hneg : -b ≤ -a := by
    have h1 := (Rat.add_le_add_left (c := -a)).mpr h
    have h2 := (Rat.add_le_add_right (c := -b)).mpr h1
    rw [Rat.neg_add_cancel, Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
    exact h2
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact (Rat.add_le_add_left (c := c)).mpr hneg

theorem rat_natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  exact_mod_cast hn

theorem rat_natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  exact_mod_cast h

theorem rat_natCast_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  exact_mod_cast h

theorem rat_add_pos_of_pos_of_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := rat_add_lt_add_of_lt_of_le ha hb
  rwa [Rat.zero_add] at h

theorem rat_sub_le_sub_right {a b : Rat} (h : a ≤ b) (c : Rat) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact (Rat.add_le_add_right (c := -c)).mpr h

theorem rat_sub_lt_sub_right {a b : Rat} (h : a < b) (c : Rat) : a - c < b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact (Rat.add_lt_add_right (c := -c)).mpr h

theorem rat_neg_div (a b : Rat) : -(a / b) = (-a) / b := by
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]

theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

theorem rat_mul_div_cancel_right {a b : Rat} (hb : b ≠ 0) : a * b / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]

theorem rat_div_mul_cancel_right {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  apply rat_div_eq_of_eq_mul (fun h => by
    have : b = 0 ∨ c = 0 := Rat.mul_eq_zero.mp h
    rcases this with rfl | rfl <;> contradiction)
  rw [← Rat.mul_assoc, rat_div_mul_cancel hb]

theorem rat_div_scale {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / b = (c * a) / (c * b) := by
  rw [Rat.mul_comm c a, Rat.mul_comm c b]
  exact (rat_div_mul_cancel_right hb hc).symm

theorem rat_lt_div_iff {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have hne : c ≠ 0 := rat_ne_zero_of_pos hc
  constructor
  · intro h
    have hm := Rat.mul_lt_mul_of_pos_right h hc
    rwa [rat_div_mul_cancel hne] at hm
  · intro h
    have hm := Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr hc)
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one, ← Rat.div_def] at hm

theorem rat_nat_mul_div_mul {a b c d : Nat} (x : Rat) (hb : 0 < b) (h : a * c = d * b) :
    ((a : Rat) * x) / (b : Rat) * (c : Rat) = (d : Rat) * x := by
  rw [Rat.mul_comm (a : Rat) x, ← rat_mul_div_assoc, Rat.mul_assoc,
      rat_nat_div_mul hb h, Rat.mul_comm]

/-! ## Sum of `Fin n → Rat` -/

/-- Sum of a `Rat`-valued function over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → Rat) : Rat :=
  ((List.finRange n).map f).foldl (· + ·) 0

theorem list_foldl_add (l : List Rat) (init : Rat) :
    l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
  induction l generalizing init with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + x), ih x, Rat.add_assoc]

theorem finSum_zero (f : Fin 0 → Rat) : finSum f = 0 := rfl

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    finSum f = f 0 + finSum (fun i : Fin n => f i.succ) := by
  unfold finSum
  rw [List.finRange_succ, List.map_cons, List.foldl_cons, Rat.zero_add, list_foldl_add,
    List.map_map]
  rfl

theorem finSum_add {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum, Rat.add_zero]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (g 0), Rat.add_comm (g 0), Rat.add_assoc, Rat.add_assoc]

theorem finSum_le {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [finSum_succ, finSum_succ]
    exact rat_add_le_add (h 0) (ih fun i => h i.succ)

theorem finSum_const (n : Nat) (c : Rat) :
    finSum (fun _ : Fin n => c) = (n : Rat) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum_succ, ih, Rat.natCast_add, Rat.add_mul]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, Rat.one_mul, Rat.add_comm]

theorem finSum_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih, Rat.mul_add]

theorem density_eq_finSum (ds : List Nat) :
    density ds = finSum (fun i : Fin ds.length => (1 : Rat) / (ds[i] : Rat)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [density_cons, ih, finSum_succ]
    rfl

/-! ## Elementary schedule reductions -/

/-- Three identical rounds schedule any `n ≤ D` tasks with deadlines `≥ D`. -/
theorem feasible_three_rounds {ds : List Nat} {D : Nat} (hD : 0 < D)
    (hlen : ds.length ≤ D) (hge : ∀ d ∈ ds, D ≤ d) :
    Feasible 3 ds := by
  refine ⟨{
    visits := fun i => [i.val + 1, D + i.val + 1, 2 * D + i.val + 1]
    length_eq := fun _ => rfl
    valid := fun i => by
      have hd := hge ds[i] (List.getElem_mem i.isLt)
      rw [validVisits_three_iff]
      omega
    disjoint := fun i j t hi hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with h | h | h <;>
        exact Fin.ext (by omega)
  }⟩

/-- Appending a task of deadline `d ≥ 3 * ds.length + 1` preserves `Feasible 3`:
compact the sub-schedule into `[1, 3 * ds.length]` and give the new task the next 3 days. -/
theorem feasible_append_three_consecutive {ds : List Nat} {d : Nat}
    (hd : 3 * ds.length + 1 ≤ d) (hfeas : Feasible 3 ds) :
    Feasible 3 (ds ++ [d]) := by
  rcases hfeas with ⟨S₀⟩
  rcases exists_compact_schedule S₀ with ⟨S, hcomp⟩
  have hbound : ∀ (i : Fin ds.length) (t : Nat), t ∈ S.visits i → t ≤ 3 * ds.length := by
    intro i t ht
    have h1 := Pinwheel.TwoVisits.compact_visit_le_totalQuota S hcomp i t ht
    have htot : Pinwheel.TwoVisits.totalQuota (ds := ds) (fun _ => 3) = 3 * ds.length := by
      unfold Pinwheel.TwoVisits.totalQuota
      have hgen : ∀ (l : List (Fin ds.length)), (l.map (fun _ : Fin ds.length => 3)).sum = 3 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons _ xs ih => simp [ih]; omega
      rw [hgen, List.length_finRange]
    omega
  refine ⟨{
    visits := fun i =>
      if h : i.val < ds.length then S.visits ⟨i.val, h⟩
      else [3 * ds.length + 1, 3 * ds.length + 2, 3 * ds.length + 3]
    length_eq := fun i => by
      by_cases h : i.val < ds.length
      · simp [h, S.length_eq]
      · simp [h]
    valid := fun i => by
      by_cases h : i.val < ds.length
      · simp only [h, ↓reduceDIte]
        have heq : (ds ++ [d])[i] = ds[i.val] := by
          change (ds ++ [d])[i.val] = ds[i.val]
          exact List.getElem_append_left h
        rw [heq]; exact S.valid ⟨i.val, h⟩
      · simp only [h, ↓reduceDIte, validVisits_three_iff]
        have hi : i.val = ds.length := by
          have hlt : i.val < (ds ++ [d]).length := i.isLt
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        have heq : (ds ++ [d])[i] = d := by
          change (ds ++ [d])[i.val] = d
          rw [List.getElem_append_right (by omega)]; simp [hi]
        rw [heq]; omega
    disjoint := fun i j t hi hj => by
      by_cases h1 : i.val < ds.length <;> by_cases h2 : j.val < ds.length
      · simp only [h1, h2, ↓reduceDIte] at hi hj
        have heq := S.disjoint ⟨i.val, h1⟩ ⟨j.val, h2⟩ t hi hj
        exact Fin.ext (Fin.mk.inj heq)
      · simp only [h1, h2, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
        have := hbound ⟨i.val, h1⟩ t hi
        rcases hj with rfl | rfl | rfl <;> omega
      · simp only [h1, h2, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
        have := hbound ⟨j.val, h2⟩ t hj
        rcases hi with rfl | rfl | rfl <;> omega
      · have hi' : i.val < (ds ++ [d]).length := i.isLt
        have hj' : j.val < (ds ++ [d]).length := j.isLt
        simp only [List.length_append, List.length_singleton] at hi' hj'
        exact Fin.ext (by omega)
  }⟩

/-- Peeling bound (Section 1): if `D ≥ 7r`, `r > 0`, `ds = replicate (D - r) D ++ excs` has
`density ds ≤ 1`, `excs` is sorted and positive, and `2 * excs.length ≥ 9 * r`, then
the last exception satisfies `3 * (D - r + excs.length) - 2 ≤ excs.getLast`. -/
theorem peel_bound {D r : Nat} {excs : List Nat}
    (hr : 0 < r) (hDr : 7 * r ≤ D) (hsort : Sorted excs) (hpos : AllPos excs)
    (hden : density (List.replicate (D - r) D ++ excs) ≤ 1)
    (hk : 9 * r ≤ 2 * excs.length) :
    have hne : excs ≠ [] := by intro h; rw [h] at hk; simp at hk; omega
    3 * (D - r + excs.length) - 2 ≤ excs.getLast hne := by
  intro hne
  apply Classical.byContradiction
  intro hlt
  have hD_pos : 0 < D := by omega
  let k := excs.length
  let M := 3 * (D - r + k) - 3
  have hM_pos : 0 < M := by omega
  have hle_M : ∀ d ∈ excs, d ≤ M := by
    intro d hd
    have hle_last : d ≤ excs.getLast hne := by
      rcases List.getElem_of_mem hd with ⟨idx, hidx, rfl⟩
      rw [List.getLast_eq_getElem hne]
      by_cases heq : idx = excs.length - 1
      · simp [heq]
      · exact List.pairwise_iff_getElem.mp hsort idx (excs.length - 1) hidx (by omega) (by omega)
    omega
  have hden_excs : (k : Rat) / (M : Rat) ≤ density excs := by
    have hgen : ∀ (l : List Nat), AllPos l → (∀ d ∈ l, d ≤ M) →
        (l.length : Rat) / (M : Rat) ≤ density l := by
      intro l
      induction l with
      | nil => intro _ _; simp [density, Rat.div_def, Rat.zero_mul]
      | cons a as ih =>
        intro hp hm
        rw [List.length_cons, Rat.natCast_add, rat_add_div, density_cons, Rat.add_comm]
        have ha_pos : 0 < a := hp a (by simp)
        have ha_le : a ≤ M := hm a (by simp)
        have h1 : ((1 : Nat) : Rat) / (M : Rat) ≤ (1 : Rat) / (a : Rat) :=
          rat_div_le_div_of_le_right (by decide) (rat_natCast_pos ha_pos) (rat_natCast_le ha_le)
        have h2 := ih (fun x hx => hp x (by simp [hx])) (fun x hx => hm x (by simp [hx]))
        exact rat_add_le_add h1 h2
    exact hgen excs hpos hle_M
  rw [density_append, density_replicate] at hden
  have hrep_eq : ((D - r : Nat) : Rat) * ((1 : Rat) / (D : Rat)) = ((D - r : Nat) : Rat) / (D : Rat) := by
    rw [rat_mul_div_assoc, Rat.mul_one]
  rw [hrep_eq] at hden
  have hcomb : ((D - r : Nat) : Rat) / (D : Rat) + (k : Rat) / (M : Rat) ≤ 1 :=
    Rat.le_trans ((Rat.add_le_add_left (c := ((D - r : Nat) : Rat) / (D : Rat))).mpr hden_excs) hden
  have hDM_pos : (0 : Rat) < (D : Rat) * (M : Rat) :=
    Rat.mul_pos (rat_natCast_pos hD_pos) (rat_natCast_pos hM_pos)
  have hmul := Rat.mul_le_mul_of_nonneg_right hcomb (Rat.le_of_lt hDM_pos)
  have hD_ne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hD_pos)
  have hM_ne : (M : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hM_pos)
  have hlhs : (((D - r : Nat) : Rat) / (D : Rat) + (k : Rat) / (M : Rat)) * ((D : Rat) * (M : Rat)) =
      ((D - r : Nat) : Rat) * (M : Rat) + (k : Rat) * (D : Rat) := by
    rw [Rat.add_mul]
    have t1 : ((D - r : Nat) : Rat) / (D : Rat) * ((D : Rat) * (M : Rat)) =
        ((D - r : Nat) : Rat) * (M : Rat) := by
      rw [Rat.div_def, Rat.mul_assoc, ← Rat.mul_assoc (D : Rat)⁻¹, Rat.inv_mul_cancel _ hD_ne,
        Rat.one_mul]
    have t2 : (k : Rat) / (M : Rat) * ((D : Rat) * (M : Rat)) = (k : Rat) * (D : Rat) := by
      rw [Rat.div_def, Rat.mul_comm (D : Rat) (M : Rat), Rat.mul_assoc, ← Rat.mul_assoc (M : Rat)⁻¹,
        Rat.inv_mul_cancel _ hM_ne, Rat.one_mul]
    rw [t1, t2]
  rw [hlhs, Rat.one_mul] at hmul
  have hnat : (D - r) * M + k * D ≤ D * M := by
    have : (((D - r) * M + k * D : Nat) : Rat) ≤ ((D * M : Nat) : Rat) := by
      simpa [Rat.natCast_add, Rat.natCast_mul] using hmul
    exact_mod_cast this
  have hDr_split : (D - r) * M + r * M = D * M := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hle_rM : k * D ≤ r * M := by omega
  have hcontra : r * M < k * D := by
    have h1 : r * M + 3 * r = 3 * r * (D - r) + 3 * r * k := by
      have : M + 3 = 3 * (D - r) + 3 * k := by dsimp only [M]; omega
      have hmul' := congrArg (r * ·) this
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm r 3] at hmul'
      exact hmul'
    have hge1 : 9 * r * (D - 3 * r) ≤ 2 * k * (D - 3 * r) :=
      Nat.mul_le_mul_right (D - 3 * r) hk
    have hge2 : 2 * (3 * r * (D - r)) ≤ 9 * r * (D - 3 * r) := by
      have hsub : 2 * (D - r) + (D - 7 * r) = 3 * (D - 3 * r) := by omega
      have hmul' := congrArg ((3 * r) * ·) hsub
      rw [Nat.mul_add] at hmul'
      have hL : 3 * r * (2 * (D - r)) = 2 * (3 * r * (D - r)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 * r) 2, Nat.mul_assoc, Nat.mul_assoc]
      have hR : 3 * r * (3 * (D - 3 * r)) = 9 * r * (D - 3 * r) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 * r) 3, ← Nat.mul_assoc]
      omega
    have hge3 : 2 * k * (D - 3 * r) + 2 * (3 * r * k) = 2 * (k * D) := by
      have hD3 : D - 3 * r + 3 * r = D := Nat.sub_add_cancel (by omega)
      have hmid : 2 * (3 * r * k) = 2 * k * (3 * r) := by
        rw [Nat.mul_comm (3 * r) k, ← Nat.mul_assoc]
      rw [hmid, ← Nat.mul_add, hD3, Nat.mul_assoc]
    omega
  omega

/-- Restricting a 3-visit schedule on `ds ++ dummy` to `ds` preserves `Feasible 3`. -/
theorem feasible_drop_suffix {ds dummy : List Nat} (h : Feasible 3 (ds ++ dummy)) :
    Feasible 3 ds := by
  rcases h with ⟨S⟩
  refine ⟨{
    visits := fun i => S.visits ⟨i.val, by rw [List.length_append]; omega⟩
    length_eq := fun i => S.length_eq ⟨i.val, by rw [List.length_append]; omega⟩
    valid := fun i => by
      let j : Fin (ds ++ dummy).length := ⟨i.val, by rw [List.length_append]; omega⟩
      have hv := S.valid j
      have heq : (ds ++ dummy)[j] = ds[i] := by
        change (ds ++ dummy)[i.val] = ds[i.val]
        exact List.getElem_append_left i.isLt
      rwa [heq] at hv
    disjoint := fun i j t hi hj => by
      let i' : Fin (ds ++ dummy).length := ⟨i.val, by rw [List.length_append]; omega⟩
      let j' : Fin (ds ++ dummy).length := ⟨j.val, by rw [List.length_append]; omega⟩
      have heq : i' = j' := S.disjoint i' j' t hi hj
      exact Fin.ext (Fin.mk.inj heq)
  }⟩

/-! ## Weight function `F D x = 3x / (D + x)` -/

/-- The middle-task weight function `F(x) = 3x / (D + x)`. -/
def weight (D x : Nat) : Rat :=
  (3 * (x : Rat)) / ((D : Rat) + (x : Rat))

theorem weight_nonneg (D x : Nat) : 0 ≤ weight D x := by
  unfold weight
  by_cases h : D + x = 0
  · have hx : x = 0 := by omega
    simp [hx, Rat.div_def, Rat.zero_mul]
  · have hpos : (0 : Rat) < (D : Rat) + (x : Rat) := by
      have : (0 : Rat) < ((D + x : Nat) : Rat) := rat_natCast_pos (by omega)
      simpa [Rat.natCast_add] using this
    exact rat_div_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) hpos

theorem weight_eq_three_sub {D : Nat} (hD : 0 < D) (x : Nat) :
    weight D x = 3 - (3 * (D : Rat)) / ((D : Rat) + (x : Rat)) := by
  unfold weight
  have hpos : (0 : Rat) < (D : Rat) + (x : Rat) := by
    have : (0 : Rat) < ((D + x : Nat) : Rat) := rat_natCast_pos (by omega)
    simpa [Rat.natCast_add] using this
  have hne : (D : Rat) + (x : Rat) ≠ 0 := rat_ne_zero_of_pos hpos
  have h1 : (3 * (D : Rat)) / ((D : Rat) + (x : Rat)) +
      (3 * (x : Rat)) / ((D : Rat) + (x : Rat)) = 3 := by
    rw [← rat_add_div, ← Rat.mul_add, Rat.div_def, Rat.mul_assoc,
      Rat.mul_inv_cancel _ hne, Rat.mul_one]
  calc (3 * (x : Rat)) / ((D : Rat) + (x : Rat))
      = (3 * (x : Rat)) / ((D : Rat) + (x : Rat)) +
          ((3 * (D : Rat)) / ((D : Rat) + (x : Rat)) + -((3 * (D : Rat)) / ((D : Rat) + (x : Rat)))) := by
        rw [Rat.add_neg_cancel, Rat.add_zero]
    _ = ((3 * (D : Rat)) / ((D : Rat) + (x : Rat)) + (3 * (x : Rat)) / ((D : Rat) + (x : Rat))) -
          (3 * (D : Rat)) / ((D : Rat) + (x : Rat)) := by
        rw [← Rat.add_assoc, Rat.add_comm ((3 * (x : Rat)) / _), ← Rat.sub_eq_add_neg]
    _ = 3 - (3 * (D : Rat)) / ((D : Rat) + (x : Rat)) := by rw [h1]

theorem weight_mono {D x y : Nat} (hD : 0 < D) (hxy : x ≤ y) :
    weight D x ≤ weight D y := by
  rw [weight_eq_three_sub hD x, weight_eq_three_sub hD y]
  have hpos : (0 : Rat) < (D : Rat) + (x : Rat) :=
    rat_add_pos_of_pos_of_nonneg (rat_natCast_pos hD) Rat.natCast_nonneg
  have hle : (D : Rat) + (x : Rat) ≤ (D : Rat) + (y : Rat) :=
    (Rat.add_le_add_left (c := (D : Rat))).mpr (rat_natCast_le hxy)
  have hdiv : (3 * (D : Rat)) / ((D : Rat) + (y : Rat)) ≤
      (3 * (D : Rat)) / ((D : Rat) + (x : Rat)) :=
    rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) hpos hle
  exact rat_sub_le_sub_left hdiv 3

theorem weight_le_linear {D : Nat} (hD : 0 < D) (x : Nat) :
    weight D x ≤ (3 * (x : Rat)) / (D : Rat) := by
  unfold weight
  have hle : (D : Rat) ≤ (D : Rat) + (x : Rat) := by
    have h := (Rat.add_le_add_left (c := (D : Rat))).mpr (Rat.natCast_nonneg (a := x))
    rwa [Rat.add_zero] at h
  exact rat_div_le_div_of_le_right (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    (rat_natCast_pos hD) hle

/-- Exact identity: `density (replicate (D - r) D ++ mid_ds ++ outer_ds) ≤ 1` implies
`∑_{j} 3D / E_j ≤ ∑_{i} F(s_i)` where `mid_ds[i] = D + s_i`. -/
theorem outer_cost_le_weight_sum {D r nReal : Nat} (hr : r ≤ D) (hD : 0 < D)
    {s : Fin r → Nat} {E : Fin nReal → Nat}
    (hden : density (List.replicate (D - r) D ++
      (List.finRange r).map (fun i => D + s i) ++
      (List.finRange nReal).map E) ≤ 1) :
    finSum (fun j : Fin nReal => (3 * (D : Rat)) / (E j : Rat)) ≤
    finSum (fun i : Fin r => weight D (s i)) := by
  rw [density_append, density_append, density_replicate] at hden
  have hmap_den : ∀ {m : Nat} (f : Fin m → Nat),
      density ((List.finRange m).map f) = finSum (fun i : Fin m => (1 : Rat) / (f i : Rat)) := by
    intro m f
    rw [density_eq_finSum]
    unfold finSum
    congr 1
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.length_map, List.length_finRange] at h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      have hget : ((List.finRange m).map f)[idx]'(by simp; exact h2) = f ⟨idx, h2⟩ := by simp
      simp [hget]
  rw [hmap_den, hmap_den] at hden
  have h3D_pos : (0 : Rat) < 3 * (D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD)
  have hD_ne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hD)
  have hmul := Rat.mul_le_mul_of_nonneg_left hden (Rat.le_of_lt h3D_pos)
  rw [Rat.mul_one, Rat.mul_add, Rat.mul_add] at hmul
  have hfirst : 3 * (D : Rat) * (((D - r : Nat) : Rat) * ((1 : Rat) / (D : Rat))) =
      3 * ((D - r : Nat) : Rat) := by
    rw [Rat.div_def, Rat.one_mul, Rat.mul_comm (((D - r : Nat) : Rat)), ← Rat.mul_assoc,
      Rat.mul_assoc 3 (D : Rat), Rat.mul_inv_cancel _ hD_ne, Rat.mul_one]
  rw [hfirst, ← finSum_mul_left, ← finSum_mul_left] at hmul
  have hsimp_mid : finSum (fun i : Fin r => 3 * (D : Rat) * ((1 : Rat) / ((D + s i : Nat) : Rat))) =
      finSum (fun i : Fin r => (3 * (D : Rat)) / ((D : Rat) + (s i : Rat))) := by
    congr 1; funext i; rw [rat_mul_div_assoc, Rat.mul_one, Rat.natCast_add]
  have hsimp_out : finSum (fun j : Fin nReal => 3 * (D : Rat) * ((1 : Rat) / (E j : Rat))) =
      finSum (fun j : Fin nReal => (3 * (D : Rat)) / (E j : Rat)) := by
    congr 1; funext j; rw [rat_mul_div_assoc, Rat.mul_one]
  rw [hsimp_mid, hsimp_out] at hmul
  have hsum_eq : finSum (fun i : Fin r => weight D (s i)) +
      finSum (fun i : Fin r => (3 * (D : Rat)) / ((D : Rat) + (s i : Rat))) = 3 * (r : Rat) := by
    rw [← finSum_add]
    have hpt : (fun i : Fin r => weight D (s i) + (3 * (D : Rat)) / ((D : Rat) + (s i : Rat))) =
        (fun _ => (3 : Rat)) := by
      funext i
      rw [weight_eq_three_sub hD (s i), Rat.sub_eq_add_neg, Rat.add_assoc,
        Rat.neg_add_cancel, Rat.add_zero]
    rw [hpt, finSum_const, Rat.mul_comm]
  have hDr_eq : 3 * ((D - r : Nat) : Rat) + 3 * (r : Rat) = 3 * (D : Rat) := by
    have : ((D - r : Nat) : Rat) + (r : Rat) = (D : Rat) := by
      rw [← Rat.natCast_add]; congr 1; omega
    rw [← Rat.mul_add, this]
  have hmul' : 3 * ((D - r : Nat) : Rat) +
      (finSum (fun i : Fin r => (3 * (D : Rat)) / ((D : Rat) + (s i : Rat))) +
        finSum (fun j : Fin nReal => (3 * (D : Rat)) / (E j : Rat))) ≤
      3 * ((D - r : Nat) : Rat) +
      (finSum (fun i : Fin r => weight D (s i)) +
        finSum (fun i : Fin r => (3 * (D : Rat)) / ((D : Rat) + (s i : Rat)))) := by
    rw [← Rat.add_assoc, hsum_eq, hDr_eq]
    exact hmul
  have h1 : finSum (fun i : Fin r => (3 * (D : Rat)) / ((D : Rat) + (s i : Rat))) +
      finSum (fun j : Fin nReal => (3 * (D : Rat)) / (E j : Rat)) ≤
      finSum (fun i : Fin r => weight D (s i)) +
      finSum (fun i : Fin r => (3 * (D : Rat)) / ((D : Rat) + (s i : Rat))) :=
    (Rat.add_le_add_left (c := 3 * ((D - r : Nat) : Rat))).mp hmul'
  rw [Rat.add_comm (finSum (fun i : Fin r => (3 * (D : Rat)) / ((D : Rat) + (s i : Rat))))] at h1
  exact (Rat.add_le_add_right (c := finSum (fun i : Fin r => (3 * (D : Rat)) / ((D : Rat) + (s i : Rat))))).mp h1

end Pinwheel.ThreeVisits.OuterPressure
