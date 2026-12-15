import Pinwheel.Basic
import Pinwheel.Density
import Pinwheel.TwoVisits.Calendar

namespace Pinwheel.TwoVisits

/-! ## Rational helpers, floor, and ceiling for nonnegative rationals -/

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) (fun heq => by
    rw [← heq] at h2
    exact Rat.not_lt.mpr h2 h1)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  exact Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) (fun heq => by
    rw [heq] at h1
    exact Rat.not_lt.mpr h1 h2)

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

private theorem rat_mul_den (x : Rat) : x * (x.den : Rat) = (x.num : Rat) := by
  have hx : x = (x.num : Rat) / (x.den : Rat) :=
    (Rat.mkRat_self x).symm.trans (Rat.mkRat_eq_div x.num x.den)
  have hne : (x.den : Rat) ≠ 0 := rat_natCast_ne_zero x.den_pos
  have h1 : x * (x.den : Rat) = ((x.num : Rat) / (x.den : Rat)) * (x.den : Rat) :=
    congrArg (· * (x.den : Rat)) hx
  rw [h1, Rat.div_mul_cancel hne]

private theorem rat_num_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ x.num := by
  have hmul := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt (Rat.natCast_pos.mpr x.den_pos))
  rw [Rat.zero_mul, rat_mul_den x] at hmul
  exact Rat.intCast_nonneg.mp hmul

/-- Floor of a nonnegative rational `x ≥ 0`. -/
def ratFloor (x : Rat) : Nat :=
  x.num.toNat / x.den

/-- Ceiling of a nonnegative rational `x ≥ 0`. -/
def ratCeil (x : Rat) : Nat :=
  (x.num.toNat + x.den - 1) / x.den

theorem ratFloor_le {x : Rat} (hx : 0 ≤ x) : (ratFloor x : Rat) ≤ x := by
  have hden_pos : 0 < x.den := x.den_pos
  have htoNat : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (rat_num_nonneg hx)
  have hdiv : ratFloor x * x.den ≤ x.num.toNat := by
    unfold ratFloor
    have := Nat.div_add_mod x.num.toNat x.den
    rw [Nat.mul_comm]
    omega
  have hrat : (ratFloor x : Rat) * (x.den : Rat) ≤ x * (x.den : Rat) := by
    rw [rat_mul_den x, ← Rat.natCast_mul, ← htoNat, Rat.intCast_natCast]
    exact Rat.natCast_le_natCast.mpr hdiv
  have hinv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hden_pos))
  have hmul := Rat.mul_le_mul_of_nonneg_right hrat hinv
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_natCast_ne_zero hden_pos), Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_natCast_ne_zero hden_pos), Rat.mul_one] at hmul
  exact hmul

theorem le_ratFloor_of_nat_le {n : Nat} {x : Rat} (hx : 0 ≤ x) (h : (n : Rat) ≤ x) :
    n ≤ ratFloor x := by
  have hden_pos : 0 < x.den := x.den_pos
  have htoNat : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (rat_num_nonneg hx)
  have hmul := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.natCast_pos.mpr hden_pos))
  rw [rat_mul_den x, ← Rat.natCast_mul, ← htoNat, Rat.intCast_natCast] at hmul
  have hnat : n * x.den ≤ x.num.toNat := Rat.natCast_le_natCast.mp hmul
  unfold ratFloor
  exact (Nat.le_div_iff_mul_le hden_pos).mpr hnat

theorem le_ratCeil {x : Rat} (hx : 0 ≤ x) : x ≤ (ratCeil x : Rat) := by
  have hden_pos : 0 < x.den := x.den_pos
  have htoNat : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (rat_num_nonneg hx)
  have hdiv : x.num.toNat ≤ ratCeil x * x.den := by
    unfold ratCeil
    have hmod := Nat.div_add_mod (x.num.toNat + x.den - 1) x.den
    have hlt := Nat.mod_lt (x.num.toNat + x.den - 1) hden_pos
    rw [Nat.mul_comm]
    omega
  have hrat : x * (x.den : Rat) ≤ (ratCeil x : Rat) * (x.den : Rat) := by
    rw [rat_mul_den x, ← Rat.natCast_mul, ← htoNat, Rat.intCast_natCast]
    exact Rat.natCast_le_natCast.mpr hdiv
  have hinv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hden_pos))
  have hmul := Rat.mul_le_mul_of_nonneg_right hrat hinv
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_natCast_ne_zero hden_pos), Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_natCast_ne_zero hden_pos), Rat.mul_one] at hmul
  exact hmul

theorem ratCeil_lt_add_one {x : Rat} (hx : 0 ≤ x) : (ratCeil x : Rat) < x + 1 := by
  have hden_pos : 0 < x.den := x.den_pos
  have htoNat : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (rat_num_nonneg hx)
  have hdiv : ratCeil x * x.den < x.num.toNat + x.den := by
    unfold ratCeil
    have hmod := Nat.div_add_mod (x.num.toNat + x.den - 1) x.den
    rw [Nat.mul_comm]
    omega
  have hrat : (ratCeil x : Rat) * (x.den : Rat) < (x + 1) * (x.den : Rat) := by
    rw [Rat.add_mul, Rat.one_mul, rat_mul_den x, ← Rat.natCast_mul, ← htoNat, Rat.intCast_natCast,
        ← Rat.natCast_add]
    exact Rat.natCast_lt_natCast.mpr hdiv
  have hinv := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hden_pos)
  have hmul := Rat.mul_lt_mul_of_pos_right hrat hinv
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_natCast_ne_zero hden_pos), Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_natCast_ne_zero hden_pos), Rat.mul_one] at hmul
  exact hmul

theorem ratCeil_le_of_le_nat {x : Rat} {n : Nat} (hx : 0 ≤ x) (h : x ≤ (n : Rat)) :
    ratCeil x ≤ n := by
  have hlt := ratCeil_lt_add_one hx
  have h1 : (ratCeil x : Rat) < ((n + 1 : Nat) : Rat) := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = (1 : Rat) from rfl]
    exact rat_lt_of_lt_of_le hlt (Rat.add_le_add_right.mpr h)
  have hnat := Rat.natCast_lt_natCast.mp h1
  omega

theorem ratCeil_add_nat_le {x y : Rat} {g : Nat} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + (g : Rat) ≤ y) : ratCeil x + g ≤ ratCeil y := by
  have h1 : x + (g : Rat) ≤ (ratCeil y : Rat) := Rat.le_trans h (le_ratCeil hy)
  have h2 : (ratCeil x : Rat) + (g : Rat) < (ratCeil y : Rat) + 1 := by
    have hlt := Rat.add_lt_add_right (c := (g : Rat)) |>.mpr (ratCeil_lt_add_one hx)
    have hcomm : x + 1 + (g : Rat) = (x + (g : Rat)) + 1 := by
      rw [Rat.add_assoc, Rat.add_comm (1 : Rat) (g : Rat), ← Rat.add_assoc]
    rw [hcomm] at hlt
    exact rat_lt_of_lt_of_le hlt (Rat.add_le_add_right.mpr h1)
  have h3 : ((ratCeil x + g : Nat) : Rat) < ((ratCeil y + 1 : Nat) : Rat) := by
    rw [Rat.natCast_add, Rat.natCast_add, show ((1 : Nat) : Rat) = (1 : Rat) from rfl]
    exact h2
  have hnat := Rat.natCast_lt_natCast.mp h3
  omega

/-! ## Maximal consecutive block structure -/

/-- A maximal consecutive block of reserved days `H + 1, ..., D` (`H = D - m`)
with associated sorted deadlines `ds` of length `m` satisfying `H + i + 1 ≤ ds[i] ≤ D`,
`ds[m - 1] = D`, and `density ds ≤ 1`. -/
structure Block where
  D : Nat
  ds : List Nat
  nonempty : 0 < ds.length
  le_D : ds.length ≤ D
  sorted : Sorted ds
  bounds : ∀ (i : Nat) (hi : i < ds.length),
    (D - ds.length) + i + 1 ≤ ds[i]'hi ∧ ds[i]'hi ≤ D
  last_eq : ds[ds.length - 1]'(by omega) = D
  density_le_one : density ds ≤ 1

abbrev Block.m (B : Block) : Nat := B.ds.length
abbrev Block.H (B : Block) : Nat := B.D - B.ds.length
abbrev Block.alpha (B : Block) : Rat := density B.ds

theorem Block.D_pos (B : Block) : 0 < B.D :=
  Nat.lt_of_lt_of_le B.nonempty B.le_D

theorem Block.allPos (B : Block) : AllPos B.ds := by
  intro d hd
  rcases List.getElem_of_mem hd with ⟨i, hi, rfl⟩
  have := (B.bounds i hi).1
  omega

theorem Block.density_ge_ratio (B : Block) :
    (B.m : Rat) / (B.D : Rat) ≤ B.alpha := by
  have hlen : B.ds.length = (List.replicate B.m B.D).length := List.length_replicate.symm
  have hanti : density (List.replicate B.m B.D) ≤ density B.ds := by
    apply density_anti B.allPos hlen
    intro i
    have hget : (List.replicate B.m B.D)[i.cast hlen] = B.D := by
      change (List.replicate B.m B.D)[i.val]'(by rw [List.length_replicate]; exact i.isLt) = B.D
      exact List.getElem_replicate _
    rw [hget]
    exact (B.bounds i.val i.isLt).2
  rw [density_replicate] at hanti
  have heq : (B.m : Rat) * ((1 : Rat) / (B.D : Rat)) = (B.m : Rat) / (B.D : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  rwa [heq] at hanti

theorem Block.alpha_pos (B : Block) : (0 : Rat) < B.alpha := by
  have hratio : (0 : Rat) < (B.m : Rat) / (B.D : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr B.nonempty) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr B.D_pos))
  exact rat_lt_of_lt_of_le hratio B.density_ge_ratio

theorem Block.heavy_density_gt_half (B : Block) (h : B.D < 2 * B.m) :
    (1 : Rat) / 2 < B.alpha := by
  have hratio : (1 : Rat) / 2 < (B.m : Rat) / (B.D : Rat) := by
    have hD : (0 : Rat) < (B.D : Rat) := Rat.natCast_pos.mpr B.D_pos
    have h2 : (0 : Rat) < (2 : Rat) := by decide
    have hprod : (0 : Rat) < (2 : Rat) * (B.D : Rat) := Rat.mul_pos h2 hD
    have hlt : (B.D : Rat) < ((2 * B.m : Nat) : Rat) := Rat.natCast_lt_natCast.mpr h
    have hmul : (1 : Rat) / 2 * ((2 : Rat) * (B.D : Rat)) <
        (B.m : Rat) / (B.D : Rat) * ((2 : Rat) * (B.D : Rat)) := by
      have h2ne : (2 : Rat) ≠ 0 := by decide
      rw [← Rat.mul_assoc, Rat.div_mul_cancel h2ne, Rat.one_mul]
      rw [Rat.mul_comm (2 : Rat) (B.D : Rat), ← Rat.mul_assoc,
          Rat.div_mul_cancel (rat_natCast_ne_zero B.D_pos)]
      rw [Rat.mul_comm (B.m : Rat) (2 : Rat)]
      change (B.D : Rat) < ((2 : Nat) : Rat) * (B.m : Rat)
      rwa [← Rat.natCast_mul]
    have hinv := Rat.inv_pos.mpr hprod
    have h' := Rat.mul_lt_mul_of_pos_right hmul hinv
    have hprod_ne : (2 : Rat) * (B.D : Rat) ≠ 0 := fun heq => Rat.lt_irrefl (heq ▸ hprod)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hprod_ne, Rat.mul_one,
        Rat.mul_assoc, Rat.mul_inv_cancel _ hprod_ne, Rat.mul_one] at h'
    exact h'
  exact rat_lt_of_lt_of_le hratio B.density_ge_ratio

/-- The canonical reserved days `{H + 1, ..., D}` of a block `B`. -/
def Block.rows (B : Block) : List Nat :=
  (List.range B.m).map (fun i => B.H + i + 1)

theorem Block.rows_length (B : Block) : B.rows.length = B.m := by
  simp [Block.rows]

theorem Block.rows_mem {B : Block} {p : Nat} :
    p ∈ B.rows ↔ B.H + 1 ≤ p ∧ p ≤ B.D := by
  unfold Block.rows Block.H Block.m
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have := B.le_D
    omega
  · rintro ⟨h1, h2⟩
    have := B.le_D
    exact ⟨p - (B.D - B.ds.length) - 1, List.mem_range.mpr (by omega), by omega⟩

theorem Block.rows_countP_le (B : Block) (u : Nat) :
    B.rows.countP (fun p => decide (p ≤ u)) = min B.m (u - B.H) := by
  unfold Block.rows Block.H Block.m
  have : ∀ (k : Nat), ((List.range k).map (fun i => B.D - B.ds.length + i + 1)).countP
      (fun p => decide (p ≤ u)) = min k (u - (B.D - B.ds.length)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.countP_append, ih]
      simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
      by_cases h : B.D - B.ds.length + k + 1 ≤ u
      · simp [h]; omega
      · simp [h]; omega
  exact this B.ds.length

theorem Block.countReserved_eq_of_rows_perm {B : Block} {res : List (Nat × Nat)}
    (hrows : (res.map Prod.fst).Perm B.rows) (u : Nat) :
    countReserved res u = min B.m (u - B.H) := by
  have h1 : countReserved res u = (res.map Prod.fst).countP (fun p => decide (p ≤ u)) := by
    unfold countReserved
    rw [List.countP_map]
    rfl
  rw [h1, hrows.countP_eq, B.rows_countP_le]

/-- Inequality (3): for `u ≤ D`, `min m (u - H) ≤ (m / D) * u`. -/
theorem Block.reserved_le_ratio (B : Block) (u : Nat) :
    ((min B.m (u - B.H) : Nat) : Rat) ≤ (B.m : Rat) / (B.D : Rat) * (u : Rat) := by
  have hD_pos : 0 < B.D := B.D_pos
  have hD_ne : (B.D : Rat) ≠ 0 := rat_natCast_ne_zero hD_pos
  have hnat : min B.m (u - B.H) * B.D ≤ B.m * u := by
    have hle := B.le_D
    unfold Block.m Block.H
    by_cases huH : u ≤ B.D - B.ds.length
    · have : u - (B.D - B.ds.length) = 0 := by omega
      rw [this]; simp
    · by_cases huD : u ≤ B.D
      · have hmin : min B.ds.length (u - (B.D - B.ds.length)) = u - (B.D - B.ds.length) := by omega
        rw [hmin]
        -- `(u - (D - m)) * D ≤ m * u` iff `(D - m) * u ≤ (D - m) * D`, true since `u ≤ D`.
        have h1 : (u - (B.D - B.ds.length)) * B.D + (B.D - B.ds.length) * B.D = u * B.D := by
          rw [← Nat.add_mul]; congr 1; omega
        have h2 : B.ds.length * u + (B.D - B.ds.length) * u = B.D * u := by
          rw [← Nat.add_mul]; congr 1; omega
        have h3 : (B.D - B.ds.length) * u ≤ (B.D - B.ds.length) * B.D :=
          Nat.mul_le_mul_left _ huD
        have hcomm : u * B.D = B.D * u := Nat.mul_comm u B.D
        omega
      · have hmin : min B.ds.length (u - (B.D - B.ds.length)) = B.ds.length := by omega
        rw [hmin]
        exact Nat.mul_le_mul_left _ (by omega)
  have hrat : ((min B.m (u - B.H) : Nat) : Rat) * (B.D : Rat) ≤ (B.m : Rat) * (u : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr hnat
  have hinv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hD_pos))
  have hmul := Rat.mul_le_mul_of_nonneg_right hrat hinv
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hD_ne, Rat.mul_one] at hmul
  have heq : (B.m : Rat) * (u : Rat) * (B.D : Rat)⁻¹ = (B.m : Rat) / (B.D : Rat) * (u : Rat) := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (u : Rat) (B.D : Rat)⁻¹, ← Rat.mul_assoc]
  rwa [heq] at hmul

/-- A valid block reservation reassigns `B.ds` onto `B.rows` with `1 ≤ p ≤ d`. -/
structure BlockReservation (B : Block) where
  res : List (Nat × Nat)
  perm_ds : (res.map Prod.snd).Perm B.ds
  perm_rows : (res.map Prod.fst).Perm B.rows
  legal : ∀ pd ∈ res, 1 ≤ pd.1 ∧ pd.1 ≤ pd.2

/-! ## Section 3: Thin blocks (`2m ≤ D`) -/

/-- The ordered reservation pairing `B.rows` with `B.ds` in order. -/
def Block.orderedReservation (B : Block) : BlockReservation B where
  res := B.rows.zip B.ds
  perm_ds := by
    rw [List.map_snd_zip (Nat.le_of_eq B.rows_length.symm)]
  perm_rows := by
    rw [List.map_fst_zip (Nat.le_of_eq B.rows_length)]
  legal := by
    intro pd hpd
    rcases List.getElem_of_mem hpd with ⟨i, hi, rfl⟩
    have hi_m : i < B.ds.length := by
      rw [List.length_zip, B.rows_length] at hi
      exact (Nat.lt_min.mp hi).2
    rw [List.getElem_zip]
    have hrow : B.rows[i]'(by rw [B.rows_length]; exact hi_m) = B.H + i + 1 := by
      simp [Block.rows]
    rw [hrow]
    exact ⟨by omega, (B.bounds i hi_m).1⟩

/-- **Section 3 (Thin block bound)**: if `2m ≤ D`, the ordered reservation satisfies
`A_B(u) + L_B(u) ≤ α u` for every `u ≥ 0`. -/
theorem thin_block_bound (B : Block) (hthin : 2 * B.m ≤ B.D) :
    ∀ u : Nat, ((countReserved B.orderedReservation.res u +
                 countDue B.orderedReservation.res u : Nat) : Rat) ≤
               B.alpha * (u : Rat) := by
  intro u
  have hres_eq := B.countReserved_eq_of_rows_perm B.orderedReservation.perm_rows u
  rw [hres_eq]
  have halpha_ge : (B.m : Rat) / (B.D : Rat) * (u : Rat) ≤ B.alpha * (u : Rat) :=
    Rat.mul_le_mul_of_nonneg_right B.density_ge_ratio Rat.natCast_nonneg
  refine Rat.le_trans ?_ halpha_ge
  by_cases huD : u ≤ B.D
  · -- For `u ≤ D`, no task is due yet because `p + d ≥ 2p ≥ 2(H + 1) > D ≥ u`.
    have hdue0 : countDue B.orderedReservation.res u = 0 := by
      unfold countDue Block.orderedReservation
      rw [List.countP_eq_zero]
      intro pd hpd
      simp only [decide_eq_true_iff]
      rcases List.getElem_of_mem hpd with ⟨i, hi, rfl⟩
      have hi_m : i < B.ds.length := by
        rw [List.length_zip, B.rows_length] at hi; exact (Nat.lt_min.mp hi).2
      rw [List.getElem_zip]
      have hrow : B.rows[i]'(by rw [B.rows_length]; exact hi_m) = B.H + i + 1 := by
        simp [Block.rows]
      rw [hrow]
      have hb := (B.bounds i hi_m).1
      unfold Block.H Block.m at *
      have := B.le_D
      omega
    rw [hdue0, Nat.add_zero]
    exact B.reserved_le_ratio u
  · -- For `u > D`, `countReserved = m`. Let `c = countDue ≤ m`.
    have hmin : min B.m (u - B.H) = B.m := by
      unfold Block.m Block.H
      have := B.le_D
      omega
    rw [hmin]
    let c := countDue B.orderedReservation.res u
    have hc_le : c ≤ B.m := by
      have h1 := List.countP_le_length (p := fun pd : Nat × Nat => decide (pd.1 + pd.2 ≤ u))
        (l := B.rows.zip B.ds)
      rw [List.length_zip, B.rows_length, Nat.min_self] at h1
      exact h1
    have hD_pos : 0 < B.D := B.D_pos
    have hD_ne : (B.D : Rat) ≠ 0 := rat_natCast_ne_zero hD_pos
    have hnat : (B.m + c) * B.D ≤ B.m * u := by
      by_cases hc0 : c = 0
      · rw [hc0, Nat.add_zero]
        exact Nat.mul_le_mul_left _ (by omega)
      · -- Since `c ≥ 1` tasks have `p_j + d_j ≤ u`, some task with index `j ≥ c - 1` satisfies it,
        -- giving `u ≥ 2(H + c)`.
        have hex : ∃ j < B.m, c - 1 ≤ j ∧ 2 * (B.H + j + 1) ≤ u := by
          apply Classical.byContradiction
          intro hno
          -- Every task with `p_j + d_j ≤ u` must have index `< c - 1`, so at most `c - 1` tasks!
          have hle : c ≤ c - 1 := by
            unfold c countDue Block.orderedReservation
            let z := B.rows.zip B.ds
            have hz_len : z.length = B.m := by
              dsimp only [z]; rw [List.length_zip, B.rows_length]; exact Nat.min_self _
            have hsplit : z = z.take (c - 1) ++ z.drop (c - 1) :=
              (List.take_append_drop (c - 1) z).symm
            have hcnt : z.countP (fun pd => decide (pd.1 + pd.2 ≤ u)) =
                (z.take (c - 1) ++ z.drop (c - 1)).countP (fun pd => decide (pd.1 + pd.2 ≤ u)) :=
              congrArg _ hsplit
            have h1 : (z.take (c - 1)).countP (fun pd => decide (pd.1 + pd.2 ≤ u)) ≤ c - 1 := by
              have := List.countP_le_length (p := fun pd : Nat × Nat => decide (pd.1 + pd.2 ≤ u))
                (l := z.take (c - 1))
              rw [List.length_take] at this
              omega
            have h2 : (z.drop (c - 1)).countP (fun pd => decide (pd.1 + pd.2 ≤ u)) = 0 := by
              rw [List.countP_eq_zero]
              intro pd hpd
              rcases List.getElem_of_mem hpd with ⟨k, hk, rfl⟩
              rw [List.getElem_drop]
              simp only [decide_eq_true_iff]
              have hidx : c - 1 + k < B.m := by
                rw [List.length_drop, hz_len] at hk; omega
              intro hle_u
              apply hno
              refine ⟨c - 1 + k, hidx, by omega, ?_⟩
              dsimp only [z] at hle_u
              rw [List.getElem_zip] at hle_u
              have hrow : B.rows[c - 1 + k]'(by rw [B.rows_length]; exact hidx) =
                  B.H + (c - 1 + k) + 1 := by simp [Block.rows]
              rw [hrow] at hle_u
              have hb : B.H + (c - 1 + k) + 1 ≤ B.ds[c - 1 + k]'hidx := (B.bounds (c - 1 + k) hidx).1
              omega
            change z.countP (fun pd => decide (pd.1 + pd.2 ≤ u)) ≤ c - 1
            rw [hcnt, List.countP_append]
            omega
          omega
        rcases hex with ⟨j, _, hjc, hju⟩
        have hcj : c ≤ j + 1 := Nat.le_add_of_sub_le hjc
        have hu_ge : 2 * (B.H + c) ≤ u := by
          have : 2 * (B.H + c) ≤ 2 * (B.H + j + 1) := by omega
          exact Nat.le_trans this hju
        -- `(m + c) * D ≤ m * (2 * (H + c))` iff `(m - c) * (D - 2m) ≥ 0`.
        have hmul1 : (B.m + c) * B.D ≤ B.m * (2 * (B.H + c)) := by
          have hleD := B.le_D
          have hH : B.H + B.m = B.D := by
            change (B.D - B.ds.length) + B.ds.length = B.D
            omega
          have heq : (B.m + c) * B.D + (B.m - c) * (B.D - 2 * B.m) = B.m * (2 * (B.H + c)) := by
            obtain ⟨r, hr⟩ : ∃ r, B.m = c + r := ⟨B.m - c, by omega⟩
            obtain ⟨s, hs⟩ : ∃ s, B.D = 2 * B.m + s := ⟨B.D - 2 * B.m, by omega⟩
            have hH' : B.H = B.m + s := by omega
            have hm_c : B.m - c = r := by omega
            have hD_2m : B.D - 2 * B.m = s := by omega
            rw [hm_c, hD_2m, hH', hs, hr]
            simp only [Nat.mul_add, Nat.add_mul]
            have h1 : c * (2 * c) = 2 * (c * c) := Nat.mul_left_comm c 2 c
            have h2 : c * (2 * r) = 2 * (c * r) := Nat.mul_left_comm c 2 r
            have h3 : r * (2 * c) = 2 * (c * r) := by rw [Nat.mul_left_comm, Nat.mul_comm r c]
            have h4 : r * (2 * r) = 2 * (r * r) := Nat.mul_left_comm r 2 r
            have h5 : c * (2 * s) = 2 * (c * s) := Nat.mul_left_comm c 2 s
            have h6 : r * (2 * s) = 2 * (r * s) := Nat.mul_left_comm r 2 s
            have h7 : r * c = c * r := Nat.mul_comm r c
            omega
          omega
        exact Nat.le_trans hmul1 (Nat.mul_le_mul_left B.m hu_ge)
    have hrat : ((B.m + c : Nat) : Rat) * (B.D : Rat) ≤ (B.m : Rat) * (u : Rat) := by
      rw [← Rat.natCast_mul, ← Rat.natCast_mul]
      exact Rat.natCast_le_natCast.mpr hnat
    have hinv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hD_pos))
    have hmul := Rat.mul_le_mul_of_nonneg_right hrat hinv
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hD_ne, Rat.mul_one] at hmul
    have heq : (B.m : Rat) * (u : Rat) * (B.D : Rat)⁻¹ = (B.m : Rat) / (B.D : Rat) * (u : Rat) := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (u : Rat) (B.D : Rat)⁻¹, ← Rat.mul_assoc]
    rwa [heq] at hmul

/-! ## Section 4: Heavy blocks (`2m > D`) -/

/-- Excess density `β = α D - m = ∑ g_j / d_j ≥ 0`. -/
def Block.beta (B : Block) : Rat :=
  B.alpha * (B.D : Rat) - (B.m : Rat)

theorem Block.beta_nonneg (B : Block) : (0 : Rat) ≤ B.beta := by
  unfold Block.beta
  have h1 := Rat.mul_le_mul_of_nonneg_right B.density_ge_ratio (Rat.natCast_nonneg (a := B.D))
  rw [Rat.div_mul_cancel (rat_natCast_ne_zero B.D_pos)] at h1
  exact (Rat.le_iff_sub_nonneg _ _).mp h1

/-- Deficit `g_j = D - d_j` for task `j < m`. -/
def Block.deficit (B : Block) (j : Nat) (hj : j < B.m) : Nat :=
  B.D - B.ds[j]'hj

/-- Sum of `g_j / d_j` over a prefix `0 ≤ j < len`. -/
private def deficitDensitySum (D : Nat) : List Nat → Rat
  | [] => 0
  | d :: ds => ((D - d : Nat) : Rat) / (d : Rat) + deficitDensitySum D ds

private theorem deficitDensitySum_eq (D : Nat) (ds : List Nat)
    (hpos : AllPos ds) (hle : ∀ d ∈ ds, d ≤ D) :
    deficitDensitySum D ds = density ds * (D : Rat) - (ds.length : Rat) := by
  induction ds with
  | nil =>
    change (0 : Rat) = (0 : Rat) * (D : Rat) - ((0 : Nat) : Rat)
    rw [Rat.zero_mul, show ((0 : Nat) : Rat) = (0 : Rat) from rfl, Rat.sub_self]
  | cons d ds ih =>
    rw [allPos_cons] at hpos
    have hd_le : d ≤ D := hle d (by simp)
    have hds_le : ∀ x ∈ ds, x ≤ D := fun x hx => hle x (by simp [hx])
    rw [deficitDensitySum, ih hpos.2 hds_le, density_cons, List.length_cons,
        Rat.add_mul, Rat.natCast_add, show ((1 : Nat) : Rat) = (1 : Rat) from rfl]
    have hterm : ((D - d : Nat) : Rat) / (d : Rat) = (1 : Rat) / (d : Rat) * (D : Rat) - 1 := by
      have hd_ne : (d : Rat) ≠ 0 := rat_natCast_ne_zero hpos.1
      have hD_eq : ((D - d : Nat) : Rat) + (d : Rat) = (D : Rat) := by
        rw [← Rat.natCast_add]; congr 1; omega
      have hmul : ((D - d : Nat) : Rat) / (d : Rat) * (d : Rat) =
          ((1 : Rat) / (d : Rat) * (D : Rat) - 1) * (d : Rat) := by
        rw [Rat.div_mul_cancel hd_ne, rat_sub_mul, Rat.one_mul,
            Rat.mul_comm ((1 : Rat) / (d : Rat)) (D : Rat), Rat.mul_assoc,
            Rat.div_mul_cancel hd_ne, Rat.mul_one]
        have hsub : (D : Rat) - (d : Rat) = ((D - d : Nat) : Rat) := by
          rw [← hD_eq, Rat.add_sub_cancel]
        exact hsub.symm
      have h' := congrArg (· * (d : Rat)⁻¹) hmul
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hd_ne, Rat.mul_one,
          Rat.mul_assoc, Rat.mul_inv_cancel _ hd_ne, Rat.mul_one] at h'
      exact h'
    rw [hterm]
    -- `(a - 1) + (b - c) = (a + b) - (c + 1)`
    have hring : ∀ (a b c : Rat), (a - 1) + (b - c) = (a + b) - (c + 1) := by
      intro a b c
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
      ac_rfl
    exact hring _ _ _

private theorem deficitDensitySum_nonneg (D : Nat) (ds : List Nat) :
    (0 : Rat) ≤ deficitDensitySum D ds := by
  induction ds with
  | nil => exact Rat.le_refl
  | cons d ds ih =>
    rw [deficitDensitySum]
    have h1 : (0 : Rat) ≤ ((D - d : Nat) : Rat) / (d : Rat) := by
      rw [Rat.div_def]
      have hinv : (0 : Rat) ≤ (d : Rat)⁻¹ := by
        cases d with
        | zero => simp [Rat.inv_zero]
        | succ k => exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos k)))
      exact Rat.mul_nonneg Rat.natCast_nonneg hinv
    exact Rat.add_nonneg h1 ih

private theorem deficitDensitySum_append (D : Nat) (l₁ l₂ : List Nat) :
    deficitDensitySum D (l₁ ++ l₂) = deficitDensitySum D l₁ + deficitDensitySum D l₂ := by
  induction l₁ with
  | nil => simp [deficitDensitySum, Rat.zero_add]
  | cons d ds ih =>
    simp only [List.cons_append, deficitDensitySum, ih, Rat.add_assoc]

/-- Prefix sum of deficits `S(k) = ∑_{j < k} (D - ds[j])`. -/
private def deficitPrefixSum (D : Nat) (ds : List Nat) (k : Nat) : Nat :=
  ((ds.take k).map (fun d => D - d)).sum

private theorem deficitPrefixSum_div_le_beta (B : Block) {i : Nat} (hi : i < B.m) :
    (deficitPrefixSum B.D B.ds (i + 1) : Rat) / (B.ds[i]'hi : Rat) ≤ B.beta := by
  have hbeta_eq : B.beta = deficitDensitySum B.D B.ds := by
    unfold Block.beta Block.alpha Block.m
    exact (deficitDensitySum_eq B.D B.ds B.allPos (fun d hd => by
      rcases List.getElem_of_mem hd with ⟨j, hj, rfl⟩
      exact (B.bounds j hj).2)).symm
  rw [hbeta_eq]
  have hsplit : B.ds = B.ds.take (i + 1) ++ B.ds.drop (i + 1) :=
    (List.take_append_drop (i + 1) B.ds).symm
  have hsum_ge : deficitDensitySum B.D (B.ds.take (i + 1)) ≤ deficitDensitySum B.D B.ds := by
    have heq : deficitDensitySum B.D B.ds =
        deficitDensitySum B.D (B.ds.take (i + 1)) + deficitDensitySum B.D (B.ds.drop (i + 1)) := by
      rw [← deficitDensitySum_append, ← hsplit]
    rw [heq]
    have hnn := deficitDensitySum_nonneg B.D (B.ds.drop (i + 1))
    have h : deficitDensitySum B.D (B.ds.take (i + 1)) + 0 ≤
        deficitDensitySum B.D (B.ds.take (i + 1)) + deficitDensitySum B.D (B.ds.drop (i + 1)) :=
      Rat.add_le_add_left.mpr hnn
    rwa [Rat.add_zero] at h
  refine Rat.le_trans ?_ hsum_ge
  -- Every element `d ∈ B.ds.take (i + 1)` satisfies `0 < d ≤ B.ds[i]`, so `(D - d) / d ≥ (D - d) / B.ds[i]`.
  have hdi_pos : 0 < B.ds[i]'hi := B.allPos _ (List.getElem_mem hi)
  have hterm_le : ∀ (l : List Nat), AllPos l → (∀ d ∈ l, d ≤ B.ds[i]'hi) →
      ((l.map (fun d => B.D - d)).sum : Rat) / (B.ds[i]'hi : Rat) ≤ deficitDensitySum B.D l := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp [deficitDensitySum, Rat.div_def]
    | cons d ds ih =>
      intro hpos hle
      rw [allPos_cons] at hpos
      simp only [List.map_cons, List.sum_cons, deficitDensitySum, Rat.natCast_add]
      rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]
      have h1 : ((B.D - d : Nat) : Rat) / (B.ds[i]'hi : Rat) ≤ ((B.D - d : Nat) : Rat) / (d : Rat) := by
        rw [Rat.div_def, Rat.div_def]
        have hinv := rat_inv_nat_anti hpos.1 (hle d (by simp))
        rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul] at hinv
        exact Rat.mul_le_mul_of_nonneg_left hinv Rat.natCast_nonneg
      have h2 := ih hpos.2 (fun x hx => hle x (by simp [hx]))
      exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
  apply hterm_le
  · intro d hd
    exact B.allPos d (List.mem_of_mem_take hd)
  · intro d hd
    rcases List.getElem_of_mem hd with ⟨j, hj, rfl⟩
    rw [List.getElem_take]
    rw [List.length_take] at hj
    by_cases hji : j = i
    · subst hji; exact Nat.le_refl _
    · exact List.pairwise_iff_getElem.mp B.sorted j i (by omega) hi (by omega)

/-- Helper: when `β = 0`, every deadline in `B.ds` equals `B.D` and `B.alpha = B.m / B.D`. -/
private theorem heavy_block_beta_zero (B : Block) (hbeta0 : B.beta = 0) :
    ∀ u : Nat, ((countReserved B.orderedReservation.res u +
                 countDue B.orderedReservation.res u : Nat) : Rat) <
               B.alpha * (u : Rat) + 1 := by
  have halpha_eq : B.alpha = (B.m : Rat) / (B.D : Rat) := by
    unfold Block.beta at hbeta0
    have h1 : B.alpha * (B.D : Rat) = (B.m : Rat) := by
      have := congrArg (· + (B.m : Rat)) hbeta0
      simp only [Rat.zero_add] at this
      rw [Rat.sub_add_cancel] at this
      exact this
    have hD_ne : (B.D : Rat) ≠ 0 := rat_natCast_ne_zero B.D_pos
    have h2 := congrArg (· * (B.D : Rat)⁻¹) h1
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hD_ne, Rat.mul_one, ← Rat.div_def] at h2
    exact h2
  have hall_D : ∀ (i : Nat) (hi : i < B.m), B.ds[i]'hi = B.D := by
    intro i hi
    apply Classical.byContradiction
    intro hne
    have hlt : B.ds[i]'hi < B.D := Nat.lt_of_le_of_ne (B.bounds i hi).2 hne
    have hpos_def : (0 : Rat) < (deficitPrefixSum B.D B.ds (i + 1) : Rat) / (B.ds[i]'hi : Rat) := by
      have hsum_pos : 0 < deficitPrefixSum B.D B.ds (i + 1) := by
        unfold deficitPrefixSum
        have hmem : B.D - B.ds[i]'hi ∈ (B.ds.take (i + 1)).map (fun d => B.D - d) := by
          rw [List.mem_map]
          refine ⟨B.ds[i]'hi, ?_, rfl⟩
          have h : i < (B.ds.take (i + 1)).length := by
            rw [List.length_take]; exact Nat.lt_min.mpr ⟨Nat.lt_succ_self i, hi⟩
          have hget : (B.ds.take (i + 1))[i]'h = B.ds[i]'hi := List.getElem_take
          rw [← hget]
          exact List.getElem_mem h
        have : ∀ (l : List Nat) (x : Nat), x ∈ l → 0 < x → 0 < l.sum := by
          intro l x hx hxpos
          induction l with
          | nil => cases hx
          | cons a as ih =>
            simp only [List.mem_cons] at hx
            simp only [List.sum_cons]
            rcases hx with rfl | hx
            · omega
            · have := ih hx; omega
        exact this _ (B.D - B.ds[i]'hi) hmem (by omega)
      rw [Rat.div_def]
      exact Rat.mul_pos (Rat.natCast_pos.mpr hsum_pos)
        (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (B.allPos _ (List.getElem_mem hi))))
    have hle := deficitPrefixSum_div_le_beta B hi
    rw [hbeta0] at hle
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hpos_def hle)
  intro u
  have hle_exact : ((countReserved B.orderedReservation.res u +
                     countDue B.orderedReservation.res u : Nat) : Rat) ≤ B.alpha * (u : Rat) := by
    rw [halpha_eq, B.countReserved_eq_of_rows_perm B.orderedReservation.perm_rows u]
    -- Since all deadlines equal `D`, `p + d ≤ u` iff `p ≤ u - D` (when `u ≥ D`) and false when `u < D`.
    have hdue_eq : countDue B.orderedReservation.res u =
        if u < B.D then 0 else min B.m (u - B.D - B.H) := by
      by_cases hu : u < B.D
      · simp only [hu, ↓reduceIte]
        unfold countDue Block.orderedReservation
        rw [List.countP_eq_zero]
        intro pd hpd
        simp only [decide_eq_true_iff]
        rcases List.getElem_of_mem hpd with ⟨i, hi, rfl⟩
        have hi_m : i < B.m := by
          rw [List.length_zip, B.rows_length] at hi; exact (Nat.lt_min.mp hi).2
        rw [List.getElem_zip, hall_D i hi_m]
        have hrow : B.rows[i]'(by rw [B.rows_length]; exact hi_m) = B.H + i + 1 := by
          simp [Block.rows]
        rw [hrow]
        omega
      · simp only [hu, ↓reduceIte]
        have h1 : countDue B.orderedReservation.res u =
            countReserved B.orderedReservation.res (u - B.D) := by
          unfold countDue countReserved Block.orderedReservation
          have hlen : B.rows.length = B.ds.length := B.rows_length
          have : ∀ (k : Nat) (hk : k ≤ B.m),
              ((B.rows.zip B.ds).take k).countP (fun pd => decide (pd.1 + pd.2 ≤ u)) =
              ((B.rows.zip B.ds).take k).countP (fun pd => decide (pd.1 ≤ u - B.D)) := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              have hlt : k < (B.rows.zip B.ds).length := by
                rw [List.length_zip, B.rows_length, Nat.min_self]; omega
              rw [List.take_succ_eq_append_getElem hlt, List.countP_append, List.countP_append,
                  ih (by omega)]
              simp only [List.countP_cons, List.countP_nil]
              rw [List.getElem_zip, hall_D k (by omega)]
              have hiff : (B.rows[k]'(by rw [B.rows_length]; omega) + B.D ≤ u) ↔
                  (B.rows[k]'(by rw [B.rows_length]; omega) ≤ u - B.D) := by omega
              by_cases hp : B.rows[k]'(by rw [B.rows_length]; omega) ≤ u - B.D
              · simp [hp, hiff.mpr hp]
              · have hp' : ¬ (B.rows[k]'(by rw [B.rows_length]; omega) + B.D ≤ u) :=
                  fun h => hp (hiff.mp h)
                simp [hp, hp']
          have hfull : (B.rows.zip B.ds).take B.m = B.rows.zip B.ds :=
            List.take_of_length_le (by rw [List.length_zip, B.rows_length, Nat.min_self]; exact Nat.le_refl _)
          have hres := this B.m (Nat.le_refl _)
          rwa [hfull] at hres
        rw [h1, B.countReserved_eq_of_rows_perm B.orderedReservation.perm_rows (u - B.D)]
    rw [hdue_eq]
    by_cases hu : u < B.D
    · simp only [hu, ↓reduceIte, Nat.add_zero]
      exact B.reserved_le_ratio u
    · simp only [hu, ↓reduceIte]
      have hmin1 : min B.m (u - B.H) = B.m := Nat.min_eq_left (by
        have := B.le_D
        change B.ds.length ≤ u - (B.D - B.ds.length)
        omega)
      rw [hmin1, Rat.natCast_add]
      have h2 := B.reserved_le_ratio (u - B.D)
      have hadd : (B.m : Rat) + (B.m : Rat) / (B.D : Rat) * ((u - B.D : Nat) : Rat) =
          (B.m : Rat) / (B.D : Rat) * (u : Rat) := by
        have hD_ne : (B.D : Rat) ≠ 0 := rat_natCast_ne_zero B.D_pos
        have hm_eq : (B.m : Rat) = (B.m : Rat) / (B.D : Rat) * (B.D : Rat) := by
          rw [Rat.div_mul_cancel hD_ne]
        have h3 : (B.m : Rat) + (B.m : Rat) / (B.D : Rat) * ((u - B.D : Nat) : Rat) =
            (B.m : Rat) / (B.D : Rat) * (B.D : Rat) + (B.m : Rat) / (B.D : Rat) * ((u - B.D : Nat) : Rat) :=
          congrArg (· + _) hm_eq
        rw [h3, ← Rat.mul_add, ← Rat.natCast_add]
        congr 2
        omega
      rw [← hadd]
      exact Rat.add_le_add_left.mpr h2
  have hlt : B.alpha * (u : Rat) + 0 < B.alpha * (u : Rat) + 1 :=
    Rat.add_lt_add_left.mpr (by decide)
  rw [Rat.add_zero] at hlt
  exact rat_lt_of_le_of_lt hle_exact hlt

/-- **Section 4 (Heavy block bound)**: for any block `B` (in particular when `2m > D`),
there exists a valid `BlockReservation B` such that
`A_B(u) + L_B(u) < α u + 1` for every `u ≥ 0`. -/
theorem heavy_block_reservation (B : Block) :
    ∃ R : BlockReservation B,
      ∀ u : Nat, ((countReserved R.res u + countDue R.res u : Nat) : Rat) <
                 B.alpha * (u : Rat) + 1 := by
  by_cases hbeta0 : B.beta = 0
  · exact ⟨B.orderedReservation, heavy_block_beta_zero B hbeta0⟩
  have hbeta_pos : (0 : Rat) < B.beta :=
    Rat.lt_of_le_of_ne B.beta_nonneg (fun h => hbeta0 h.symm)
  have hbeta_ne : B.beta ≠ 0 := hbeta0
  have halpha_pos : (0 : Rat) < B.alpha := B.alpha_pos
  -- Large deficits: those with `g_i > β / α`, i.e., `β < α * g_i`.
  -- Since `ds` is nondecreasing, `g_i = D - ds[i]` is nonincreasing, so large deficits form a prefix of length `h`.
  let isLarge (d : Nat) : Bool := decide (B.beta < B.alpha * ((B.D - d : Nat) : Rat))
  let largeDs := B.ds.takeWhile isLarge
  let h := largeDs.length
  have hh_le : h ≤ B.m := by
    have hsp := List.takeWhile_append_dropWhile (p := isLarge) (l := B.ds)
    have hlen : largeDs.length + (B.ds.dropWhile isLarge).length = B.ds.length := by
      rw [← List.length_append]
      exact congrArg List.length hsp
    change largeDs.length ≤ B.ds.length
    omega
  -- Every index `< h` is large, and every index `≥ h` is small (since `ds` is sorted).
  have hlarge_spec : ∀ (i : Nat) (hi : i < h),
      B.beta < B.alpha * ((B.D - B.ds[i]'(Nat.lt_of_lt_of_le hi hh_le) : Nat) : Rat) := by
    intro i hi
    have hmem : (B.ds.takeWhile isLarge)[i]'hi ∈ B.ds.takeWhile isLarge := List.getElem_mem hi
    have htrue : isLarge ((B.ds.takeWhile isLarge)[i]'hi) = true := by
      have : ∀ (l : List Nat) (x : Nat), x ∈ l.takeWhile isLarge → isLarge x = true := by
        intro l x
        induction l with
        | nil => intro hx; cases hx
        | cons a as ih =>
          simp only [List.takeWhile_cons]
          cases ha : isLarge a with
          | false => intro hx; cases hx
          | true =>
            intro hx
            cases List.mem_cons.mp hx with
            | inl heq => subst heq; exact ha
            | inr hmem' => exact ih hmem'
      exact this B.ds _ hmem
    have hget : (B.ds.takeWhile isLarge)[i]'hi = B.ds[i]'(Nat.lt_of_lt_of_le hi hh_le) := by
      have hsp := List.takeWhile_append_dropWhile (p := isLarge) (l := B.ds)
      have h1 : (B.ds.takeWhile isLarge ++ B.ds.dropWhile isLarge)[i]'(by rw [hsp]; exact Nat.lt_of_lt_of_le hi hh_le) =
          (B.ds.takeWhile isLarge)[i]'hi := List.getElem_append_left hi
      simpa [hsp] using h1.symm
    rw [← hget]
    exact of_decide_eq_true htrue
  have hsmall_spec : ∀ (i : Nat) (hi1 : h ≤ i) (hi2 : i < B.m),
      B.alpha * ((B.D - B.ds[i]'hi2 : Nat) : Rat) ≤ B.beta := by
    intro i hi1 hi2
    have hhh : h < B.m := Nat.lt_of_le_of_lt hi1 hi2
    have hnot : isLarge (B.ds[h]'hhh) = false := by
      have hsplit := List.takeWhile_append_dropWhile (p := isLarge) (l := B.ds)
      cases hdrop : B.ds.dropWhile isLarge with
      | nil =>
        have hlen := congrArg List.length hsplit
        rw [hdrop, List.append_nil] at hlen
        change h = B.m at hlen
        omega
      | cons d rest =>
        have hhead_false : isLarge d = false := by
          have : ∀ (l : List Nat), l.dropWhile isLarge = d :: rest → isLarge d = false := by
            intro l
            induction l with
            | nil => intro h0; cases h0
            | cons a as ih =>
              simp only [List.dropWhile_cons]
              cases ha : isLarge a with
              | true => exact ih
              | false => intro h0; cases h0; exact ha
          exact this B.ds hdrop
        have hget : B.ds[h]'hhh = d := by
          have h1 : (largeDs ++ d :: rest)[h]'(by rw [← hdrop, hsplit]; exact hhh) = d := by
            rw [List.getElem_append_right (Nat.le_refl h)]
            simp [h]
          have h2 : largeDs ++ d :: rest = B.ds := by rw [← hdrop]; exact hsplit
          have h3 : B.ds[h]'hhh = (largeDs ++ d :: rest)[h]'(by rw [h2]; exact hhh) :=
            List.getElem_of_eq h2.symm _
          rw [h3, h1]
        rwa [hget]
    have hle_h : B.alpha * ((B.D - B.ds[h]'hhh : Nat) : Rat) ≤ B.beta := by
      have hnot' : ¬ (B.beta < B.alpha * ((B.D - B.ds[h]'hhh : Nat) : Rat)) :=
        of_decide_eq_false hnot
      exact Rat.not_lt.mp hnot'
    have hds_le : B.ds[h]'hhh ≤ B.ds[i]'hi2 := by
      by_cases heq : h = i
      · subst heq; exact Nat.le_refl _
      · exact List.pairwise_iff_getElem.mp B.sorted h i hhh hi2 (by omega)
    have hg_le : B.D - B.ds[i]'hi2 ≤ B.D - B.ds[h]'hhh := by omega
    have hmul := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hg_le)
      (Rat.le_of_lt halpha_pos)
    exact Rat.le_trans hmul hle_h
  -- For `i < h`, define `S_i = deficitPrefixSum B.D B.ds (i + 1)`, `e_i = ⌈S_i / β⌉`, `p'_i = max (H + i + 1) e_i`.
  let S (i : Nat) : Nat := deficitPrefixSum B.D B.ds (i + 1)
  let e (i : Nat) : Nat := ratCeil ((S i : Rat) / B.beta)
  let p' (i : Nat) : Nat := max (B.H + i + 1) (e i)
  have hS_step : ∀ (i : Nat) (hi : i + 1 < B.m),
      S (i + 1) = S i + (B.D - B.ds[i + 1]'hi) := by
    intro i hi
    unfold S deficitPrefixSum
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
    simp
  have hS_zero : ∀ (h0 : 0 < B.m), S 0 = B.D - B.ds[0]'h0 := by
    intro h0
    unfold S deficitPrefixSum
    have : B.ds.take 1 = [B.ds[0]'h0] := by
      rw [List.take_succ_eq_append_getElem h0]; simp
    rw [this]; simp
  have he_le_d : ∀ (i : Nat) (hi : i < h),
      e i ≤ B.ds[i]'(Nat.lt_of_lt_of_le hi hh_le) := by
    intro i hi
    have hi_m : i < B.m := Nat.lt_of_lt_of_le hi hh_le
    apply ratCeil_le_of_le_nat
    · rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos))
    · have h1 := deficitPrefixSum_div_le_beta B hi_m
      have hd_pos : 0 < B.ds[i]'hi_m := B.allPos _ (List.getElem_mem hi_m)
      have hmul := Rat.mul_le_mul_of_nonneg_right h1 (Rat.natCast_nonneg (a := B.ds[i]'hi_m))
      rw [Rat.div_mul_cancel (rat_natCast_ne_zero hd_pos)] at hmul
      have hmul2 := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos))
      rw [Rat.mul_comm B.beta (B.ds[i]'hi_m : Rat), Rat.mul_assoc,
          Rat.mul_inv_cancel _ hbeta_ne, Rat.mul_one, ← Rat.div_def] at hmul2
      exact hmul2
  -- For `i < h`, `g_i > β / α ≥ β`, so `g_i / β > 1`, hence `e_0 ≥ 1` and `e` is strictly increasing.
  have hg_gt_beta : ∀ (i : Nat) (hi : i < h),
      B.beta < ((B.D - B.ds[i]'(Nat.lt_of_lt_of_le hi hh_le) : Nat) : Rat) := by
    intro i hi
    have h1 := hlarge_spec i hi
    have h2 : B.alpha * ((B.D - B.ds[i]'(Nat.lt_of_lt_of_le hi hh_le) : Nat) : Rat) ≤
        ((B.D - B.ds[i]'(Nat.lt_of_lt_of_le hi hh_le) : Nat) : Rat) := by
      have h := Rat.mul_le_mul_of_nonneg_right B.density_le_one
        (Rat.natCast_nonneg (a := B.D - B.ds[i]'(Nat.lt_of_lt_of_le hi hh_le)))
      rwa [Rat.one_mul] at h
    exact rat_lt_of_lt_of_le h1 h2
  have he_pos : ∀ (i : Nat) (hi : i < h), 1 ≤ e i := by
    intro i hi
    have h0 : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    have hS_pos : B.beta < (S i : Rat) := by
      have hmono : ∀ j, j < h → S 0 ≤ S j := by
        intro j
        induction j with
        | zero => intro _; exact Nat.le_refl _
        | succ j ih =>
          intro hj
          rw [hS_step j (Nat.lt_of_lt_of_le hj hh_le)]
          have := ih (by omega)
          omega
      have h0_gt : B.beta < (S 0 : Rat) := by
        rw [hS_zero (Nat.lt_of_lt_of_le h0 hh_le)]
        exact hg_gt_beta 0 h0
      exact rat_lt_of_lt_of_le h0_gt (Rat.natCast_le_natCast.mpr (hmono i hi))
    have hdiv_gt : (1 : Rat) < (S i : Rat) / B.beta := by
      have hmul := Rat.mul_lt_mul_of_pos_right hS_pos (Rat.inv_pos.mpr hbeta_pos)
      rwa [Rat.mul_inv_cancel _ hbeta_ne, ← Rat.div_def] at hmul
    have hle := le_ratCeil (x := (S i : Rat) / B.beta)
      (by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos)))
    have h1 : ((0 : Nat) : Rat) < (e i : Rat) := rat_lt_of_lt_of_le (rat_lt_trans (by decide) hdiv_gt) hle
    exact Rat.natCast_lt_natCast.mp h1
  have he_step : ∀ (i : Nat) (hi : i + 1 < h), e i + 1 ≤ e (i + 1) := by
    intro i hi
    have hi_m : i + 1 < B.m := Nat.lt_of_lt_of_le hi hh_le
    have hdiv_gt : (1 : Rat) < ((B.D - B.ds[i + 1]'hi_m : Nat) : Rat) / B.beta := by
      have hmul := Rat.mul_lt_mul_of_pos_right (hg_gt_beta (i + 1) hi) (Rat.inv_pos.mpr hbeta_pos)
      rwa [Rat.mul_inv_cancel _ hbeta_ne, ← Rat.div_def] at hmul
    have hle : (S i : Rat) / B.beta + ((1 : Nat) : Rat) ≤ (S (i + 1) : Rat) / B.beta := by
      rw [Rat.div_def, Rat.div_def, hS_step i hi_m, Rat.natCast_add, Rat.add_mul,
          ← Rat.div_def, ← Rat.div_def]
      exact Rat.add_le_add_left.mpr (Rat.le_of_lt (show ((1 : Nat) : Rat) < _ from hdiv_gt))
    exact ratCeil_add_nat_le
      (by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos)))
      (by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos)))
      hle
  -- Also `i + 1 ≤ α * e_i` for every `i < h`.
  have hrow_le_alpha_e : ∀ (i : Nat) (hi : i < h),
      ((i + 1 : Nat) : Rat) ≤ B.alpha * (e i : Rat) := by
    intro i hi
    have hS_lb : ((i + 1 : Nat) : Rat) * B.beta ≤ B.alpha * (S i : Rat) := by
      induction i with
      | zero =>
        rw [hS_zero (Nat.lt_of_lt_of_le hi hh_le)]
        simp only [Nat.zero_add]
        rw [show ((1 : Nat) : Rat) = (1 : Rat) from rfl, Rat.one_mul]
        exact Rat.le_of_lt (hlarge_spec 0 hi)
      | succ i ih =>
        rw [hS_step i (Nat.lt_of_lt_of_le hi hh_le), Rat.natCast_add (i + 1) 1,
            Rat.natCast_add (S i), Rat.mul_add, Rat.add_mul]
        rw [show ((1 : Nat) : Rat) = (1 : Rat) from rfl, Rat.one_mul]
        have h1 := ih (by omega)
        have h2 := Rat.le_of_lt (hlarge_spec (i + 1) hi)
        exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
    have hmul := Rat.mul_le_mul_of_nonneg_right hS_lb (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos))
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hbeta_ne, Rat.mul_one,
        Rat.mul_assoc, ← Rat.div_def] at hmul
    have hceil := le_ratCeil (x := (S i : Rat) / B.beta)
      (by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos)))
    exact Rat.le_trans hmul (Rat.mul_le_mul_of_nonneg_left hceil (Rat.le_of_lt halpha_pos))
  -- `p' i` is strictly increasing on `0 .. h - 1` and lies in `B.rows` and `≤ B.ds[i]`.
  have hp'_step : ∀ (i : Nat) (hi : i + 1 < h), p' i < p' (i + 1) := by
    intro i hi
    have := he_step i hi
    dsimp only [p']
    omega
  have hp'_bounds : ∀ (i : Nat) (hi : i < h),
      B.H + 1 ≤ p' i ∧ p' i ≤ B.ds[i]'(Nat.lt_of_lt_of_le hi hh_le) ∧ p' i ≤ B.D := by
    intro i hi
    have hi_m : i < B.m := Nat.lt_of_lt_of_le hi hh_le
    have hb := B.bounds i hi_m
    have he := he_le_d i hi
    dsimp only [p', Block.H, Block.m] at *
    omega
  -- Construct `largeRows`, `remRows`, `largeRes`, `smallRes`.
  let largeRows : List Nat := (List.range h).map p'
  let remRows : List Nat := B.rows.filter (fun p => decide (p ∉ largeRows))
  let largeRes : List (Nat × Nat) :=
    (List.finRange h).map (fun i => (p' i.val, B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le)))
  let smallRes : List (Nat × Nat) := remRows.zip (B.ds.drop h)
  have hlargeRows_pw : largeRows.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_map, List.length_range] at hi hj
    simp only [largeRows, List.getElem_map, List.getElem_range]
    have : ∀ d, i + d + 1 < h → p' i < p' (i + d + 1) := by
      intro d
      induction d with
      | zero => intro hd; exact hp'_step i hd
      | succ d ih =>
        intro hd
        exact Nat.lt_trans (ih (by omega)) (hp'_step (i + d + 1) hd)
    have hdiff : j = i + (j - i - 1) + 1 := by omega
    rw [hdiff]
    exact this (j - i - 1) (by omega)
  have hlargeRows_nodup : largeRows.Nodup := hlargeRows_pw.imp Nat.ne_of_lt
  have hlargeRows_sub : ∀ p ∈ largeRows, p ∈ B.rows := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rw [B.rows_mem]
    have hb := hp'_bounds i hi
    exact ⟨hb.1, hb.2.2⟩
  have hrows_nodup : B.rows.Nodup := by
    unfold Block.rows
    have hpw : ((List.range B.m).map (fun i => B.H + i + 1)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range]
      omega
    exact hpw.imp Nat.ne_of_lt
  have hrows_perm : (largeRows ++ remRows).Perm B.rows := by
    -- Every element of `B.rows` appears either in `largeRows` or in `remRows` (both `Nodup` and disjoint).
    have hnodup_app : (largeRows ++ remRows).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlargeRows_nodup, hrows_nodup.filter _, ?_⟩
      intro a ha b hb heq
      subst heq
      rw [List.mem_filter, decide_eq_true_iff] at hb
      exact hb.2 ha
    exact (List.perm_ext_iff_of_nodup hnodup_app hrows_nodup).mpr (fun p => by
      rw [List.mem_append, List.mem_filter, decide_eq_true_iff]
      constructor
      · rintro (hp | ⟨hp, _⟩)
        · exact hlargeRows_sub p hp
        · exact hp
      · intro hp
        by_cases hmem : p ∈ largeRows
        · exact Or.inl hmem
        · exact Or.inr ⟨hp, hmem⟩)
  have hremRows_len : remRows.length = B.m - h := by
    have hlen := hrows_perm.length_eq
    rw [List.length_append, List.length_map, List.length_range, B.rows_length] at hlen
    omega
  have hremRows_pw : remRows.Pairwise (· < ·) := by
    have hpw : B.rows.Pairwise (· < ·) := by
      unfold Block.rows
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range]
      omega
    exact hpw.filter _
  -- Verify `smallRes` is legal: for each `j < m - h`, `remRows[j] ≤ B.ds[h + j]`.
  have hsmall_legal : ∀ (j : Nat) (hj : j < B.m - h),
      remRows[j]'(by rw [hremRows_len]; exact hj) ≤ B.ds[h + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' hj) (Nat.le_refl _)) := by
    intro j hj
    have hhj : h + j < B.m := by omega
    let d := B.ds[h + j]'hhj
    have hcnt_all : h + j + 1 ≤ B.rows.countP (fun p => decide (p ≤ d)) := by
      rw [B.rows_countP_le]
      have hb : B.H + (h + j) + 1 ≤ d := (B.bounds (h + j) hhj).1
      have h1 : h + j + 1 ≤ B.m := by omega
      have h2 : h + j + 1 ≤ d - B.H := by omega
      exact Nat.le_min.mpr ⟨h1, h2⟩
    have hcnt_split : B.rows.countP (fun p => decide (p ≤ d)) =
        largeRows.countP (fun p => decide (p ≤ d)) + remRows.countP (fun p => decide (p ≤ d)) := by
      rw [← hrows_perm.countP_eq, List.countP_append]
    have hcnt_large : largeRows.countP (fun p => decide (p ≤ d)) ≤ h := by
      have := List.countP_le_length (p := fun p => decide (p ≤ d)) (l := largeRows)
      rw [List.length_map, List.length_range] at this
      exact this
    have hcnt_rem : j + 1 ≤ remRows.countP (fun p => decide (p ≤ d)) := by omega
    -- Since `remRows` is strictly increasing and has `≥ j + 1` elements `≤ d`, `remRows[j] ≤ d`.
    apply Classical.byContradiction
    intro hgt
    have hle_j : remRows.countP (fun p => decide (p ≤ d)) ≤ j := by
      have hsp : remRows = remRows.take j ++ remRows.drop j := (List.take_append_drop j remRows).symm
      have hc : remRows.countP (fun p => decide (p ≤ d)) =
          (remRows.take j ++ remRows.drop j).countP (fun p => decide (p ≤ d)) := congrArg _ hsp
      rw [hc, List.countP_append]
      have h1 : (remRows.take j).countP (fun p => decide (p ≤ d)) ≤ j := by
        have := List.countP_le_length (p := fun p => decide (p ≤ d)) (l := remRows.take j)
        rw [List.length_take] at this; omega
      have h2 : (remRows.drop j).countP (fun p => decide (p ≤ d)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
        rw [List.getElem_drop]
        simp only [decide_eq_true_iff]
        have hjk : j + k < remRows.length := by rw [List.length_drop] at hk; omega
        by_cases hk0 : k = 0
        · subst hk0; simp only [Nat.add_zero]; omega
        · have := List.pairwise_iff_getElem.mp hremRows_pw j (j + k) (by rw [hremRows_len]; exact hj) hjk (by omega)
          omega
      omega
    omega
  -- Package the reservation `R : BlockReservation B`.
  have hlarge_fst : largeRes.map Prod.fst = largeRows := by
    apply List.ext_getElem
    · simp [largeRes, largeRows]
    · intro i hi1 hi2
      simp [largeRes, largeRows]
  have hlarge_snd : largeRes.map Prod.snd = B.ds.take h := by
    apply List.ext_getElem
    · simp only [largeRes, List.length_map, List.length_finRange, List.length_take]
      exact (Nat.min_eq_left hh_le).symm
    · intro i hi1 hi2
      simp [largeRes]
  have hsmall_fst : smallRes.map Prod.fst = remRows := by
    apply List.map_fst_zip
    rw [hremRows_len, List.length_drop]; exact Nat.le_refl _
  have hsmall_snd : smallRes.map Prod.snd = B.ds.drop h := by
    apply List.map_snd_zip
    rw [hremRows_len, List.length_drop]; exact Nat.le_refl _
  let R : BlockReservation B := {
    res := largeRes ++ smallRes
    perm_ds := by
      rw [List.map_append, hlarge_snd, hsmall_snd, List.take_append_drop]
    perm_rows := by
      rw [List.map_append, hlarge_fst, hsmall_fst]
      exact hrows_perm
    legal := by
      intro pd hpd
      rw [List.mem_append] at hpd
      rcases hpd with hpd | hpd
      · rw [List.mem_map] at hpd
        rcases hpd with ⟨i, _, rfl⟩
        have hb := hp'_bounds i.val i.isLt
        exact ⟨by omega, hb.2.1⟩
      · rcases List.getElem_of_mem hpd with ⟨j, hj, rfl⟩
        have hj' : j < B.m - h := by
          rw [List.length_zip, hremRows_len, List.length_drop] at hj
          exact (Nat.lt_min.mp hj).1
        rw [List.getElem_zip, List.getElem_drop]
        have hmem_row : remRows[j]'(by rw [hremRows_len]; exact hj') ∈ B.rows :=
          (List.mem_filter.mp (List.getElem_mem (by rw [hremRows_len]; exact hj'))).1
        have hrow_bounds := B.rows_mem.mp hmem_row
        exact ⟨by omega, hsmall_legal j hj'⟩
  }
  refine ⟨R, ?_⟩
  -- Now prove the overlap bound `A_B(u) + L_B(u) < α u + 1` for every `u : Nat`!
  let k := ratCeil B.beta
  have hk_ge : B.beta ≤ (k : Rat) := le_ratCeil B.beta_nonneg
  have hk_lt : (k : Rat) < B.beta + 1 := ratCeil_lt_add_one B.beta_nonneg
  -- Key lemma 1: Type 1 intervals `[e_i - g_i, e_i)` cover any integer `w : Int` at most `k` times!
  have htype1_le_k : ∀ w : Int,
      ((List.finRange h).countP (fun i =>
        decide ((e i.val : Int) - (B.D - B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) : Nat) ≤ w ∧
                w < (e i.val : Int)))) ≤ k := by
    intro w
    let P : Fin h → Bool := fun i =>
      decide ((e i.val : Int) - (B.D - B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) : Nat) ≤ w ∧
              w < (e i.val : Int))
    -- No two indices `i₁, i₂` with `i₁ + k ≤ i₂` can both satisfy `P`.
    have hno_far : ∀ (i₁ i₂ : Fin h), i₁.val + k ≤ i₂.val → P i₁ = true → P i₂ = true → False := by
      intro i₁ i₂ hfar h1 h2
      have hp1 := of_decide_eq_true h1
      have hp2 := of_decide_eq_true h2
      -- `S i₂ - S i₁ ≥ k * g_{i₂} ≥ β * g_{i₂}`, so `e i₁ + g_{i₂} ≤ e i₂`.
      let g2 := B.D - B.ds[i₂.val]'(Nat.lt_of_lt_of_le i₂.isLt hh_le)
      have hS_diff : S i₁.val + k * g2 ≤ S i₂.val := by
        have hstep_ge : ∀ (d : Nat) (hd : i₁.val + d ≤ i₂.val),
            S i₁.val + d * g2 ≤ S (i₁.val + d) := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have hlt_m : i₁.val + d + 1 < B.m := Nat.lt_of_le_of_lt hd (Nat.lt_of_lt_of_le i₂.isLt hh_le)
            rw [show i₁.val + (d + 1) = i₁.val + d + 1 from by omega, hS_step (i₁.val + d) hlt_m]
            have hds_le : B.ds[i₁.val + d + 1]'hlt_m ≤ B.ds[i₂.val]'(Nat.lt_of_lt_of_le i₂.isLt hh_le) := by
              by_cases heq : i₁.val + d + 1 = i₂.val
              · simp [heq]
              · exact List.pairwise_iff_getElem.mp B.sorted (i₁.val + d + 1) i₂.val hlt_m
                  (Nat.lt_of_lt_of_le i₂.isLt hh_le) (by omega)
            have hg_ge : g2 ≤ B.D - B.ds[i₁.val + d + 1]'hlt_m := by dsimp only [g2]; omega
            have hrec := ih (by omega)
            rw [Nat.add_mul, Nat.one_mul]
            omega
        have h1 := hstep_ge (i₂.val - i₁.val) (by omega)
        have h2 : i₁.val + (i₂.val - i₁.val) = i₂.val := by omega
        rw [h2] at h1
        have h3 : k * g2 ≤ (i₂.val - i₁.val) * g2 := Nat.mul_le_mul_right g2 (by omega)
        omega
      have hdiv_le : (S i₁.val : Rat) / B.beta + (g2 : Rat) ≤ (S i₂.val : Rat) / B.beta := by
        have hrat : (S i₁.val : Rat) + B.beta * (g2 : Rat) ≤ (S i₂.val : Rat) := by
          have h1 : B.beta * (g2 : Rat) ≤ (k : Rat) * (g2 : Rat) :=
            Rat.mul_le_mul_of_nonneg_right hk_ge Rat.natCast_nonneg
          have h2 : (S i₁.val : Rat) + (k : Rat) * (g2 : Rat) ≤ (S i₂.val : Rat) := by
            rw [← Rat.natCast_mul, ← Rat.natCast_add]
            exact Rat.natCast_le_natCast.mpr hS_diff
          exact Rat.le_trans (Rat.add_le_add_left.mpr h1) h2
        have hmul := Rat.mul_le_mul_of_nonneg_right hrat (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos))
        rw [Rat.add_mul, Rat.mul_comm B.beta (g2 : Rat), Rat.mul_assoc,
            Rat.mul_inv_cancel _ hbeta_ne, Rat.mul_one, ← Rat.div_def, ← Rat.div_def] at hmul
        exact hmul
      have he_le : e i₁.val + g2 ≤ e i₂.val :=
        ratCeil_add_nat_le
          (by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos)))
          (by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hbeta_pos)))
          hdiv_le
      omega
    -- If a predicate `P` on `Fin h` never holds at two indices `≥ k` apart, `countP P ≤ k`.
    have hcount_le : ∀ (l : List (Fin h)), l.Pairwise (fun a b => a.val < b.val) →
        (∀ a ∈ l, ∀ b ∈ l, a.val + k ≤ b.val → P a = true → P b = true → False) →
        l.countP P ≤ k := by
      intro l
      induction l with
      | nil => intro _ _; exact Nat.zero_le k
      | cons x xs ih =>
        intro hpw hnf
        rw [List.pairwise_cons] at hpw
        simp only [List.countP_cons]
        by_cases hx : P x = true
        · simp only [hx, ↓reduceIte]
          -- Every `y ∈ xs` with `P y = true` satisfies `x.val < y.val < x.val + k`,
          -- and `xs` is strictly increasing, so at most `k - 1` elements of `xs` satisfy `P`.
          have hsub : xs.countP P ≤ k - 1 := by
            rw [List.countP_eq_length_filter]
            have hbound_f : ∀ v ∈ (xs.filter P).map (fun y => y.val - x.val), 1 ≤ v ∧ v ≤ k - 1 := by
              intro v hv
              rw [List.mem_map] at hv
              rcases hv with ⟨y, hy, rfl⟩
              rw [List.mem_filter] at hy
              have hxy := hpw.1 y hy.1
              have hnotfar : ¬ (x.val + k ≤ y.val) := fun h =>
                hnf x (by simp) y (by simp [hy.1]) h hx hy.2
              omega
            -- Use length bound on strictly increasing list in `[lo, N]`.
            have hlen_bound : ∀ (N : Nat) (ms : List Nat) (lo : Nat),
                ms.Pairwise (· < ·) → (∀ v ∈ ms, lo ≤ v ∧ v ≤ N) → ms.length ≤ N + 1 - lo := by
              intro N ms
              induction ms with
              | nil => intro lo _ _; exact Nat.zero_le _
              | cons a as iha =>
                intro lo hmp hmb
                rw [List.pairwise_cons] at hmp
                have ha := hmb a (by simp)
                have hrec := iha (a + 1) hmp.2 (fun v hv =>
                  ⟨Nat.succ_le_of_lt (hmp.1 v hv), (hmb v (by simp [hv])).2⟩)
                simp only [List.length_cons]
                omega
            have hpw_m : ((xs.filter P).map (fun y => y.val - x.val)).Pairwise (· < ·) := by
              have hpw_f : (xs.filter P).Pairwise (fun a b => a.val < b.val) := hpw.2.filter P
              rw [List.pairwise_map]
              exact hpw_f.imp_of_mem (fun {a b} ha hb hab => by
                have ha_lt := hpw.1 a (List.mem_filter.mp ha).1
                have hb_lt := hpw.1 b (List.mem_filter.mp hb).1
                omega)
            have hle := hlen_bound (k - 1) _ 1 hpw_m hbound_f
            rw [List.length_map] at hle
            omega
          have hk_pos : 1 ≤ k := by
            have : ((0 : Nat) : Rat) < (k : Rat) := rat_lt_of_lt_of_le hbeta_pos hk_ge
            exact Rat.natCast_lt_natCast.mp this
          omega
        · have hx' : P x = false := Bool.eq_false_iff.mpr hx
          simp only [hx', Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih hpw.2 (fun a ha b hb => hnf a (by simp [ha]) b (by simp [hb]))
    apply hcount_le (List.finRange h)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_finRange]
      exact hij
    · intro a _ b _ hfar h1 h2
      exact hno_far a b hfar h1 h2
  -- Key lemma 2: For any small deficit `g ≤ β / α` at row `p = H + r` (`1 ≤ r ≤ m`),
  -- `(r : Rat) / α ≤ (p : Rat) - (g : Rat)`, i.e., `r ≤ α * (p - g)` (when `p ≥ g`) and `g < p`.
  have hsmall_row_bound : ∀ (p d : Nat),
      p ∈ B.rows → d ≤ B.D → B.alpha * ((B.D - d : Nat) : Rat) ≤ B.beta →
      ((p - B.H : Nat) : Rat) ≤ B.alpha * ((p : Int) - (B.D - d : Nat) : Int) := by
    intro p d hp hd hsmall
    have hp_b := B.rows_mem.mp hp
    let r := p - B.H
    have hr_le : r ≤ B.m := by unfold r Block.H Block.m at *; omega
    -- `α * p - r = α * (H + r) - r = α * H - (1 - α) * r ≥ α * H - (1 - α) * m = α * D - m = β ≥ α * g`.
    have h1 : B.beta ≤ B.alpha * (p : Rat) - (r : Rat) := by
      have hH_eq : (B.H : Rat) + (B.m : Rat) = (B.D : Rat) := by
        rw [← Rat.natCast_add]; congr 1; unfold Block.H Block.m; have := B.le_D; omega
      have hp_eq : (p : Rat) = (B.H : Rat) + (r : Rat) := by
        rw [← Rat.natCast_add]; congr 1; dsimp only [r]; omega
      have hdiff : (B.alpha * (p : Rat) - (r : Rat)) - B.beta =
          (1 - B.alpha) * ((B.m - r : Nat) : Rat) := by
        unfold Block.beta
        have hmr : ((B.m - r : Nat) : Rat) + (r : Rat) = (B.m : Rat) := by
          rw [← Rat.natCast_add]; congr 1; omega
        have hmr' : ((B.m - r : Nat) : Rat) = (B.m : Rat) - (r : Rat) := by
          rw [← hmr, Rat.add_sub_cancel]
        rw [hmr', hp_eq, ← hH_eq, Rat.mul_add, Rat.mul_add, rat_sub_mul, Rat.one_mul,
            rat_mul_sub]
        have hring : ∀ (aH ar r_ am m_ : Rat),
            ((aH + ar) - r_) - ((aH + am) - m_) = (m_ - r_) - (am - ar) := by
          intro aH ar r_ am m_
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          have hcancel : aH + ar + -r_ + (-aH + -am + m_) =
              (aH + -aH) + (m_ + -r_ + (-am + ar)) := by
            ac_rfl
          rw [hcancel, Rat.add_neg_cancel, Rat.zero_add]
        exact hring _ _ _ _ _
      have hnn : (0 : Rat) ≤ (1 - B.alpha) * ((B.m - r : Nat) : Rat) :=
        Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp B.density_le_one) Rat.natCast_nonneg
      rw [← hdiff] at hnn
      exact (Rat.le_iff_sub_nonneg _ _).mpr hnn
    have h2 : B.alpha * ((B.D - d : Nat) : Rat) ≤ B.alpha * (p : Rat) - (r : Rat) :=
      Rat.le_trans hsmall h1
    have hcast : (((p : Int) - (B.D - d : Nat) : Int) : Rat) = (p : Rat) - ((B.D - d : Nat) : Rat) := by
      rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast]
    rw [hcast, rat_mul_sub]
    -- `α * g ≤ α * p - r` → `r ≤ α * p - α * g`.
    have h3 := Rat.add_le_add_right (c := (r : Rat)) |>.mpr h2
    rw [Rat.sub_add_cancel] at h3
    have h4 := Rat.add_le_add_right (c := -(B.alpha * ((B.D - d : Nat) : Rat))) |>.mpr h3
    rw [Rat.add_comm (B.alpha * ((B.D - d : Nat) : Rat)) (r : Rat), Rat.add_assoc,
        Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h4
    exact h4
  -- Now split on `u`:
  intro u
  rw [B.countReserved_eq_of_rows_perm R.perm_rows u]
  by_cases hu_big : 2 * B.D ≤ u
  · -- Case `u ≥ 2D`: `A_B(u) + L_B(u) ≤ 2m ≤ (m/D) * u ≤ α * u < α * u + 1`.
    have hA_le : min B.m (u - B.H) ≤ B.m := Nat.min_le_left _ _
    have hL_le : countDue R.res u ≤ B.m := by
      unfold countDue
      have := List.countP_le_length (p := fun pd : Nat × Nat => decide (pd.1 + pd.2 ≤ u)) (l := R.res)
      have hlen : R.res.length = B.m := by
        have := R.perm_ds.length_eq; rw [List.length_map] at this; exact this
      omega
    have h2m_le : ((2 * B.m : Nat) : Rat) ≤ B.alpha * (u : Rat) := by
      have h1 : ((2 * B.m : Nat) : Rat) ≤ (B.m : Rat) / (B.D : Rat) * (u : Rat) := by
        have hnat : (2 * B.m) * B.D ≤ B.m * u := by
          calc (2 * B.m) * B.D = B.m * (2 * B.D) := by rw [Nat.mul_comm 2 B.m, Nat.mul_assoc]
            _ ≤ B.m * u := Nat.mul_le_mul_left B.m hu_big
        have hrat : ((2 * B.m : Nat) : Rat) * (B.D : Rat) ≤ (B.m : Rat) * (u : Rat) := by
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]
          exact Rat.natCast_le_natCast.mpr hnat
        have hinv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr B.D_pos))
        have hmul := Rat.mul_le_mul_of_nonneg_right hrat hinv
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_natCast_ne_zero B.D_pos), Rat.mul_one] at hmul
        have heq : (B.m : Rat) * (u : Rat) * (B.D : Rat)⁻¹ = (B.m : Rat) / (B.D : Rat) * (u : Rat) := by
          rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (u : Rat) (B.D : Rat)⁻¹, ← Rat.mul_assoc]
        rwa [heq] at hmul
      exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right B.density_ge_ratio Rat.natCast_nonneg)
    have hle : ((min B.m (u - B.H) + countDue R.res u : Nat) : Rat) ≤ B.alpha * (u : Rat) :=
      Rat.le_trans (Rat.natCast_le_natCast.mpr (by omega)) h2m_le
    have hlt : B.alpha * (u : Rat) + 0 < B.alpha * (u : Rat) + 1 :=
      Rat.add_lt_add_left.mpr (by decide)
    rw [Rat.add_zero] at hlt
    exact rat_lt_of_le_of_lt hle hlt
  by_cases hu_H : u ≤ B.H
  · -- Case `u ≤ H`: `A_B(u) = 0` and `L_B(u) = 0`.
    have hA0 : min B.m (u - B.H) = 0 := by omega
    have hL0 : countDue R.res u = 0 := by
      unfold countDue
      rw [List.countP_eq_zero]
      intro pd hpd
      simp only [decide_eq_true_iff]
      have hp_mem : pd.1 ∈ B.rows := R.perm_rows.mem_iff.mp (List.mem_map.mpr ⟨pd, hpd, rfl⟩)
      have hp_ge := (B.rows_mem.mp hp_mem).1
      omega
    rw [hA0, hL0, Nat.add_zero]
    have hnn : (0 : Rat) ≤ B.alpha * (u : Rat) :=
      Rat.mul_nonneg (Rat.le_of_lt halpha_pos) Rat.natCast_nonneg
    have hlt : ((0 : Nat) : Rat) < B.alpha * (u : Rat) + 1 := by
      have h1 : (0 : Rat) + 0 < B.alpha * (u : Rat) + 1 :=
        rat_lt_of_le_of_lt (Rat.add_le_add_right.mpr hnn) (Rat.add_lt_add_left.mpr (by decide))
      rw [Rat.add_zero] at h1
      exact h1
    exact hlt
  by_cases hu_D : u < B.D
  · -- Case `H < u < D`: `A_B(u) = u - H` and `L_B(u) ≤ k`.
    have hA_eq : min B.m (u - B.H) = u - B.H := by
      unfold Block.m Block.H; have := B.le_D; omega
    rw [hA_eq]
    -- No small task can be due by `u < D`.
    have hsmall_due0 : countDue smallRes u = 0 := by
      unfold countDue
      rw [List.countP_eq_zero]
      intro pd hpd
      simp only [decide_eq_true_iff]
      rcases List.getElem_of_mem hpd with ⟨j, hj, rfl⟩
      have hj' : j < B.m - h := by
        rw [List.length_zip, hremRows_len, List.length_drop] at hj; exact (Nat.lt_min.mp hj).1
      have hhj : h + j < B.m := by omega
      rw [List.getElem_zip, List.getElem_drop]
      have hp_mem : remRows[j]'(by rw [hremRows_len]; exact hj') ∈ B.rows :=
        (List.mem_filter.mp (List.getElem_mem (by rw [hremRows_len]; exact hj'))).1
      have hrb := hsmall_row_bound _ _ hp_mem (B.bounds (h + j) hhj).2
        (hsmall_spec (h + j) (by omega) hhj)
      have hr_pos : (0 : Rat) < ((remRows[j]'(by rw [hremRows_len]; exact hj') - B.H : Nat) : Rat) :=
        Rat.natCast_pos.mpr (by have := (B.rows_mem.mp hp_mem).1; omega)
      have hpos_diff : (0 : Rat) < B.alpha * ((remRows[j]'(by rw [hremRows_len]; exact hj') : Int) -
          (B.D - B.ds[h + j]'hhj : Nat) : Int) :=
        rat_lt_of_lt_of_le hr_pos hrb
      have hint_pos : (0 : Int) < (remRows[j]'(by rw [hremRows_len]; exact hj') : Int) -
          (B.D - B.ds[h + j]'hhj : Nat) := by
        apply Classical.byContradiction
        intro hle
        have hle' : (((remRows[j]'(by rw [hremRows_len]; exact hj') : Int) -
            (B.D - B.ds[h + j]'hhj : Nat) : Int) : Rat) ≤ 0 :=
          Rat.intCast_nonpos.mpr (by omega)
        have hmul := Rat.mul_le_mul_of_nonneg_left hle' (Rat.le_of_lt halpha_pos)
        rw [Rat.mul_zero] at hmul
        exact Rat.lt_irrefl (rat_lt_of_lt_of_le hpos_diff hmul)
      have hd_le := (B.bounds (h + j) hhj).2
      omega
    -- Every large task due by `u < D` satisfies Type 1 at `w = (u : Int) - (D : Int)`.
    have hlarge_due_le : countDue largeRes u ≤ k := by
      let w : Int := (u : Int) - (B.D : Int)
      have h1 : countDue largeRes u ≤
          ((List.finRange h).countP (fun i =>
            decide ((e i.val : Int) - (B.D - B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) : Nat) ≤ w ∧
                    w < (e i.val : Int)))) := by
        unfold countDue largeRes
        rw [List.countP_map]
        apply List.countP_mono_left
        intro i _ hdue
        dsimp only [Function.comp_apply] at hdue
        rw [decide_eq_true_iff] at hdue ⊢
        have he_le_p' : e i.val ≤ p' i.val := Nat.le_max_right _ _
        have he_p := he_pos i.val i.isLt
        have hd_le := (B.bounds i.val (Nat.lt_of_lt_of_le i.isLt hh_le)).2
        dsimp only [w]
        omega
      exact Nat.le_trans h1 (htype1_le_k w)
    have hL_le_k : countDue R.res u ≤ k := by
      change countDue (largeRes ++ smallRes) u ≤ k
      rw [countDue_append, hsmall_due0, Nat.add_zero]
      exact hlarge_due_le
    -- `α u - (u - H) = H - (1 - α) u ≥ H - (1 - α) D = β`.
    have hgap : B.beta ≤ B.alpha * (u : Rat) - ((u - B.H : Nat) : Rat) := by
      have hH_eq : (B.H : Rat) + (B.m : Rat) = (B.D : Rat) := by
        rw [← Rat.natCast_add]; congr 1; unfold Block.H Block.m; have := B.le_D; omega
      have hu_eq : ((u - B.H : Nat) : Rat) + (B.H : Rat) = (u : Rat) := by
        rw [← Rat.natCast_add]; congr 1; omega
      have hdu : ((B.D - u : Nat) : Rat) + (u : Rat) = (B.D : Rat) := by
        rw [← Rat.natCast_add]; congr 1; omega
      have hdiff : (B.alpha * (u : Rat) - ((u - B.H : Nat) : Rat)) - B.beta =
          (1 - B.alpha) * ((B.D - u : Nat) : Rat) := by
        unfold Block.beta
        have hu_sub : ((u - B.H : Nat) : Rat) = (u : Rat) - (B.H : Rat) := by
          rw [← hu_eq, Rat.add_sub_cancel]
        have hdu_sub : ((B.D - u : Nat) : Rat) = (B.D : Rat) - (u : Rat) := by
          rw [← hdu, Rat.add_sub_cancel]
        have hm_sub : (B.m : Rat) = (B.D : Rat) - (B.H : Rat) := by
          rw [← hH_eq, Rat.add_comm, Rat.add_sub_cancel]
        rw [hu_sub, hdu_sub, hm_sub, rat_sub_mul, Rat.one_mul, rat_mul_sub]
        have hring : ∀ (a u_ H_ D_ : Rat),
            (a * u_ - (u_ - H_)) - (a * D_ - (D_ - H_)) = (D_ - u_) - (a * D_ - a * u_) := by
          intro a u_ H_ D_
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          have h1 : a * u_ + (-u_ + H_) + (-(a * D_) + (D_ + -H_)) =
              (H_ + -H_) + (D_ + -u_ + (-(a * D_) + a * u_)) := by ac_rfl
          rw [h1, Rat.add_neg_cancel, Rat.zero_add]
        exact hring _ _ _ _
      have hnn : (0 : Rat) ≤ (1 - B.alpha) * ((B.D - u : Nat) : Rat) :=
        Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp B.density_le_one) Rat.natCast_nonneg
      rw [← hdiff] at hnn
      exact (Rat.le_iff_sub_nonneg _ _).mpr hnn
    have hsum_le : ((u - B.H + countDue R.res u : Nat) : Rat) ≤ ((u - B.H : Nat) : Rat) + (k : Rat) := by
      rw [Rat.natCast_add]
      exact Rat.add_le_add_left.mpr (Rat.natCast_le_natCast.mpr hL_le_k)
    have h1 : ((u - B.H : Nat) : Rat) + B.beta ≤ B.alpha * (u : Rat) := by
      have h : ((u - B.H : Nat) : Rat) + B.beta ≤
          ((u - B.H : Nat) : Rat) + (B.alpha * (u : Rat) - ((u - B.H : Nat) : Rat)) :=
        Rat.add_le_add_left.mpr hgap
      rwa [Rat.add_comm ((u - B.H : Nat) : Rat) (B.alpha * (u : Rat) - _), Rat.sub_add_cancel] at h
    have h2 : ((u - B.H : Nat) : Rat) + (k : Rat) < ((u - B.H : Nat) : Rat) + (B.beta + 1) :=
      Rat.add_lt_add_left.mpr hk_lt
    have h3 : ((u - B.H : Nat) : Rat) + (B.beta + 1) ≤ B.alpha * (u : Rat) + 1 := by
      rw [← Rat.add_assoc]
      exact Rat.add_le_add_right.mpr h1
    exact rat_lt_of_le_of_lt hsum_le (rat_lt_of_lt_of_le h2 h3)
  · -- Case `D ≤ u < 2D`: write `v = u - D` (`0 ≤ v < D`).
    let v := u - B.D
    have hu_eq : u = B.D + v := by omega
    have hA_eq : min B.m (u - B.H) = B.m := by
      unfold Block.m Block.H; have := B.le_D; omega
    rw [hA_eq]
    -- Count `L_B(u)` by splitting into:
    -- (1) tasks with `p ≤ v` (at most `A_B(v) = min m (v - H)`),
    -- (2) Type 1 large tasks (`e_i - g_i ≤ v < e_i`, at most `k`),
    -- (3) remaining tasks with `p > v` and `p + d ≤ D + v` (Type 2 large + small),
    --     each having a distinct row `p = H + r` with `v - H < r ≤ ratFloor (α * v)`,
    --     so at most `ratFloor (α * v) - min m (v - H)`.
    let Av := min B.m (v - B.H)
    let fv := ratFloor (B.alpha * (v : Rat))
    have hAv_le_fv : Av ≤ fv := by
      apply le_ratFloor_of_nat_le (Rat.mul_nonneg (Rat.le_of_lt halpha_pos) Rat.natCast_nonneg)
      exact Rat.le_trans (B.reserved_le_ratio v)
        (Rat.mul_le_mul_of_nonneg_right B.density_ge_ratio Rat.natCast_nonneg)
    -- Define predicate for (3) on `R.res`: `p > v ∧ p - B.H ≤ fv` (and not Type 1).
    have hsmall_due_split :
        countDue smallRes u ≤
        countReserved smallRes v +
        smallRes.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) := by
      unfold countDue countReserved
      have hmono : ∀ (l : List (Nat × Nat)),
          (∀ pd ∈ l, pd.1 + pd.2 ≤ u → pd.1 ≤ v ∨ (v < pd.1 ∧ pd.1 - B.H ≤ fv)) →
          l.countP (fun pd => decide (pd.1 + pd.2 ≤ u)) ≤
          l.countP (fun pd => decide (pd.1 ≤ v)) +
          l.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hspec
          simp only [List.countP_cons]
          have hrec := ih (fun y hy => hspec y (by simp [hy]))
          by_cases hx : x.1 + x.2 ≤ u
          · have hxt : decide (x.1 + x.2 ≤ u) = true := decide_eq_true hx
            rw [hxt]; simp only [↓reduceIte]
            rcases hspec x (by simp) hx with h1 | h2
            · have h1t : decide (x.1 ≤ v) = true := decide_eq_true h1
              rw [h1t]; simp only [↓reduceIte]; omega
            · have h2t : decide (v < x.1 ∧ x.1 - B.H ≤ fv) = true := decide_eq_true h2
              rw [h2t]; simp only [↓reduceIte]; omega
          · have hxf : decide (x.1 + x.2 ≤ u) = false := decide_eq_false hx
            rw [hxf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      apply hmono
      intro pd hpd hdue
      by_cases hpv : pd.1 ≤ v
      · exact Or.inl hpv
      · right
        refine ⟨by omega, ?_⟩
        rcases List.getElem_of_mem hpd with ⟨j, hj, rfl⟩
        have hj' : j < B.m - h := by
          rw [List.length_zip, hremRows_len, List.length_drop] at hj; exact (Nat.lt_min.mp hj).1
        have hhj : h + j < B.m := by omega
        rw [List.getElem_zip, List.getElem_drop] at hdue ⊢
        have hp_mem : remRows[j]'(by rw [hremRows_len]; exact hj') ∈ B.rows :=
          (List.mem_filter.mp (List.getElem_mem (by rw [hremRows_len]; exact hj'))).1
        have hrb := hsmall_row_bound _ _ hp_mem (B.bounds (h + j) hhj).2
          (hsmall_spec (h + j) (by omega) hhj)
        have hdiff_le : ((remRows[j]'(by rw [hremRows_len]; exact hj') : Int) -
            (B.D - B.ds[h + j]'hhj : Nat) : Int) ≤ (v : Int) := by
          have hd_le := (B.bounds (h + j) hhj).2
          omega
        have hle_rat : ((remRows[j]'(by rw [hremRows_len]; exact hj') - B.H : Nat) : Rat) ≤
            B.alpha * (v : Rat) := by
          refine Rat.le_trans hrb ?_
          have h1 : (((remRows[j]'(by rw [hremRows_len]; exact hj') : Int) -
              (B.D - B.ds[h + j]'hhj : Nat) : Int) : Rat) ≤ (v : Rat) := by
            rw [← Rat.intCast_natCast v]
            exact Rat.intCast_le_intCast.mpr hdiff_le
          exact Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt halpha_pos)
        exact le_ratFloor_of_nat_le (Rat.mul_nonneg (Rat.le_of_lt halpha_pos) Rat.natCast_nonneg) hle_rat
    have hlarge_due_split :
        countDue largeRes u ≤
        countReserved largeRes v + k +
        largeRes.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) := by
      have h1 : countDue largeRes u ≤
          countReserved largeRes v +
          ((List.finRange h).countP (fun i =>
            decide ((e i.val : Int) - (B.D - B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) : Nat) ≤ (v : Int) ∧
                    (v : Int) < (e i.val : Int)))) +
          largeRes.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) := by
        unfold countDue countReserved largeRes
        rw [List.countP_map, List.countP_map, List.countP_map]
        have hmono : ∀ (l : List (Fin h)),
            l.countP (fun i => decide (p' i.val + B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) ≤ u)) ≤
            l.countP (fun i => decide (p' i.val ≤ v)) +
            l.countP (fun i => decide ((e i.val : Int) - (B.D - B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) : Nat) ≤ (v : Int) ∧
                                       (v : Int) < (e i.val : Int))) +
            l.countP (fun i => decide (v < p' i.val ∧ p' i.val - B.H ≤ fv)) := by
          intro l
          induction l with
          | nil => simp
          | cons i is ih =>
            simp only [List.countP_cons]
            by_cases hdue : p' i.val + B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) ≤ u
            · have hdt : decide (p' i.val + B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) ≤ u) = true :=
                decide_eq_true hdue
              rw [hdt]; simp only [↓reduceIte]
              by_cases hpv : p' i.val ≤ v
              · have hpvt : decide (p' i.val ≤ v) = true := decide_eq_true hpv
                rw [hpvt]; simp only [↓reduceIte]; omega
              · by_cases hve : v < e i.val
                · have htype1 : (e i.val : Int) - (B.D - B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) : Nat) ≤ (v : Int) ∧
                      (v : Int) < (e i.val : Int) := by
                    have he_le_p' : e i.val ≤ p' i.val := Nat.le_max_right _ _
                    have hd_le := (B.bounds i.val (Nat.lt_of_lt_of_le i.isLt hh_le)).2
                    omega
                  have ht1 : decide ((e i.val : Int) - (B.D - B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) : Nat) ≤ (v : Int) ∧
                      (v : Int) < (e i.val : Int)) = true := decide_eq_true htype1
                  rw [ht1]; simp only [↓reduceIte]; omega
                · -- Type 2: `e i ≤ v < p' i`, so `p' i = H + i + 1` and `i + 1 ≤ α * e i ≤ α * v`.
                  have hp'_eq : p' i.val = B.H + i.val + 1 := by
                    change max (B.H + i.val + 1) (e i.val) = B.H + i.val + 1
                    have hlt : e i.val < p' i.val := by omega
                    change e i.val < max (B.H + i.val + 1) (e i.val) at hlt
                    omega
                  have hr_le : p' i.val - B.H ≤ fv := by
                    have hsub : p' i.val - B.H = i.val + 1 := by omega
                    rw [hsub]
                    apply le_ratFloor_of_nat_le (Rat.mul_nonneg (Rat.le_of_lt halpha_pos) Rat.natCast_nonneg)
                    exact Rat.le_trans (hrow_le_alpha_e i.val i.isLt)
                      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (by omega))
                        (Rat.le_of_lt halpha_pos))
                  have htype2 : v < p' i.val ∧ p' i.val - B.H ≤ fv := ⟨by omega, hr_le⟩
                  have ht2 : decide (v < p' i.val ∧ p' i.val - B.H ≤ fv) = true := decide_eq_true htype2
                  rw [ht2]; simp only [↓reduceIte]; omega
            · have hdf : decide (p' i.val + B.ds[i.val]'(Nat.lt_of_lt_of_le i.isLt hh_le) ≤ u) = false :=
                decide_eq_false hdue
              rw [hdf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        exact hmono (List.finRange h)
      have hk_bound := htype1_le_k (v : Int)
      omega
    -- Combine large and small: `R.res.countP (v < p ∧ p - H ≤ fv) = B.rows.countP (v < p ∧ p - H ≤ fv) ≤ fv - Av`.
    have htype23_bound :
        R.res.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) ≤ fv - Av := by
      have h1 : R.res.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) =
          B.rows.countP (fun p => decide (v < p ∧ p - B.H ≤ fv)) := by
        have hm : R.res.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) =
            (R.res.map Prod.fst).countP (fun p => decide (v < p ∧ p - B.H ≤ fv)) := by
          rw [List.countP_map]; rfl
        rw [hm, R.perm_rows.countP_eq]
      rw [h1]
      -- In `B.rows = {H + 1, ..., H + m}`, elements with `v < p ∧ p - H ≤ fv` have
      -- `p - H ∈ (Av, min m fv]`, count is `≤ fv - Av`.
      have hsum_rows : B.rows.countP (fun p => decide (p ≤ v)) +
          B.rows.countP (fun p => decide (v < p ∧ p - B.H ≤ fv)) ≤ fv := by
        have hdisj_cnt : B.rows.countP (fun p => decide (p ≤ v)) +
            B.rows.countP (fun p => decide (v < p ∧ p - B.H ≤ fv)) ≤
            B.rows.countP (fun p => decide (p ≤ B.H + fv)) := by
          have : ∀ (l : List Nat),
              (∀ p ∈ l, p ≤ v → p ≤ B.H + fv) →
              l.countP (fun p => decide (p ≤ v)) +
              l.countP (fun p => decide (v < p ∧ p - B.H ≤ fv)) ≤
              l.countP (fun p => decide (p ≤ B.H + fv)) := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons p ps ih =>
              intro hspec
              simp only [List.countP_cons]
              have hrec := ih (fun q hq => hspec q (by simp [hq]))
              by_cases hpv : p ≤ v
              · have hpf : p ≤ B.H + fv := hspec p (by simp) hpv
                have hnot : ¬ (v < p ∧ p - B.H ≤ fv) := by omega
                rw [decide_eq_true hpv, decide_eq_false hnot, decide_eq_true hpf]
                simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · by_cases hpf : v < p ∧ p - B.H ≤ fv
                · have hle : p ≤ B.H + fv := by omega
                  rw [decide_eq_false hpv, decide_eq_true hpf, decide_eq_true hle]
                  simp only [Bool.false_eq_true, ↓reduceIte]; omega
                · rw [decide_eq_false hpv, decide_eq_false hpf]
                  simp only [Bool.false_eq_true, ↓reduceIte]; omega
          apply this
          intro p hp hpv
          have hpb := B.rows_mem.mp hp
          have hleD := B.le_D
          have h1 : p - B.H ≤ B.m := by
            change B.D - B.m + 1 ≤ p ∧ p ≤ B.D at hpb
            change p - (B.D - B.m) ≤ B.m
            omega
          have h2 : p - B.H ≤ v - B.H := by omega
          have h3 : p - B.H ≤ Av := Nat.le_min.mpr ⟨h1, h2⟩
          omega
        have hle_fv : B.rows.countP (fun p => decide (p ≤ B.H + fv)) ≤ fv := by
          rw [B.rows_countP_le]
          omega
        omega
      rw [B.rows_countP_le] at hsum_rows
      change Av + B.rows.countP (fun p => decide (v < p ∧ p - B.H ≤ fv)) ≤ fv at hsum_rows
      omega
    have hL_bound : countDue R.res u ≤ k + fv := by
      have h1 : countDue R.res u = countDue largeRes u + countDue smallRes u :=
        countDue_append largeRes smallRes u
      have h2 : countReserved R.res v = countReserved largeRes v + countReserved smallRes v :=
        countReserved_append largeRes smallRes v
      have h3 : R.res.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) =
          largeRes.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) +
          smallRes.countP (fun pd => decide (v < pd.1 ∧ pd.1 - B.H ≤ fv)) :=
        List.countP_append
      have h4 : countReserved R.res v = Av := B.countReserved_eq_of_rows_perm R.perm_rows v
      omega
    -- Finally: `m + L_B(u) ≤ m + k + fv < m + (β + 1) + α v = α (D + v) + 1 = α u + 1`.
    have hle1 : ((B.m + countDue R.res u : Nat) : Rat) ≤ (B.m : Rat) + (k : Rat) + (fv : Rat) := by
      rw [← Rat.natCast_add, ← Rat.natCast_add]
      exact Rat.natCast_le_natCast.mpr (by omega)
    have hfv_le : (fv : Rat) ≤ B.alpha * (v : Rat) :=
      ratFloor_le (Rat.mul_nonneg (Rat.le_of_lt halpha_pos) Rat.natCast_nonneg)
    have hlt2 : (B.m : Rat) + (k : Rat) + (fv : Rat) <
        (B.m : Rat) + (B.beta + 1) + B.alpha * (v : Rat) := by
      have h1 := Rat.add_lt_add_left (c := (B.m : Rat)) |>.mpr hk_lt
      have h2 := Rat.add_lt_add_right (c := (fv : Rat)) |>.mpr h1
      exact rat_lt_of_lt_of_le h2 (Rat.add_le_add_left.mpr hfv_le)
    have heq3 : (B.m : Rat) + (B.beta + 1) + B.alpha * (v : Rat) = B.alpha * (u : Rat) + 1 := by
      rw [hu_eq, Rat.natCast_add, Rat.mul_add]
      unfold Block.beta
      have h1 : (B.m : Rat) + (B.alpha * (B.D : Rat) - (B.m : Rat)) = B.alpha * (B.D : Rat) := by
        rw [Rat.add_comm, Rat.sub_add_cancel]
      have h2 : (B.m : Rat) + (B.alpha * (B.D : Rat) - (B.m : Rat) + 1) + B.alpha * (v : Rat) =
          ((B.m : Rat) + (B.alpha * (B.D : Rat) - (B.m : Rat))) + B.alpha * (v : Rat) + 1 := by
        ac_rfl
      rw [h2, h1]
    rw [heq3] at hlt2
    exact rat_lt_of_le_of_lt hle1 hlt2

end Pinwheel.TwoVisits
