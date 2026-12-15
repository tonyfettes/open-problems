import Pinwheel.Basic

namespace Pinwheel

/-- The density `∑ 1 / d_i` of a list of deadlines, as an exact rational number. -/
def density : List Nat → Rat
  | [] => 0
  | d :: ds => (1 : Rat) / (d : Rat) + density ds

/-- Exact integer denominator `∏ d_i` for the rational sum `∑ 1 / d_i`. -/
def densityDen : List Nat → Nat
  | [] => 1
  | d :: ds => d * densityDen ds

/-- Exact integer numerator corresponding to `densityDen`, so
`density ds = densityNum ds / densityDen ds` whenever `AllPos ds`. -/
def densityNum : List Nat → Nat
  | [] => 0
  | d :: ds => densityDen ds + d * densityNum ds

/-- The sharp finite-visit density threshold `C_k = 5/6 + 1/b_k`. -/
def threshold (k : Nat) : Rat :=
  (5 : Rat) / 6 + (1 : Rat) / (boundary k : Rat)

@[simp]
theorem density_nil : density [] = 0 := rfl

@[simp]
theorem density_cons (d : Nat) (ds : List Nat) :
    density (d :: ds) = (1 : Rat) / (d : Rat) + density ds := rfl

theorem density_append (ds₁ ds₂ : List Nat) :
    density (ds₁ ++ ds₂) = density ds₁ + density ds₂ := by
  induction ds₁ with
  | nil => simp [Rat.zero_add]
  | cons d ds ih =>
    simp only [List.cons_append, density_cons, ih, Rat.add_assoc]

theorem density_perm {ds₁ ds₂ : List Nat} (hp : ds₁.Perm ds₂) :
    density ds₁ = density ds₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [density_cons, ih]
  | swap x y l =>
    simp only [density_cons]
    rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm ((1 : Rat) / (y : Rat))]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem densityDen_pos {ds : List Nat} (h : AllPos ds) : 0 < densityDen ds := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    rw [allPos_cons] at h
    exact Nat.mul_pos h.1 (ih h.2)

theorem rat_natCast_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  intro h
  have hp : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  rw [h] at hp
  exact Rat.lt_irrefl hp

private theorem rat_le_of_mul_le_mul_right {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  have hc_inv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  have h' := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc_inv)
  have hc_ne : c ≠ 0 := fun heq => Rat.lt_irrefl (heq ▸ hc)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel c hc_ne, Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel c hc_ne, Rat.mul_one] at h'
  exact h'

private theorem rat_eq_of_mul_eq_mul_right {a b c : Rat} (hc : c ≠ 0)
    (h : a * c = b * c) : a = b := by
  have h' := congrArg (· * c⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one] at h'
  exact h'

theorem rat_inv_nat_nonneg (n : Nat) : (0 : Rat) ≤ (1 : Rat) / (n : Rat) := by
  cases n with
  | zero =>
    rw [Rat.div_def]
    simp [Rat.inv_zero]
  | succ k =>
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos k)))

theorem density_nonneg (ds : List Nat) : (0 : Rat) ≤ density ds := by
  induction ds with
  | nil => exact Rat.le_refl
  | cons d ds ih =>
    rw [density_cons]
    exact Rat.add_nonneg (rat_inv_nat_nonneg d) ih

theorem rat_inv_nat_anti {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    (1 : Rat) / (b : Rat) ≤ (1 : Rat) / (a : Rat) := by
  have hb : 0 < b := Nat.lt_of_lt_of_le ha hab
  have ha' : (0 : Rat) < (a : Rat) := Rat.natCast_pos.mpr ha
  have hb' : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr hb
  have hab' : (a : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr hab
  have h1 : (1 : Rat) / (b : Rat) * ((b : Rat) * (a : Rat)) = (a : Rat) := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (rat_natCast_ne_zero hb), Rat.one_mul]
  have h2 : (1 : Rat) / (a : Rat) * ((b : Rat) * (a : Rat)) = (b : Rat) := by
    rw [Rat.mul_comm (b : Rat) (a : Rat), ← Rat.mul_assoc,
        Rat.div_mul_cancel (rat_natCast_ne_zero ha), Rat.one_mul]
  have hpos : (0 : Rat) < (b : Rat) * (a : Rat) := Rat.mul_pos hb' ha'
  have hmul : (1 : Rat) / (b : Rat) * ((b : Rat) * (a : Rat)) ≤
              (1 : Rat) / (a : Rat) * ((b : Rat) * (a : Rat)) := by
    rw [h1, h2]
    exact hab'
  exact rat_le_of_mul_le_mul_right hpos hmul

/-- Increasing deadlines componentwise can only decrease density. -/
theorem density_anti {ds₁ ds₂ : List Nat}
    (hpos : AllPos ds₁)
    (hlen : ds₁.length = ds₂.length)
    (hle : ∀ i : Fin ds₁.length, ds₁[i] ≤ ds₂[i.cast hlen]) :
    density ds₂ ≤ density ds₁ := by
  induction ds₁ generalizing ds₂ with
  | nil =>
    cases ds₂ with
    | nil => exact Rat.le_refl
    | cons _ _ => cases hlen
  | cons a l₁ ih =>
    cases ds₂ with
    | nil => cases hlen
    | cons b l₂ =>
      rw [allPos_cons] at hpos
      have hlen' : l₁.length = l₂.length := by simpa using hlen
      have hab : a ≤ b := hle ⟨0, Nat.succ_pos _⟩
      have htail : density l₂ ≤ density l₁ :=
        ih hpos.2 hlen' (fun i => hle ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      simp only [density_cons]
      exact Rat.le_trans
        (Rat.add_le_add_right.mpr (rat_inv_nat_anti hpos.1 hab))
        (Rat.add_le_add_left.mpr htail)

theorem density_eq_num_div_den {ds : List Nat} (h : AllPos ds) :
    density ds = (densityNum ds : Rat) / (densityDen ds : Rat) := by
  induction ds with
  | nil =>
    simp [density, densityNum, densityDen, Rat.div_def]
  | cons d ds ih =>
    rw [allPos_cons] at h
    have hd : (d : Rat) ≠ 0 := rat_natCast_ne_zero h.1
    have hD : (densityDen ds : Rat) ≠ 0 := rat_natCast_ne_zero (densityDen_pos h.2)
    have hprod : (d : Rat) * (densityDen ds : Rat) ≠ 0 := by
      intro heq
      rcases Rat.mul_eq_zero.mp heq with h1 | h2
      · exact hd h1
      · exact hD h2
    rw [density_cons, ih h.2]
    simp only [densityNum, densityDen, Rat.natCast_add, Rat.natCast_mul]
    apply rat_eq_of_mul_eq_mul_right hprod
    rw [Rat.div_mul_cancel hprod, Rat.add_mul]
    have t1 : (1 : Rat) / (d : Rat) * ((d : Rat) * (densityDen ds : Rat)) = (densityDen ds : Rat) := by
      rw [← Rat.mul_assoc, Rat.div_mul_cancel hd, Rat.one_mul]
    have t2 : (densityNum ds : Rat) / (densityDen ds : Rat) * ((d : Rat) * (densityDen ds : Rat)) =
              (d : Rat) * (densityNum ds : Rat) := by
      rw [Rat.mul_comm (d : Rat) (densityDen ds : Rat), ← Rat.mul_assoc,
          Rat.div_mul_cancel hD, Rat.mul_comm]
    rw [t1, t2]

theorem density_le_one_iff_num_le_den {ds : List Nat} (h : AllPos ds) :
    density ds ≤ 1 ↔ densityNum ds ≤ densityDen ds := by
  rw [density_eq_num_div_den h]
  have hDpos : (0 : Rat) < (densityDen ds : Rat) := Rat.natCast_pos.mpr (densityDen_pos h)
  have hDne : (densityDen ds : Rat) ≠ 0 := rat_natCast_ne_zero (densityDen_pos h)
  constructor
  · intro hle
    have hmul := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hDpos)
    rw [Rat.div_mul_cancel hDne, Rat.one_mul] at hmul
    exact Rat.natCast_le_natCast.mp hmul
  · intro hle
    have hmul : (densityNum ds : Rat) ≤ (densityDen ds : Rat) :=
      Rat.natCast_le_natCast.mpr hle
    have hmul' : (densityNum ds : Rat) / (densityDen ds : Rat) * (densityDen ds : Rat) ≤
                 1 * (densityDen ds : Rat) := by
      rw [Rat.div_mul_cancel hDne, Rat.one_mul]
      exact hmul
    exact rat_le_of_mul_le_mul_right hDpos hmul'

theorem density_replicate (m d : Nat) :
    density (List.replicate m d) = (m : Rat) * ((1 : Rat) / (d : Rat)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, density_cons, ih, Rat.natCast_add, Rat.add_mul]
    rw [show ((1 : Nat) : Rat) = (1 : Rat) from rfl, Rat.one_mul, Rat.add_comm]

end Pinwheel
