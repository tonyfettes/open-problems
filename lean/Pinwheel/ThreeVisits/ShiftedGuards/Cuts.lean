import Pinwheel.ThreeVisits.ShiftedGuards.Defs

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# The two cuts and prefix cut (`shifted_guards.md`, Sections 1–2)

Reduces `Feasible 3 (List.replicate (D - r) D ++ excs)` (for `0 < r`, `4r ≤ D`, sorted `excs`
strictly above `D`, density `≤ 1`) either directly to `mixed_horizon` or to a `ReducedInput`
solved by a `ReducedCalendar` and completed via `restore_from_strict_threshold`.
-/

/-! ## Section 1: Elementary `Nat`, `List`, `Rat`, and `finSum` helpers -/

private theorem exists_max_nat {P : Nat → Prop} {B : Nat}
    (hex : ∃ u, P u) (hle : ∀ u, P u → u ≤ B) :
    ∃ u₀, P u₀ ∧ ∀ u, u₀ < u → ¬ P u := by
  induction B with
  | zero =>
    rcases hex with ⟨u, hu⟩
    have h0 : u = 0 := Nat.eq_zero_of_le_zero (hle u hu)
    subst h0
    exact ⟨0, hu, fun v hv hPv => by have := hle v hPv; omega⟩
  | succ B ih =>
    by_cases hB : P (B + 1)
    · exact ⟨B + 1, hB, fun v hv hPv => by have := hle v hPv; omega⟩
    · apply ih
      intro u hu
      have hle' := hle u hu
      by_cases heq : u = B + 1
      · subst heq; exact absurd hu hB
      · omega

private theorem exists_min_nat {P : Nat → Prop} {B : Nat} (hB : P B) :
    ∃ b, b ≤ B ∧ P b ∧ ∀ b', b' < b → ¬ P b' := by
  have haux : ∀ m, (∃ b, b ≤ m ∧ P b) → ∃ b, b ≤ m ∧ P b ∧ ∀ b', b' < b → ¬ P b' := by
    intro m
    induction m with
    | zero =>
      rintro ⟨b, hb0, hPb⟩
      have hb : b = 0 := Nat.eq_zero_of_le_zero hb0
      subst hb
      exact ⟨0, Nat.le_refl 0, hPb, fun _ h => by omega⟩
    | succ m ih =>
      rintro ⟨b0, hb0, hPb0⟩
      by_cases hprev : ∃ b, b ≤ m ∧ P b
      · rcases ih hprev with ⟨b, hbm, hPb, hminb⟩
        exact ⟨b, by omega, hPb, hminb⟩
      · have hb0_eq : b0 = m + 1 := by
          apply Classical.byContradiction
          intro hne
          exact hprev ⟨b0, by omega, hPb0⟩
        subst hb0_eq
        exact ⟨m + 1, Nat.le_refl _, hPb0, fun b' hb' hPb' => hprev ⟨b', by omega, hPb'⟩⟩
  exact haux B ⟨B, Nat.le_refl B, hB⟩

private theorem foldl_max_ge_init (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init x) (ih (max init x))

private theorem foldl_max_ge_mem (l : List Nat) (init x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init as (max init x))
    · exact ih (max init a) hx

private theorem foldl_max_le (l : List Nat) (init B : Nat)
    (hinit : init ≤ B) (hall : ∀ x ∈ l, x ≤ B) :
    l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
    simp only [List.foldl_cons]
    have ha : a ≤ B := hall a (List.mem_cons_self ..)
    exact ih (max init a) (by omega) (fun x hx => hall x (List.mem_cons_of_mem a hx))

private theorem foldl_max_eq_init_or_mem (l : List Nat) (init : Nat) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases ih (max init a) with h | h
    · by_cases hia : init ≤ a
      · have hmax : max init a = a := Nat.max_eq_right hia
        rw [h, hmax]
        exact Or.inr (List.mem_cons_self ..)
      · have hmax : max init a = init := Nat.max_eq_left (by omega)
        rw [h, hmax]
        exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem a h)

private theorem sorted_getElem_mono {l : List Nat} (hsort : Sorted l)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  by_cases heq : i = j
  · subst heq; exact Nat.le_refl _
  · exact List.pairwise_iff_getElem.mp hsort i j hi hj (by omega)

private theorem sorted_getElem_le_iff_lt_countLe {ds : List Nat} (hsort : Sorted ds)
    (u : Nat) (i : Fin ds.length) :
    ds[i] ≤ u ↔ i.val < countLe ds u := by
  induction ds with
  | nil => exact Fin.elim0 i
  | cons d ds ih =>
    have hpw := List.pairwise_cons.mp hsort
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, countLe, List.countP_cons]
      by_cases hd : d ≤ u
      · simp [hd]
      · have hzero : ds.countP (fun x => decide (x ≤ u)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hdx := hpw.1 x hx
          simp [show ¬(x ≤ u) by omega]
        simp [hd, hzero]
    | succ j =>
      simp only [Fin.val_succ, countLe, List.countP_cons]
      by_cases hd : d ≤ u
      · simp only [hd, decide_true, ↓reduceIte]
        have hrec := ih hpw.2 j
        simp only [countLe] at hrec
        have : (d :: ds)[j.succ] = ds[j] := rfl
        rw [this, hrec]
        omega
      · have hzero : ds.countP (fun x => decide (x ≤ u)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hdx := hpw.1 x hx
          simp [show ¬(x ≤ u) by omega]
        have hge : d ≤ ds[j] := hpw.1 ds[j] (List.getElem_mem j.isLt)
        have : (d :: ds)[j.succ] = ds[j] := rfl
        rw [this]
        simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hzero]
        omega

private theorem countLe_le_length (ds : List Nat) (u : Nat) : countLe ds u ≤ ds.length := by
  unfold countLe
  exact List.countP_le_length

private theorem restorationCount_le_three_mul (ds : List Nat) (u : Nat) :
    restorationCount ds u ≤ 3 * ds.length := by
  unfold restorationCount
  have h1 := countLe_le_length ds u
  have h2 := countLe_le_length ds (2 * u / 3)
  have h3 := countLe_le_length ds ((u - 1) / 2)
  omega

private theorem restorationCount_append (l₁ l₂ : List Nat) (u : Nat) :
    restorationCount (l₁ ++ l₂) u = restorationCount l₁ u + restorationCount l₂ u := by
  unfold restorationCount countLe
  rw [List.countP_append, List.countP_append, List.countP_append]
  omega

private theorem restorationCount_replicate_D {D m u : Nat} (hD : 0 < D) (hu : 3 * D ≤ u) :
    restorationCount (List.replicate m D) u = 3 * m := by
  unfold restorationCount countLe
  have h1 : D ≤ u := by omega
  have h2 : D ≤ 2 * u / 3 := by omega
  have h3 : D ≤ (u - 1) / 2 := by omega
  have hrep : ∀ (p : Nat → Bool), p D = true → (List.replicate m D).countP p = m := by
    intro p hp
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, hp, ih]
  rw [hrep _ (by simp [h1]), hrep _ (by simp [h2]), hrep _ (by simp [h3])]
  omega

private theorem finSum_natCast_eq {m : Nat} (f : Fin m → Nat) :
    (((List.finRange m).map f).sum : Rat) = finSum (fun i => (f i : Rat)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, Rat.natCast_add, finSum_succ]
    congr 1
    rw [List.map_map]
    exact ih (fun i => f i.succ)

private theorem finSum_lt_of_lt {m : Nat} (hm : 0 < m) {f g : Fin m → Rat}
    (h : ∀ i, f i < g i) : finSum f < finSum g := by
  cases m with
  | zero => omega
  | succ m =>
    rw [finSum_succ, finSum_succ]
    have htail : finSum (fun i : Fin m => f i.succ) ≤ finSum (fun i : Fin m => g i.succ) :=
      finSum_le (fun i => Rat.le_of_lt (h i.succ))
    exact rat_add_lt_add_of_lt_of_le (h 0) htail

private theorem rat_div_lt_div_of_lt_right {a b c : Rat} (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    a / c < a / b := by
  have hc : 0 < c := rat_lt_trans hb hbc
  have hbc_pos : 0 < b * c := Rat.mul_pos hb hc
  have hne_b : b ≠ 0 := rat_ne_zero_of_pos hb
  have hne_c : c ≠ 0 := rat_ne_zero_of_pos hc
  have h1 : a / c * (b * c) = a * b := by
    rw [Rat.div_def, Rat.mul_comm b c, Rat.mul_assoc, ← Rat.mul_assoc c⁻¹ c b,
      Rat.inv_mul_cancel _ hne_c, Rat.one_mul]
  have h2 : a / b * (b * c) = a * c := by
    rw [Rat.div_def, Rat.mul_assoc, ← Rat.mul_assoc b⁻¹ b c,
      Rat.inv_mul_cancel _ hne_b, Rat.one_mul]
  have hmul : a * b < a * c := Rat.mul_lt_mul_of_pos_left hbc ha
  have hlt : a / c * (b * c) < a / b * (b * c) := by rwa [h1, h2]
  have hi : 0 < (b * c)⁻¹ := Rat.inv_pos.mpr hbc_pos
  have hres := Rat.mul_lt_mul_of_pos_right hlt hi
  have hne : b * c ≠ 0 := rat_ne_zero_of_pos hbc_pos
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one,
       Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hres

private theorem rat_two_thirds_add_max (x : Rat) :
    (2 : Rat) / 3 + max (x - (2 : Rat) / 3) 0 = max x ((2 : Rat) / 3) := by
  by_cases hx : x ≤ (2 : Rat) / 3
  · have hsub : x - (2 : Rat) / 3 ≤ 0 := by
      have h1 := rat_sub_le_sub_right hx ((2 : Rat) / 3)
      rwa [Rat.sub_self] at h1
    have hmax1 : max (x - (2 : Rat) / 3) 0 = 0 := by
      simp only [max, Max.max]; rw [ite_eq_left hsub]
    have hmax2 : max x ((2 : Rat) / 3) = (2 : Rat) / 3 := by
      simp only [max, Max.max]; rw [ite_eq_left hx]
    rw [hmax1, hmax2, Rat.add_zero]
  · have hgt : (2 : Rat) / 3 < x := Rat.not_le.mp hx
    have hsub_pos : (0 : Rat) < x - (2 : Rat) / 3 := by
      have h1 := rat_sub_lt_sub_right hgt ((2 : Rat) / 3)
      rwa [Rat.sub_self] at h1
    have hnot : ¬ (x - (2 : Rat) / 3 ≤ 0) := Rat.not_le.mpr hsub_pos
    have hmax1 : max (x - (2 : Rat) / 3) 0 = x - (2 : Rat) / 3 := by
      simp only [max, Max.max]; rw [ite_eq_right hnot]
    have hmax2 : max x ((2 : Rat) / 3) = x := by
      simp only [max, Max.max]; rw [ite_eq_right hx]
    rw [hmax1, hmax2, Rat.sub_eq_add_neg, Rat.add_comm x, ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add]

private theorem rat_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel _ ha]

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_div_mul_den {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (b * c) = (a / b) * ((1 : Rat) / c) := by
  have hbc : b * c ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.mp h with rfl | rfl <;> contradiction
  apply rat_div_eq_of_eq_mul hbc
  rw [Rat.mul_assoc (a / b), Rat.mul_comm b c, ← Rat.mul_assoc ((1 : Rat) / c) c b,
      rat_div_mul_cancel hc, Rat.one_mul, rat_div_mul_cancel hb]

private theorem density_excs_le {D r : Nat} {excs : List Nat}
    (hrD : r ≤ D) (hD : 0 < D)
    (hden : density (List.replicate (D - r) D ++ excs) ≤ 1) :
    density excs ≤ (r : Rat) / (D : Rat) := by
  rw [density_append, density_replicate] at hden
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
  have hD_ne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_pos
  have hDr_eq : ((D - r : Nat) : Rat) + (r : Rat) = (D : Rat) := by
    rw [← Rat.natCast_add, Nat.sub_add_cancel hrD]
  have hsum_one : ((D - r : Nat) : Rat) * ((1 : Rat) / (D : Rat)) + (r : Rat) / (D : Rat) = 1 := by
    rw [rat_mul_div_assoc, Rat.mul_one, ← rat_add_div, hDr_eq, rat_div_self hD_ne]
  have hden' : ((D - r : Nat) : Rat) * ((1 : Rat) / (D : Rat)) + density excs ≤
      ((D - r : Nat) : Rat) * ((1 : Rat) / (D : Rat)) + (r : Rat) / (D : Rat) :=
    Rat.le_trans hden (by rw [hsum_one]; exact Rat.le_refl)
  exact (Rat.add_le_add_left (c := ((D - r : Nat) : Rat) * ((1 : Rat) / (D : Rat)))).mp hden'

private theorem budget_excs_le {D r : Nat} {excs : List Nat}
    (hrD : r ≤ D) (hD : 0 < D)
    (hden : density (List.replicate (D - r) D ++ excs) ≤ 1) :
    finSum (fun i : Fin excs.length => (2 * (D : Rat)) / (excs[i] : Rat)) ≤ 2 * (r : Rat) := by
  have h1 := density_excs_le hrD hD hden
  rw [density_eq_finSum] at h1
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
  have hD_ne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_pos
  have h2D_nn : (0 : Rat) ≤ 2 * (D : Rat) :=
    Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 2)) (Rat.le_of_lt hD_pos)
  have hmul := Rat.mul_le_mul_of_nonneg_left h1 h2D_nn
  rw [← finSum_mul_left] at hmul
  have hlhs : (fun i : Fin excs.length => 2 * (D : Rat) * ((1 : Rat) / (excs[i] : Rat))) =
      (fun i : Fin excs.length => (2 * (D : Rat)) / (excs[i] : Rat)) := by
    funext i; rw [rat_mul_div_assoc, Rat.mul_one]
  have hrhs : 2 * (D : Rat) * ((r : Rat) / (D : Rat)) = 2 * (r : Rat) := by
    rw [Rat.mul_assoc, rat_mul_div_cancel hD_ne]
  rwa [hlhs, hrhs] at hmul

private theorem budget_prefix_le {D r N : Nat} {excs : List Nat}
    (hN : N ≤ excs.length) (hpos : ∀ d ∈ excs, 0 < d)
    (hbud : finSum (fun i : Fin excs.length => (2 * (D : Rat)) / (excs[i] : Rat)) ≤ 2 * (r : Rat)) :
    finSum (fun i : Fin N => (2 * (D : Rat)) / (excs[i.val]'(by omega) : Rat)) ≤ 2 * (r : Rat) := by
  rw [finSum_split hN] at hbud
  have htail_nn : (0 : Rat) ≤ finSum (fun i : Fin (excs.length - N) =>
      (2 * (D : Rat)) / (excs[N + i.val]'(by omega) : Rat)) := by
    apply finSum_nonneg
    intro i
    have hd : (0 : Rat) < (excs[N + i.val]'(by omega) : Rat) :=
      rat_natCast_pos (hpos _ (List.getElem_mem _))
    exact rat_div_nonneg
      (Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 2)) (rat_natCast_le (Nat.zero_le D))) hd
  have hle : finSum (fun i : Fin N => (2 * (D : Rat)) / (excs[i.val]'(by omega) : Rat)) ≤
      finSum (fun i : Fin N => (2 * (D : Rat)) / (excs[i.val]'(by omega) : Rat)) +
      finSum (fun i : Fin (excs.length - N) => (2 * (D : Rat)) / (excs[N + i.val]'(by omega) : Rat)) := by
    have h0 := (Rat.add_le_add_left (c := finSum (fun i : Fin N =>
      (2 * (D : Rat)) / (excs[i.val]'(by omega) : Rat)))).mpr htail_nn
    rwa [Rat.add_zero] at h0
  exact Rat.le_trans hle hbud

/-! ## Section 2: Threshold cut and `5 * T ≤ 18 * D` (`shifted_guards.md`, Section 1) -/

private theorem quota_mul_lt_three_halves (d u : Nat) :
    2 * ((if d ≤ u then 1 else 0) +
         (if (3 * d + 1) / 2 ≤ u then 1 else 0) +
         (if 2 * d + 1 ≤ u then 1 else 0)) * d < 3 * (u + 1) := by
  split <;> split <;> split <;> omega

private theorem threshold_five_T_le_18D {D r uBad : Nat} {excs : List Nat}
    (hr : 0 < r) (hDr : 4 * r ≤ D)
    (hgtD : ∀ d ∈ excs, D < d)
    (hden : density excs ≤ (r : Rat) / (D : Rat))
    (hT_le : uBad + 1 ≤ 3 * (D - r) + restorationCount excs uBad) :
    5 * (uBad + 1) ≤ 18 * D := by
  have hD_pos : 0 < D := by omega
  have hpos_excs : AllPos excs := fun d hd => by have := hgtD d hd; omega
  let T := uBad + 1
  have htot_eq : restorationCount excs uBad = Pinwheel.TwoVisits.totalQuota (quotaAt excs uBad) :=
    (totalQuota_quotaAt hpos_excs uBad).symm
  have hterm : ∀ i : Fin excs.length,
      (quotaAt excs uBad i : Rat) ≤ (3 * (T : Rat)) / 2 * ((1 : Rat) / (excs[i] : Rat)) := by
    intro i
    have hd_pos : 0 < excs[i] := allPos_getElem hpos_excs i
    have hnat : 2 * quotaAt excs uBad i * excs[i] ≤ 3 * T :=
      Nat.le_of_lt (quota_mul_lt_three_halves excs[i] uBad)
    have hrat : (quotaAt excs uBad i : Rat) * (2 * (excs[i] : Rat)) ≤ 3 * (T : Rat) := by
      have hc := rat_natCast_le hnat
      simp only [Rat.natCast_mul] at hc
      change (2 : Rat) * (quotaAt excs uBad i : Rat) * (excs[i] : Rat) ≤ 3 * (T : Rat) at hc
      have hre : (2 : Rat) * (quotaAt excs uBad i : Rat) * (excs[i] : Rat) =
          (quotaAt excs uBad i : Rat) * (2 * (excs[i] : Rat)) := by
        rw [Rat.mul_comm (2 : Rat), Rat.mul_assoc]
      rwa [hre] at hc
    have h2d_pos : (0 : Rat) < 2 * (excs[i] : Rat) :=
      Rat.mul_pos (rat_natCast_pos (by omega : 0 < 2)) (rat_natCast_pos hd_pos)
    have hdiv := (rat_le_div_iff h2d_pos).mpr hrat
    have hrhs : (3 * (T : Rat)) / (2 * (excs[i] : Rat)) =
        (3 * (T : Rat)) / 2 * ((1 : Rat) / (excs[i] : Rat)) :=
      rat_div_mul_den
        (rat_ne_zero_of_pos (rat_natCast_pos (by omega : 0 < 2)))
        (rat_ne_zero_of_pos (rat_natCast_pos hd_pos))
    rwa [hrhs] at hdiv
  have hrc_rat : (restorationCount excs uBad : Rat) ≤
      (3 * (T : Rat)) / 2 * ((r : Rat) / (D : Rat)) := by
    rw [htot_eq]
    unfold Pinwheel.TwoVisits.totalQuota
    rw [finSum_natCast_eq]
    have h1 := finSum_le hterm
    rw [finSum_mul_left, ← density_eq_finSum] at h1
    have h3T2_nn : (0 : Rat) ≤ (3 * (T : Rat)) / 2 :=
      rat_div_nonneg
        (Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 3)) (rat_natCast_le (Nat.zero_le T)))
        (rat_natCast_pos (by omega : 0 < 2))
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left hden h3T2_nn)
  have hT_rat : (T : Rat) ≤ 3 * ((D - r : Nat) : Rat) +
      (3 * (T : Rat)) / 2 * ((r : Rat) / (D : Rat)) := by
    have hc : (T : Rat) ≤ 3 * ((D - r : Nat) : Rat) + (restorationCount excs uBad : Rat) := by
      have := rat_natCast_le hT_le
      simpa [T, Rat.natCast_add, Rat.natCast_mul] using this
    exact Rat.le_trans hc ((Rat.add_le_add_left (c := 3 * ((D - r : Nat) : Rat))).mpr hrc_rat)
  have h2D_pos : (0 : Rat) < 2 * (D : Rat) :=
    Rat.mul_pos (rat_natCast_pos (by omega : 0 < 2)) (rat_natCast_pos hD_pos)
  have h2_ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos (by omega : 0 < 2))
  have hD_ne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos hD_pos)
  have hmul := Rat.mul_le_mul_of_nonneg_right hT_rat (Rat.le_of_lt h2D_pos)
  rw [Rat.add_mul] at hmul
  have hterm2 : (3 * (T : Rat)) / 2 * ((r : Rat) / (D : Rat)) * (2 * (D : Rat)) =
      3 * (T : Rat) * (r : Rat) := by
    rw [Rat.mul_assoc ((3 * (T : Rat)) / 2), Rat.mul_comm (2 : Rat) (D : Rat),
        ← Rat.mul_assoc ((r : Rat) / (D : Rat)) (D : Rat) 2,
        rat_div_mul_cancel hD_ne,
        ← Rat.mul_assoc ((3 * (T : Rat)) / 2) (r : Rat) 2,
        rat_mul_right_comm ((3 * (T : Rat)) / 2) (r : Rat) 2,
        rat_div_mul_cancel h2_ne]
  rw [hterm2] at hmul
  have hnat_ineq : 2 * D * T ≤ 6 * D * (D - r) + 3 * r * T := by
    have hcast : ((2 * D * T : Nat) : Rat) ≤ ((6 * D * (D - r) + 3 * r * T : Nat) : Rat) := by
      have h1 : (T : Rat) * (2 * (D : Rat)) = ((2 * D * T : Nat) : Rat) := by
        simp only [Rat.natCast_mul]; rw [Rat.mul_comm]; rfl
      have h2 : 3 * ((D - r : Nat) : Rat) * (2 * (D : Rat)) = ((6 * D * (D - r) : Nat) : Rat) := by
        have h32 : (3 : Rat) * 2 = 6 := by
          change ((3 : Nat) : Rat) * ((2 : Nat) : Rat) = ((6 : Nat) : Rat)
          rw [← Rat.natCast_mul]
        simp only [Rat.natCast_mul]
        rw [Rat.mul_comm (2 : Rat) (D : Rat), ← Rat.mul_assoc,
            Rat.mul_assoc 3 ((D - r : Nat) : Rat) (D : Rat),
            Rat.mul_comm ((D - r : Nat) : Rat) (D : Rat),
            ← Rat.mul_assoc 3 (D : Rat) ((D - r : Nat) : Rat),
            rat_mul_right_comm (3 * (D : Rat)) ((D - r : Nat) : Rat) 2,
            rat_mul_right_comm 3 (D : Rat) 2, h32]
        rfl
      have h3 : 3 * (T : Rat) * (r : Rat) = ((3 * r * T : Nat) : Rat) := by
        simp only [Rat.natCast_mul]; rw [rat_mul_right_comm]; rfl
      rw [Rat.natCast_add, ← h1, ← h2, ← h3]
      exact hmul
    exact_mod_cast hcast
  have hsub : (2 * D - 3 * r) * T ≤ 6 * D * (D - r) := by
    have hmul_sub : (2 * D - 3 * r) * T + 3 * r * T = 2 * D * T := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have h5 : 5 * ((2 * D - 3 * r) * T) ≤ 5 * (6 * D * (D - r)) :=
    Nat.mul_le_mul_left 5 hsub
  have h30_le : 5 * (6 * D * (D - r)) ≤ 18 * D * (2 * D - 3 * r) := by
    have h1 : 5 * (6 * D * (D - r)) = 30 * D * (D - r) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have h2 : 30 * D * (D - r) + 30 * D * r = 30 * D * D := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : 18 * D * (2 * D - 3 * r) + 18 * D * (3 * r) = 18 * D * (2 * D) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h4 : 18 * D * (3 * r) = 54 * D * r := by
      rw [← Nat.mul_assoc, Nat.mul_comm (18 * D) 3, ← Nat.mul_assoc]
    have h5a : 18 * D * (2 * D) = 36 * D * D := by
      rw [← Nat.mul_assoc, Nat.mul_comm (18 * D) 2, ← Nat.mul_assoc]
    have h6 : 24 * D * r ≤ 6 * D * D := by
      have := Nat.mul_le_mul_left (6 * D) hDr
      have hl : 6 * D * (4 * r) = 24 * D * r := by
        rw [← Nat.mul_assoc, Nat.mul_comm (6 * D) 4, ← Nat.mul_assoc]
      rwa [hl] at this
    have hD2 : 30 * D * D + 6 * D * D = 36 * D * D := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    have hDr2 : 30 * D * r + 24 * D * r = 54 * D * r := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    rw [h1]
    omega
  have hcomb : (5 * T) * (2 * D - 3 * r) ≤ (18 * D) * (2 * D - 3 * r) := by
    have hl : (5 * T) * (2 * D - 3 * r) = 5 * ((2 * D - 3 * r) * T) := by
      rw [Nat.mul_assoc, Nat.mul_comm T (2 * D - 3 * r)]
    rw [hl]
    exact Nat.le_trans h5 h30_le
  exact Nat.le_of_mul_le_mul_right hcomb (by omega : 0 < 2 * D - 3 * r)

private theorem quotaAt_le_one_of_gt_3D {ds : List Nat} {D uBad : Nat}
    (h5T : 5 * (uBad + 1) ≤ 18 * D) (i : Fin ds.length) (hd : 3 * D < ds[i]) :
    quotaAt ds uBad i ≤ 1 := by
  unfold quotaAt
  split <;> split <;> split <;> omega

private theorem quotaAt_le_two_of_gt_2D {ds : List Nat} {D uBad : Nat}
    (h5T : 5 * (uBad + 1) ≤ 18 * D) (i : Fin ds.length) (hd : 2 * D < ds[i]) :
    quotaAt ds uBad i ≤ 2 := by
  unfold quotaAt
  split <;> split <;> split <;> omega

private theorem quotaAt_eq_zero_of_gt_uBad {ds : List Nat} {uBad : Nat}
    (i : Fin ds.length) (hd : uBad < ds[i]) :
    quotaAt ds uBad i = 0 := by
  unfold quotaAt
  split <;> split <;> split <;> omega

/-! ## Section 3: First cut `(k, q)` and eq. (1) (`shifted_guards.md`, Section 1) -/

private def firstCutK (D : Nat) {N : Nat} (d : Fin N → Nat) : Nat :=
  ((List.finRange N).map (fun i => (i.val + 1) - (d i - 3 * D))).foldl max 0

private theorem firstCutK_le (D : Nat) {N : Nat} (d : Fin N → Nat) :
    firstCutK D d ≤ N := by
  unfold firstCutK
  apply foldl_max_le _ 0 N (Nat.zero_le N)
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨i, _, rfl⟩
  omega

private theorem firstCut_late_ge (D : Nat) {N : Nat} (d : Fin N → Nat)
    (j : Fin (N - firstCutK D d)) :
    3 * D + (j.val + 1) ≤ d ⟨firstCutK D d + j.val, by
      have := firstCutK_le D d; omega⟩ := by
  have hk_le := firstCutK_le D d
  let idx : Fin N := ⟨firstCutK D d + j.val, by omega⟩
  have hmem : (idx.val + 1) - (d idx - 3 * D) ∈
      (List.finRange N).map (fun i => (i.val + 1) - (d i - 3 * D)) :=
    List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
  have hle : (idx.val + 1) - (d idx - 3 * D) ≤ firstCutK D d :=
    foldl_max_ge_mem _ 0 _ hmem
  dsimp only [idx] at hle ⊢
  omega

private theorem firstCut_witness {D N : Nat} {d : Fin N → Nat}
    (hd_sorted : ∀ i j : Fin N, i.val ≤ j.val → d i ≤ d j)
    (hk_pos : 0 < firstCutK D d) :
    ∃ v, v ≤ N - firstCutK D d ∧
      ∀ i : Fin N, i.val < firstCutK D d + v → d i ≤ 3 * D + v := by
  have hk_le := firstCutK_le D d
  rcases foldl_max_eq_init_or_mem
      ((List.finRange N).map (fun i => (i.val + 1) - (d i - 3 * D))) 0 with h0 | hmem
  · change firstCutK D d = 0 at h0; omega
  · rw [List.mem_map] at hmem
    rcases hmem with ⟨iw, _, hiw⟩
    change (iw.val + 1) - (d iw - 3 * D) = firstCutK D d at hiw
    let v := iw.val + 1 - firstCutK D d
    have hv_le : v ≤ N - firstCutK D d := by omega
    have hdiw : d iw ≤ 3 * D + v := by omega
    refine ⟨v, hv_le, fun i hi => ?_⟩
    have hle_iw : i.val ≤ iw.val := by omega
    exact Nat.le_trans (hd_sorted i iw hle_iw) hdiw

private theorem totalQuota_if_bound {m r N : Nat} (hrN : r ≤ N) (hNm : N ≤ m)
    (q : Fin m → Nat)
    (h1 : ∀ i : Fin m, i.val < r → q i ≤ 3)
    (h2 : ∀ i : Fin m, r ≤ i.val → i.val < N → q i ≤ 1)
    (h3 : ∀ i : Fin m, N ≤ i.val → q i = 0) :
    ((List.finRange m).map q).sum ≤ 3 * r + (N - r) := by
  have hgen : ∀ (l : List (Fin m)),
      (l.map q).sum ≤ (l.map (fun i : Fin m => if i.val < r then 3 else if i.val < N then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx : q x ≤ (if x.val < r then 3 else if x.val < N then 1 else 0) := by
        by_cases hxr : x.val < r
        · rw [ite_eq_left hxr]; exact h1 x hxr
        · rw [ite_eq_right hxr]
          by_cases hxN : x.val < N
          · rw [ite_eq_left hxN]; exact h2 x (by omega) hxN
          · rw [ite_eq_right hxN]; rw [h3 x (by omega)]; exact Nat.le_refl 0
      exact Nat.add_le_add hx ih
  have hsum_exact :
      ((List.finRange m).map (fun i : Fin m =>
        if i.val < r then 3 else if i.val < N then 1 else 0)).sum = 3 * r + (N - r) := by
    have hsplit : ∀ (k : Nat) (hk : k ≤ m),
        ((List.finRange k).map (fun i : Fin k =>
          if i.val < r then 3 else if i.val < N then 1 else 0)).sum =
        3 * min k r + (min k N - min k r) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.finRange_succ_last, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, List.map_map]
        have hmap : ((List.finRange k).map
            ((fun i : Fin (k + 1) => if i.val < r then 3 else if i.val < N then 1 else 0) ∘
              Fin.castSucc)) =
            ((List.finRange k).map (fun i : Fin k =>
              if i.val < r then 3 else if i.val < N then 1 else 0)) := by
          apply List.map_congr_left; intro i _; rfl
        rw [hmap, ih (by omega)]
        simp only [Fin.val_last]
        by_cases h1 : k < r <;> by_cases h2 : k < N <;> simp [h1, h2] <;> omega
    have hfinal := hsplit m (Nat.le_refl m)
    rw [Nat.min_eq_right (Nat.le_trans hrN hNm), Nat.min_eq_right hNm] at hfinal
    exact hfinal
  exact Nat.le_trans (hgen (List.finRange m)) (Nat.le_of_eq hsum_exact)

private theorem firstCutK_gt_r {D r uBad : Nat} {excs : List Nat}
    (hrD : r ≤ D) (hsort : Sorted excs)
    (hgtD : ∀ d ∈ excs, D < d)
    (huBad_ge : 3 * D ≤ uBad)
    (hT_le : uBad + 1 ≤ 3 * (D - r) + restorationCount excs uBad)
    (h5T : 5 * (uBad + 1) ≤ 18 * D) :
    r < firstCutK D (fun i : Fin (countLe excs uBad) =>
      excs[i.val]'(Nat.lt_of_lt_of_le i.isLt (countLe_le_length excs uBad))) := by
  let N := countLe excs uBad
  have hN_le : N ≤ excs.length := countLe_le_length excs uBad
  let d : Fin N → Nat := fun i => excs[i.val]'(Nat.lt_of_lt_of_le i.isLt hN_le)
  let k := firstCutK D d
  have hk_le : k ≤ N := firstCutK_le D d
  have hpos_excs : AllPos excs := fun x hx => by have := hgtD x hx; omega
  have htot : restorationCount excs uBad = ((List.finRange excs.length).map (quotaAt excs uBad)).sum :=
    (totalQuota_quotaAt hpos_excs uBad).symm
  apply Classical.byContradiction
  intro hkr
  have hk_le_r : k ≤ r := by change ¬ (r < k) at hkr; omega
  by_cases hNr : N ≤ r
  · have hrc_le : restorationCount excs uBad ≤ 3 * N := by
      rw [htot]
      have h := totalQuota_if_bound (Nat.le_refl N) hN_le (quotaAt excs uBad)
        (fun i _ => quotaAt_le_three excs uBad i)
        (fun i hi1 hi2 => by omega)
        (fun i hi => by
          have hgt : uBad < excs[i] := by
            have hiff := sorted_getElem_le_iff_lt_countLe hsort uBad i
            omega
          exact quotaAt_eq_zero_of_gt_uBad i hgt)
      omega
    omega
  · have hrN : r < N := by omega
    have hrc_le : restorationCount excs uBad ≤ 3 * r + (N - r) := by
      rw [htot]
      apply totalQuota_if_bound (Nat.le_of_lt hrN) hN_le (quotaAt excs uBad)
      · intro i _; exact quotaAt_le_three excs uBad i
      · intro i hir hiN
        have hlat := firstCut_late_ge D d ⟨i.val - k, by omega⟩
        dsimp only at hlat
        have hidx : firstCutK D d + (i.val - k) = i.val := by change k + (i.val - k) = i.val; omega
        have hdeq : d ⟨firstCutK D d + (i.val - k), by omega⟩ = excs[i] := by
          dsimp only [d]; change excs[firstCutK D d + (i.val - k)]'(by omega) = excs[i.val]; congr 1
        rw [hdeq] at hlat
        exact quotaAt_le_one_of_gt_3D h5T i (by omega)
      · intro i hiN
        have hgt : uBad < excs[i] := by
          have hiff := sorted_getElem_le_iff_lt_countLe hsort uBad i
          omega
        exact quotaAt_eq_zero_of_gt_uBad i hgt
    have hlast_ge : 3 * D + (N - k) ≤ d ⟨N - 1, by omega⟩ := by
      have hlat := firstCut_late_ge D d ⟨N - k - 1, by omega⟩
      dsimp only at hlat
      have hidx : firstCutK D d + (N - k - 1) = N - 1 := by change k + (N - k - 1) = N - 1; omega
      have hdeq : d ⟨firstCutK D d + (N - k - 1), by omega⟩ = d ⟨N - 1, by omega⟩ := by
        congr 1; exact Fin.ext hidx
      rw [hdeq] at hlat
      omega
    have hlast_le : d ⟨N - 1, by omega⟩ ≤ uBad := by
      have hiff := sorted_getElem_le_iff_lt_countLe hsort uBad ⟨N - 1, by omega⟩
      exact hiff.mpr (by dsimp only [N]; omega)
    omega

private theorem firstCut_linear_bound {D r N k v : Nat} {d : Fin N → Nat}
    (hr : 0 < r) (hDr : 4 * r ≤ D) (hkv : k + v ≤ N)
    (hd_pos : ∀ i : Fin N, 0 < d i)
    (hd_le : ∀ i : Fin N, i.val < k + v → d i ≤ 3 * D + v)
    (hbud : finSum (fun i : Fin N => (2 * (D : Rat)) / (d i : Rat)) ≤ 2 * (r : Rat)) :
    4 * k + 3 * v ≤ 3 * D := by
  have hD_pos : 0 < D := by omega
  have h3Dv_pos : (0 : Rat) < ((3 * D + v : Nat) : Rat) := rat_natCast_pos (by omega)
  have h2D_nn : (0 : Rat) ≤ 2 * (D : Rat) :=
    Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 2)) (rat_natCast_le (Nat.zero_le D))
  have hpref_le : finSum (fun i : Fin (k + v) => (2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) ≤
      2 * (r : Rat) := by
    rw [finSum_split hkv] at hbud
    have htail_nn : (0 : Rat) ≤ finSum (fun i : Fin (N - (k + v)) =>
        (2 * (D : Rat)) / (d ⟨k + v + i.val, by omega⟩ : Rat)) :=
      finSum_nonneg (fun i => rat_div_nonneg h2D_nn (rat_natCast_pos (hd_pos _)))
    have h0 := (Rat.add_le_add_left (c := finSum (fun i : Fin (k + v) =>
      (2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)))).mpr htail_nn
    rw [Rat.add_zero] at h0
    exact Rat.le_trans h0 hbud
  have hlow : ((k + v : Nat) : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) ≤
      finSum (fun i : Fin (k + v) => (2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) := by
    rw [← finSum_const]
    apply finSum_le
    intro i
    exact rat_div_le_div_of_le_right h2D_nn (rat_natCast_pos (hd_pos _))
      (rat_natCast_le (hd_le ⟨i.val, by omega⟩ i.isLt))
  have hcomb := Rat.le_trans hlow hpref_le
  have hmul := Rat.mul_le_mul_of_nonneg_right hcomb (Rat.le_of_lt h3Dv_pos)
  rw [Rat.mul_assoc, rat_div_mul_cancel (rat_ne_zero_of_pos h3Dv_pos)] at hmul
  have hnat : (k + v) * (2 * D) ≤ 2 * r * (3 * D + v) := by
    have hcast : (((k + v) * (2 * D) : Nat) : Rat) ≤ ((2 * r * (3 * D + v) : Nat) : Rat) := by
      simpa [Rat.natCast_mul] using hmul
    exact_mod_cast hcast
  have hkvD : (k + v) * D ≤ r * (3 * D + v) := by
    have h1 : 2 * ((k + v) * D) ≤ 2 * (r * (3 * D + v)) := by
      have hl : 2 * ((k + v) * D) = (k + v) * (2 * D) := by
        rw [Nat.mul_comm (k + v) (2 * D), Nat.mul_assoc 2 D (k + v), Nat.mul_comm D (k + v)]
      have hr' : 2 * (r * (3 * D + v)) = 2 * r * (3 * D + v) := (Nat.mul_assoc 2 r _).symm
      rw [hl, hr']; exact hnat
    exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < 2)
  have h4 : (4 * (k + v)) * D ≤ (3 * D + v) * D := by
    have h1 : 4 * ((k + v) * D) ≤ 4 * (r * (3 * D + v)) := Nat.mul_le_mul_left 4 hkvD
    have h2 : (4 * r) * (3 * D + v) ≤ D * (3 * D + v) := Nat.mul_le_mul_right (3 * D + v) hDr
    have hl : 4 * ((k + v) * D) = (4 * (k + v)) * D := (Nat.mul_assoc 4 (k + v) D).symm
    have hm : 4 * (r * (3 * D + v)) = (4 * r) * (3 * D + v) := (Nat.mul_assoc 4 r _).symm
    rw [hl, hm] at h1
    rw [Nat.mul_comm (3 * D + v) D]
    exact Nat.le_trans h1 h2
  have h4le := Nat.le_of_mul_le_mul_right h4 hD_pos
  omega

private theorem firstCut_weighted_lower {D k v : Nat} (hD : 0 < D)
    (hlin : 4 * k + 3 * v ≤ 3 * D) :
    (k : Rat) * ((2 : Rat) / 3) + (v : Rat) / 2 ≤
      ((k + v : Nat) : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) := by
  have h6_pos : (0 : Rat) < (6 : Rat) := rat_natCast_pos (by omega : 0 < 6)
  have h3Dv_pos : (0 : Rat) < ((3 * D + v : Nat) : Rat) := rat_natCast_pos (by omega)
  have hden_pos : (0 : Rat) < 6 * ((3 * D + v : Nat) : Rat) := Rat.mul_pos h6_pos h3Dv_pos
  apply rat_le_of_mul_le_mul_right hden_pos
  have h23_6 : ((2 : Rat) / 3) * 6 = 4 := rat_nat_div_mul (by omega : 0 < 3) (by omega : 2 * 6 = 4 * 3)
  have h12_6 : ((1 : Rat) / 2) * 6 = 3 := rat_nat_div_mul (by omega : 0 < 2) (by omega : 1 * 6 = 3 * 2)
  have h2_6 : (2 : Rat) * 6 = 12 := by
    change ((2 : Nat) : Rat) * ((6 : Nat) : Rat) = ((12 : Nat) : Rat)
    rw [← Rat.natCast_mul]
  have hlhs : ((k : Rat) * ((2 : Rat) / 3) + (v : Rat) / 2) * (6 * ((3 * D + v : Nat) : Rat)) =
      (((4 * k + 3 * v) * (3 * D + v) : Nat) : Rat) := by
    rw [Rat.add_mul, ← Rat.mul_assoc ((k : Rat) * ((2 : Rat) / 3)) 6,
        Rat.mul_assoc (k : Rat) ((2 : Rat) / 3) 6, h23_6,
        ← Rat.mul_assoc ((v : Rat) / 2) 6,
        Rat.div_def (v : Rat) 2, Rat.mul_assoc (v : Rat) (2 : Rat)⁻¹ 6]
    have hv6 : (2 : Rat)⁻¹ * 6 = 3 := by
      have : ((1 : Rat) / 2) * 6 = (2 : Rat)⁻¹ * 6 := by rw [Rat.div_def, Rat.one_mul]
      rw [← this, h12_6]
    rw [hv6, ← Rat.add_mul, Rat.mul_comm (k : Rat) 4, Rat.mul_comm (v : Rat) 3]
    simp only [Rat.natCast_mul, Rat.natCast_add]; rfl
  have hrhs : ((k + v : Nat) : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) *
      (6 * ((3 * D + v : Nat) : Rat)) = (((k + v) * (12 * D) : Nat) : Rat) := by
    rw [Rat.mul_comm 6 ((3 * D + v : Nat) : Rat),
        ← Rat.mul_assoc (((k + v : Nat) : Rat) * _),
        Rat.mul_assoc ((k + v : Nat) : Rat),
        rat_div_mul_cancel (rat_ne_zero_of_pos h3Dv_pos),
        Rat.mul_assoc ((k + v : Nat) : Rat),
        rat_mul_right_comm 2 (D : Rat) 6, h2_6]
    simp only [Rat.natCast_mul]; rfl
  rw [hlhs, hrhs]
  apply rat_natCast_le
  have h1 : (4 * k + 3 * v) * (3 * D + v) = (4 * k + 3 * v) * (3 * D) + (4 * k + 3 * v) * v :=
    Nat.mul_add _ _ _
  have h2 : (4 * k + 3 * v) * v ≤ (3 * D) * v := Nat.mul_le_mul_right v hlin
  have h3 : (4 * k + 3 * v) * (3 * D) + (3 * D) * v = (k + v) * (12 * D) := by
    have ha : (4 * k + 3 * v) * (3 * D) = 4 * k * (3 * D) + 3 * v * (3 * D) := Nat.add_mul ..
    have hb : 4 * k * (3 * D) = k * (12 * D) := by
      rw [Nat.mul_comm 4 k, Nat.mul_assoc k 4 (3 * D), ← Nat.mul_assoc 4 3 D]
    have hc : 3 * v * (3 * D) + 3 * D * v = v * (12 * D) := by
      rw [Nat.mul_comm (3 * D) v, Nat.mul_comm 3 v, Nat.mul_assoc v 3 (3 * D),
          ← Nat.mul_assoc 3 3 D, ← Nat.mul_add v (9 * D) (3 * D)]
      have : 9 * D + 3 * D = 12 * D := by omega
      rw [this]
    rw [ha, hb, Nat.add_assoc, hc, ← Nat.add_mul]
  omega

private theorem firstCut_eq1 {D r N uBad : Nat} {d : Fin N → Nat}
    (hr : 0 < r) (hDr : 4 * r ≤ D)
    (hd_sorted : ∀ i j : Fin N, i.val ≤ j.val → d i ≤ d j)
    (hd_pos : ∀ i : Fin N, 0 < d i)
    (hd_le_uBad : ∀ i : Fin N, d i ≤ uBad)
    (h5T : 5 * (uBad + 1) ≤ 18 * D)
    (hk_pos : 0 < firstCutK D d)
    (hbud : finSum (fun i : Fin N => (2 * (D : Rat)) / (d i : Rat)) ≤ 2 * (r : Rat)) :
    finSum (fun i : Fin (firstCutK D d) =>
      max ((2 * (D : Rat)) / (d ⟨i.val, Nat.lt_of_lt_of_le i.isLt (firstCutK_le D d)⟩ : Rat))
          ((2 : Rat) / 3))
    + ((N - firstCutK D d : Nat) : Rat) / 2 ≤ 2 * (r : Rat) := by
  let k := firstCutK D d
  have hD_pos : 0 < D := by omega
  have hk_le : k ≤ N := firstCutK_le D d
  rcases firstCut_witness hd_sorted hk_pos with ⟨v, hv_le, hdw⟩
  have hkv_le : k + v ≤ N := by omega
  have hlin : 4 * k + 3 * v ≤ 3 * D :=
    firstCut_linear_bound hr hDr hkv_le hd_pos hdw hbud
  have h2D_nn : (0 : Rat) ≤ 2 * (D : Rat) :=
    Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 2)) (rat_natCast_le (Nat.zero_le D))
  have h3Dv_le : (2 * (D : Rat)) / ((3 * D + v : Nat) : Rat) ≤ (2 : Rat) / 3 := by
    have h1 : (2 * (D : Rat)) / ((3 * D + v : Nat) : Rat) ≤ (2 * (D : Rat)) / ((3 * D : Nat) : Rat) :=
      rat_div_le_div_of_le_right h2D_nn (rat_natCast_pos (by omega : 0 < 3 * D))
        (rat_natCast_le (by omega : 3 * D ≤ 3 * D + v))
    have h2 : (2 * (D : Rat)) / ((3 * D : Nat) : Rat) = (2 : Rat) / 3 := by
      rw [Rat.natCast_mul]
      exact rat_div_mul_cancel_right (rat_ne_zero_of_pos (rat_natCast_pos (by omega : 0 < 3)))
        (rat_ne_zero_of_pos (rat_natCast_pos hD_pos))
    rwa [h2] at h1
  -- Part 1 (`0 .. k - 1`): `(2D / (3D + v)) + max (2D/d_i - 2/3, 0) ≤ 2D / d_i`
  have hpart1 : (k : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) +
      finSum (fun i : Fin k =>
        max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat) - (2 : Rat) / 3) 0) ≤
      finSum (fun i : Fin k => (2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) := by
    rw [← finSum_const, ← finSum_add]
    apply finSum_le
    intro i
    let x := (2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)
    by_cases hx : x ≤ (2 : Rat) / 3
    · have hsub : x - (2 : Rat) / 3 ≤ 0 := by
        have := rat_sub_le_sub_right hx ((2 : Rat) / 3); rwa [Rat.sub_self] at this
      have hm : max (x - (2 : Rat) / 3) 0 = 0 := by
        simp only [max, Max.max]; rw [ite_eq_left hsub]
      rw [hm, Rat.add_zero]
      exact rat_div_le_div_of_le_right h2D_nn (rat_natCast_pos (hd_pos _))
        (rat_natCast_le (hdw ⟨i.val, by omega⟩ (by dsimp only; omega)))
    · have hgt : (2 : Rat) / 3 < x := Rat.not_le.mp hx
      have hsub_pos : (0 : Rat) < x - (2 : Rat) / 3 := by
        have := rat_sub_lt_sub_right hgt ((2 : Rat) / 3); rwa [Rat.sub_self] at this
      have hm : max (x - (2 : Rat) / 3) 0 = x - (2 : Rat) / 3 := by
        simp only [max, Max.max]; rw [ite_eq_right (Rat.not_le.mpr hsub_pos)]
      rw [hm]
      have h1 := (Rat.add_le_add_right (c := x - (2 : Rat) / 3)).mpr h3Dv_le
      have h2 : (2 : Rat) / 3 + (x - (2 : Rat) / 3) = x := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm x, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rwa [h2] at h1
  -- Part 2 (`k .. k + v - 1`): `v * (2D / (3D + v)) ≤ ∑_{k ≤ i < k + v} 2D / d_i`
  have hpart2 : (v : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) ≤
      finSum (fun i : Fin v => (2 * (D : Rat)) / (d ⟨k + i.val, by omega⟩ : Rat)) := by
    rw [← finSum_const]
    apply finSum_le
    intro i
    exact rat_div_le_div_of_le_right h2D_nn (rat_natCast_pos (hd_pos _))
      (rat_natCast_le (hdw ⟨k + i.val, by omega⟩ (by dsimp only; omega)))
  -- Part 3 (`k + v .. N - 1`): `(q - v) / 2 ≤ ∑_{k + v ≤ i < N} 2D / d_i`
  have hpart3 : ((N - (k + v) : Nat) : Rat) / 2 ≤
      finSum (fun i : Fin (N - (k + v)) =>
        (2 * (D : Rat)) / (d ⟨k + v + i.val, by omega⟩ : Rat)) := by
    have hconst : ((N - (k + v) : Nat) : Rat) / 2 =
        finSum (fun _ : Fin (N - (k + v)) => (1 : Rat) / 2) := by
      rw [finSum_const, rat_mul_div_assoc, Rat.mul_one]
    rw [hconst]
    apply finSum_le
    intro i
    have hd_lt_4D : d ⟨k + v + i.val, by omega⟩ ≤ 4 * D := by
      have := hd_le_uBad ⟨k + v + i.val, by omega⟩; omega
    have h1 : (2 * (D : Rat)) / ((4 * D : Nat) : Rat) ≤
        (2 * (D : Rat)) / (d ⟨k + v + i.val, by omega⟩ : Rat) :=
      rat_div_le_div_of_le_right h2D_nn (rat_natCast_pos (hd_pos _)) (rat_natCast_le hd_lt_4D)
    have h2 : (2 * (D : Rat)) / ((4 * D : Nat) : Rat) = (1 : Rat) / 2 := by
      apply rat_div_eq_of_eq_mul (rat_ne_zero_of_pos (rat_natCast_pos (by omega : 0 < 4 * D)))
      rw [Rat.natCast_mul, ← Rat.mul_assoc]
      change ((2 : Nat) : Rat) * (D : Rat) = ((1 : Nat) : Rat) / ((2 : Nat) : Rat) * ((4 : Nat) : Rat) * (D : Rat)
      rw [rat_nat_div_mul (by omega : 0 < 2) (by omega : 1 * 4 = 2 * 2)]
    rwa [h2] at h1
  -- Split `finSum` on `N` into `0..k-1`, `k..k+v-1`, `k+v..N-1`
  have hsplitN :
      finSum (fun i : Fin N => (2 * (D : Rat)) / (d i : Rat)) =
      finSum (fun i : Fin k => (2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) +
      finSum (fun i : Fin v => (2 * (D : Rat)) / (d ⟨k + i.val, by omega⟩ : Rat)) +
      finSum (fun i : Fin (N - (k + v)) =>
        (2 * (D : Rat)) / (d ⟨k + v + i.val, by omega⟩ : Rat)) := by
    rw [finSum_split hkv_le]
    congr 1
    rw [finSum_split (by omega : k ≤ k + v)]
    congr 1
    exact finSum_congr_len (by omega) (fun i => rfl)
  -- Combine Parts 1 + 2 + 3
  have hsum12 : ((k + v : Nat) : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) +
      finSum (fun i : Fin k =>
        max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat) - (2 : Rat) / 3) 0) ≤
      finSum (fun i : Fin k => (2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) +
      finSum (fun i : Fin v => (2 * (D : Rat)) / (d ⟨k + i.val, by omega⟩ : Rat)) := by
    have hadd := rat_add_le_add hpart1 hpart2
    have hre : ((k + v : Nat) : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) +
        finSum (fun i : Fin k =>
          max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat) - (2 : Rat) / 3) 0) =
        ((k : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) +
          finSum (fun i : Fin k =>
            max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat) - (2 : Rat) / 3) 0)) +
        (v : Rat) * ((2 * (D : Rat)) / ((3 * D + v : Nat) : Rat)) := by
      rw [Rat.natCast_add, Rat.add_mul, Rat.add_assoc,
          Rat.add_comm ((v : Rat) * _), ← Rat.add_assoc]
    rwa [← hre] at hadd
  have hmax_sum : (k : Rat) * ((2 : Rat) / 3) +
      finSum (fun i : Fin k =>
        max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat) - (2 : Rat) / 3) 0) =
      finSum (fun i : Fin k =>
        max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) := by
    rw [← finSum_const, ← finSum_add]
    congr 1; funext i; exact rat_two_thirds_add_max _
  have hw := firstCut_weighted_lower hD_pos hlin
  have h12' : finSum (fun i : Fin k =>
      max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) + (v : Rat) / 2 ≤
      finSum (fun i : Fin k => (2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) +
      finSum (fun i : Fin v => (2 * (D : Rat)) / (d ⟨k + i.val, by omega⟩ : Rat)) := by
    have hstep := (Rat.add_le_add_right (c := finSum (fun i : Fin k =>
      max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat) - (2 : Rat) / 3) 0))).mpr hw
    have hle := Rat.le_trans hstep hsum12
    have hre : (k : Rat) * ((2 : Rat) / 3) + (v : Rat) / 2 +
        finSum (fun i : Fin k =>
          max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat) - (2 : Rat) / 3) 0) =
        finSum (fun i : Fin k =>
          max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) + (v : Rat) / 2 := by
      rw [Rat.add_assoc, Rat.add_comm ((v : Rat) / 2), ← Rat.add_assoc, hmax_sum]
    rwa [hre] at hle
  have h123 := rat_add_le_add h12' hpart3
  rw [← hsplitN] at h123
  have hvq : (v : Rat) / 2 + ((N - (k + v) : Nat) : Rat) / 2 = ((N - k : Nat) : Rat) / 2 := by
    rw [← rat_add_div, ← Rat.natCast_add]
    have hnat : v + (N - (k + v)) = N - k := by omega
    rw [hnat]
  rw [Rat.add_assoc, hvq] at h123
  exact Rat.le_trans h123 hbud

/-! ## Section 4: Prefix cut `(b, a, dedLen)` and `ReducedInput` (`shifted_guards.md`, Section 2) -/

private theorem eq1_k_le_3r {D r k q : Nat} {d : Fin k → Nat}
    (heq1 : finSum (fun i : Fin k => max ((2 * (D : Rat)) / (d i : Rat)) ((2 : Rat) / 3)) +
      (q : Rat) / 2 ≤ 2 * (r : Rat)) :
    k ≤ 3 * r := by
  have hsum : (k : Rat) * ((2 : Rat) / 3) ≤
      finSum (fun i : Fin k => max ((2 * (D : Rat)) / (d i : Rat)) ((2 : Rat) / 3)) := by
    rw [← finSum_const]
    exact finSum_le (fun i => ReducedInput.rat_le_max_right _ _)
  have hq_nn : (0 : Rat) ≤ (q : Rat) / 2 :=
    rat_div_nonneg (rat_natCast_le (Nat.zero_le q)) (rat_natCast_pos (by omega : 0 < 2))
  have h1 : (k : Rat) * ((2 : Rat) / 3) ≤ 2 * (r : Rat) := by
    have h0 := rat_add_le_add hsum hq_nn
    rw [Rat.add_zero] at h0
    exact Rat.le_trans h0 heq1
  have h3_nn : (0 : Rat) ≤ (3 : Rat) := rat_natCast_le (Nat.zero_le 3)
  have hmul := Rat.mul_le_mul_of_nonneg_right h1 h3_nn
  have h23_3 : ((2 : Rat) / 3) * 3 = 2 :=
    rat_div_mul_cancel (rat_ne_zero_of_pos (rat_natCast_pos (by omega : 0 < 3)))
  rw [Rat.mul_assoc, h23_3] at hmul
  have hnat : k * 2 ≤ 2 * r * 3 := by
    have hcast : ((k * 2 : Nat) : Rat) ≤ ((2 * r * 3 : Nat) : Rat) := by
      simpa [Rat.natCast_mul] using hmul
    exact_mod_cast hcast
  omega

/-- Pure `Rat` inequality `2 - 2q/D ≤ 2D / (D + q)` for `0 < D`. -/
private theorem rat_two_sub_le_div {D q : Nat} (hD : 0 < D) :
    (2 : Rat) - (2 * (q : Rat)) / (D : Rat) ≤ (2 * (D : Rat)) / ((D + q : Nat) : Rat) := by
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD
  have hDq_pos : (0 : Rat) < ((D + q : Nat) : Rat) := rat_natCast_pos (by omega)
  have hprod_pos : (0 : Rat) < (D : Rat) * ((D + q : Nat) : Rat) := Rat.mul_pos hD_pos hDq_pos
  have hD_ne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_pos
  have hDq_ne : ((D + q : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hDq_pos
  apply rat_le_of_mul_le_mul_right hprod_pos
  have hlhs : ((2 : Rat) - (2 * (q : Rat)) / (D : Rat)) * ((D : Rat) * ((D + q : Nat) : Rat)) =
      2 * (D : Rat) * (D : Rat) - 2 * (q : Rat) * (q : Rat) := by
    rw [rat_sub_mul, ← Rat.mul_assoc ((2 * (q : Rat)) / (D : Rat)) (D : Rat),
        rat_div_mul_cancel hD_ne, Rat.natCast_add,
        ← Rat.mul_assoc 2 (D : Rat) ((D : Rat) + (q : Rat)),
        Rat.mul_add (2 * (D : Rat)) (D : Rat) (q : Rat),
        Rat.mul_add (2 * (q : Rat)) (D : Rat) (q : Rat),
        Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.add_assoc (2 * (D : Rat) * (D : Rat)),
        ← Rat.add_assoc (2 * (D : Rat) * (q : Rat)) (-(2 * (q : Rat) * (D : Rat)))]
    have hcomm : 2 * (q : Rat) * (D : Rat) = 2 * (D : Rat) * (q : Rat) :=
      rat_mul_right_comm 2 (q : Rat) (D : Rat)
    rw [hcomm, Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
  have hrhs : (2 * (D : Rat)) / ((D + q : Nat) : Rat) * ((D : Rat) * ((D + q : Nat) : Rat)) =
      2 * (D : Rat) * (D : Rat) := by
    rw [Rat.mul_comm (D : Rat) ((D + q : Nat) : Rat), ← Rat.mul_assoc,
        rat_div_mul_cancel hDq_ne]
  rw [hlhs, hrhs]
  have hqq_nn : (0 : Rat) ≤ 2 * (q : Rat) * (q : Rat) :=
    Rat.mul_nonneg
      (Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 2)) (rat_natCast_le (Nat.zero_le q)))
      (rat_natCast_le (Nat.zero_le q))
  have h1 := rat_sub_le_sub_left hqq_nn (2 * (D : Rat) * (D : Rat))
  rwa [rat_sub_zero] at h1

/-- Subcase 6b(i): witness `Iw < q` gives `b < r` and `dedLen = 0`. -/
private theorem prefixCut_case_lt_q {D r k q b : Nat} {d : Fin k → Nat}
    (hr : 0 < r) (hDr : 4 * r ≤ D) (hrk : r < k) (hb_le : b ≤ k)
    (hd_sorted : ∀ i j : Fin k, i.val ≤ j.val → d i ≤ d j)
    (hd_gt_D : ∀ i : Fin k, D < d i)
    (hsuf : ∀ i : Fin (k - b), max (i.val + 1) q ≤ min D (d ⟨b + i.val, by omega⟩ - D))
    (hpref_lt : ∀ i : Fin k, i.val < b → d i < D + q)
    (heq1 : finSum (fun i : Fin k => max ((2 * (D : Rat)) / (d i : Rat)) ((2 : Rat) / 3)) +
      (q : Rat) / 2 ≤ 2 * (r : Rat)) :
    ∃ I : ReducedInput, I.D = D ∧ I.r = r ∧ I.b = b ∧ I.t = k - r ∧ I.q = q ∧
      ∀ (i : Fin (I.a + I.t)) (h : b + i.val < k), I.dVal i = d ⟨b + i.val, h⟩ := by
  have hD_pos : 0 < D := by omega
  have h2D_pos : (0 : Rat) < 2 * (D : Rat) :=
    Rat.mul_pos (rat_natCast_pos (by omega : 0 < 2)) (rat_natCast_pos hD_pos)
  have hD_pos_r : (0 : Rat) < (D : Rat) := rat_natCast_pos hD_pos
  have hD_ne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_pos_r
  have hbase_gt : ∀ i : Fin k, i.val < b →
      (2 : Rat) - (2 * (q : Rat)) / (D : Rat) <
        max ((2 * (D : Rat)) / (d i : Rat)) ((2 : Rat) / 3) := by
    intro i hi
    have h1 := rat_two_sub_le_div (q := q) hD_pos
    have h2 : (2 * (D : Rat)) / ((D + q : Nat) : Rat) < (2 * (D : Rat)) / (d i : Rat) :=
      rat_div_lt_div_of_lt_right h2D_pos
        (rat_natCast_pos (by have := hd_gt_D i; omega))
        (rat_natCast_lt (hpref_lt i hi))
    exact rat_lt_of_lt_of_le (rat_lt_of_le_of_lt h1 h2) (ReducedInput.rat_le_max_left _ _)
  -- Prove `b < r`
  have hbr : b < r := by
    apply Classical.byContradiction
    intro hrb
    have hr_le_b : r ≤ b := by omega
    have hr_le_k : r ≤ k := by omega
    rw [finSum_split hr_le_k] at heq1
    have hfirst : (r : Rat) * ((2 : Rat) - (2 * (q : Rat)) / (D : Rat)) <
        finSum (fun i : Fin r =>
          max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) := by
      rw [← finSum_const]
      exact finSum_lt_of_lt hr (fun i => hbase_gt ⟨i.val, by omega⟩ (by dsimp only; omega))
    have htail_nn : (0 : Rat) ≤ finSum (fun i : Fin (k - r) =>
        max ((2 * (D : Rat)) / (d ⟨r + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) :=
      finSum_nonneg (fun i => Rat.le_trans
        (rat_div_nonneg (rat_natCast_le (Nat.zero_le 2)) (rat_natCast_pos (by omega : 0 < 3)))
        (ReducedInput.rat_le_max_right _ _))
    have hsum_lt : (r : Rat) * ((2 : Rat) - (2 * (q : Rat)) / (D : Rat)) + (q : Rat) / 2 <
        2 * (r : Rat) := by
      have h1 := rat_add_lt_add_of_lt_of_le hfirst htail_nn
      rw [Rat.add_zero] at h1
      have h2 := rat_add_lt_add_of_lt_of_le h1 (Rat.le_refl (a := (q : Rat) / 2))
      exact rat_lt_of_lt_of_le h2 heq1
    -- Multiply by `2 * D > 0`
    have hmul := Rat.mul_lt_mul_of_pos_right hsum_lt h2D_pos
    rw [Rat.add_mul, rat_mul_sub, rat_sub_mul] at hmul
    have h2_ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos (by omega : 0 < 2))
    have h22 : (2 : Rat) * 2 = 4 := by
      change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
      rw [← Rat.natCast_mul]
    have ht1 : (r : Rat) * 2 * (2 * (D : Rat)) = 2 * (r : Rat) * (2 * (D : Rat)) := by
      rw [Rat.mul_comm (r : Rat) 2]
    have ht2 : (r : Rat) * ((2 * (q : Rat)) / (D : Rat)) * (2 * (D : Rat)) =
        ((4 * r * q : Nat) : Rat) := by
      rw [Rat.mul_assoc (r : Rat), Rat.mul_comm 2 (D : Rat),
          ← Rat.mul_assoc ((2 * (q : Rat)) / (D : Rat)) (D : Rat) 2,
          rat_div_mul_cancel hD_ne,
          ← Rat.mul_assoc (r : Rat) (2 * (q : Rat)) 2,
          Rat.mul_comm (r : Rat) (2 * (q : Rat)),
          rat_mul_right_comm (2 * (q : Rat)) (r : Rat) 2,
          rat_mul_right_comm 2 (q : Rat) 2, h22,
          rat_mul_right_comm 4 (q : Rat) (r : Rat)]
      simp only [Rat.natCast_mul]; rfl
    have ht3 : (q : Rat) / 2 * (2 * (D : Rat)) = ((q * D : Nat) : Rat) := by
      rw [← Rat.mul_assoc, rat_div_mul_cancel h2_ne, Rat.natCast_mul]
    rw [ht1, ht2, ht3] at hmul
    have hlt_nat : q * D < 4 * r * q := by
      have hsub_lt : ((q * D : Nat) : Rat) < ((4 * r * q : Nat) : Rat) := by
        have hstep := (Rat.add_lt_add_right (c := ((4 * r * q : Nat) : Rat))).mpr hmul
        have hcan : 2 * (r : Rat) * (2 * (D : Rat)) - ((4 * r * q : Nat) : Rat) +
            ((q * D : Nat) : Rat) + ((4 * r * q : Nat) : Rat) =
            2 * (r : Rat) * (2 * (D : Rat)) + ((q * D : Nat) : Rat) := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc (2 * (r : Rat) * (2 * (D : Rat))),
              Rat.add_assoc (2 * (r : Rat) * (2 * (D : Rat))),
              Rat.add_comm (-((4 * r * q : Nat) : Rat)) ((q * D : Nat) : Rat),
              Rat.add_assoc ((q * D : Nat) : Rat),
              Rat.neg_add_cancel, Rat.add_zero]
        rw [hcan] at hstep
        exact (Rat.add_lt_add_left (c := 2 * (r : Rat) * (2 * (D : Rat)))).mp hstep
      exact_mod_cast hsub_lt
    have hle_nat : 4 * r * q ≤ q * D := by
      rw [Nat.mul_comm q D]
      exact Nat.mul_le_mul_right q hDr
    omega
  -- Now construct `ReducedInput` with `a := r - b`, `dedLen := 0`
  let a := r - b
  have ha_pos : 0 < a := by omega
  have hab : a + b = r := by omega
  have hat_eq : a + (k - r) = k - b := by omega
  have hbudget :
      finSum (fun i : Fin (a + (k - r)) =>
        let base := max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)
        if i.val < 0 then base - (2 * (b : Rat)) / ((D + 0 : Nat) : Rat) else base)
      + ((1 : Rat) / 2 - (2 * (b : Rat)) / (D : Rat)) * (q : Rat) ≤ 2 * (a : Rat) := by
    have hsimpl :
        finSum (fun i : Fin (a + (k - r)) =>
          let base := max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)
          if i.val < 0 then base - (2 * (b : Rat)) / ((D + 0 : Nat) : Rat) else base) =
        finSum (fun i : Fin (k - b) =>
          max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) :=
      finSum_congr_len hat_eq (fun i => by simp)
    rw [hsimpl]
    rw [finSum_split hb_le] at heq1
    have hfirst_b : (b : Rat) * ((2 : Rat) - (2 * (q : Rat)) / (D : Rat)) ≤
        finSum (fun i : Fin b =>
          max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) := by
      rw [← finSum_const]
      exact finSum_le (fun i => Rat.le_of_lt (hbase_gt ⟨i.val, by omega⟩ i.isLt))
    have hcomb := Rat.le_trans
      ((Rat.add_le_add_right (c := (q : Rat) / 2)).mpr
        ((Rat.add_le_add_right (c := finSum (fun i : Fin (k - b) =>
          max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)))).mpr hfirst_b))
      heq1
    have h2r : 2 * (r : Rat) = 2 * (b : Rat) + 2 * (a : Rat) := by
      rw [← Rat.mul_add, ← Rat.natCast_add, Nat.add_comm b a, hab]
    have hlhs_eq : (b : Rat) * ((2 : Rat) - (2 * (q : Rat)) / (D : Rat)) +
        finSum (fun i : Fin (k - b) =>
          max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) + (q : Rat) / 2 =
        2 * (b : Rat) +
        (finSum (fun i : Fin (k - b) =>
          max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) +
          ((1 : Rat) / 2 - (2 * (b : Rat)) / (D : Rat)) * (q : Rat)) := by
      rw [rat_mul_sub, Rat.mul_comm (b : Rat) 2, rat_sub_mul,
          Rat.div_def (q : Rat) 2, Rat.div_def 1 2, Rat.one_mul, Rat.mul_comm (q : Rat) (2 : Rat)⁻¹]
      have hterm_eq : (b : Rat) * ((2 * (q : Rat)) / (D : Rat)) =
          (2 * (b : Rat)) / (D : Rat) * (q : Rat) := by
        rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (b : Rat) (2 * (q : Rat)),
            rat_mul_right_comm 2 (q : Rat) (b : Rat),
            rat_mul_right_comm (2 * (b : Rat)) (q : Rat) (D : Rat)⁻¹]
      rw [hterm_eq, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc (2 * (b : Rat)),
          Rat.add_assoc (2 * (b : Rat)),
          Rat.add_comm (-((2 * (b : Rat)) / (D : Rat) * (q : Rat))),
          Rat.add_assoc (finSum _),
          Rat.add_comm (-((2 * (b : Rat)) / (D : Rat) * (q : Rat)))]
    rw [hlhs_eq, h2r] at hcomb
    exact (Rat.add_le_add_left (c := 2 * (b : Rat))).mp hcomb
  refine ⟨{
    D := D
    r := r
    b := b
    a := a
    t := k - r
    q := q
    dedLen := 0
    hr := hr
    hDr := hDr
    ha_pos := ha_pos
    hab := hab
    ht_pos := by omega
    dVal := fun i => d ⟨b + i.val, by omega⟩
    hd_sorted := fun i j hij => hd_sorted ⟨b + i.val, by omega⟩ ⟨b + j.val, by omega⟩ (by dsimp only; omega)
    hd_gt_D := fun i => hd_gt_D ⟨b + i.val, by omega⟩
    hs_suffix := fun i => hsuf ⟨i.val, by omega⟩
    hded_le := Nat.zero_le _
    hded_bound := Nat.zero_le _
    hded_d := fun _ hi => absurd hi (Nat.not_lt_zero _)
    hbudget := hbudget
  }, rfl, rfl, rfl, rfl, rfl, fun i h => rfl⟩

/-- Subcase 6b(ii): witness `q ≤ Iw` gives `0 < Iw`, `b < r`, `3 * Iw ≤ 4 * (r - b)`,
and `dedLen = Iw`. -/
private theorem prefixCut_case_ge_q {D r k q b Iw : Nat} {d : Fin k → Nat}
    (hr : 0 < r) (hDr : 4 * r ≤ D) (hrk : r < k) (hb_le : b ≤ k)
    (hIw_pos : 0 < Iw) (hIw_le : Iw ≤ k - b)
    (hd_sorted : ∀ i j : Fin k, i.val ≤ j.val → d i ≤ d j)
    (hd_gt_D : ∀ i : Fin k, D < d i)
    (hsuf : ∀ i : Fin (k - b), max (i.val + 1) q ≤ min D (d ⟨b + i.val, by omega⟩ - D))
    (hpref_le : ∀ i : Fin k, i.val < b + Iw → d i ≤ D + Iw)
    (heq1 : finSum (fun i : Fin k => max ((2 * (D : Rat)) / (d i : Rat)) ((2 : Rat) / 3)) +
      (q : Rat) / 2 ≤ 2 * (r : Rat)) :
    ∃ I : ReducedInput, I.D = D ∧ I.r = r ∧ I.b = b ∧ I.t = k - r ∧ I.q = q ∧
      ∀ (i : Fin (I.a + I.t)) (h : b + i.val < k), I.dVal i = d ⟨b + i.val, h⟩ := by
  have hD_pos : 0 < D := by omega
  have hD_pos_r : (0 : Rat) < (D : Rat) := rat_natCast_pos hD_pos
  have hDIw_pos : (0 : Rat) < ((D + Iw : Nat) : Rat) := rat_natCast_pos (by omega)
  have hDIw_ne : ((D + Iw : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hDIw_pos
  have h2D_nn : (0 : Rat) ≤ 2 * (D : Rat) :=
    Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 2)) (Rat.le_of_lt hD_pos_r)
  have hbase_ge : ∀ i : Fin k, i.val < b + Iw →
      (2 * (D : Rat)) / ((D + Iw : Nat) : Rat) ≤
        max ((2 * (D : Rat)) / (d i : Rat)) ((2 : Rat) / 3) := by
    intro i hi
    have h1 := rat_div_le_div_of_le_right h2D_nn
      (rat_natCast_pos (by have := hd_gt_D i; omega)) (rat_natCast_le (hpref_le i hi))
    exact Rat.le_trans h1 (ReducedInput.rat_le_max_left _ _)
  -- Derive `(b + Iw) * D ≤ r * (D + Iw)`
  have hbIw_le_k : b + Iw ≤ k := by omega
  have hnat_key : (b + Iw) * D ≤ r * (D + Iw) := by
    have hlow : ((b + Iw : Nat) : Rat) * ((2 * (D : Rat)) / ((D + Iw : Nat) : Rat)) ≤
        finSum (fun i : Fin (b + Iw) =>
          max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) := by
      rw [← finSum_const]
      exact finSum_le (fun i => hbase_ge ⟨i.val, by omega⟩ i.isLt)
    have hsplit_eq1 := heq1
    rw [finSum_split hbIw_le_k] at hsplit_eq1
    have htail_nn : (0 : Rat) ≤ finSum (fun i : Fin (k - (b + Iw)) =>
        max ((2 * (D : Rat)) / (d ⟨b + Iw + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) :=
      finSum_nonneg (fun i => Rat.le_trans
        (rat_div_nonneg (rat_natCast_le (Nat.zero_le 2)) (rat_natCast_pos (by omega : 0 < 3)))
        (ReducedInput.rat_le_max_right _ _))
    have hq_nn : (0 : Rat) ≤ (q : Rat) / 2 :=
      rat_div_nonneg (rat_natCast_le (Nat.zero_le q)) (rat_natCast_pos (by omega : 0 < 2))
    have hle2r : ((b + Iw : Nat) : Rat) * ((2 * (D : Rat)) / ((D + Iw : Nat) : Rat)) ≤
        2 * (r : Rat) := by
      have h1 := rat_add_le_add hlow htail_nn
      rw [Rat.add_zero] at h1
      have h2 := rat_add_le_add h1 hq_nn
      rw [Rat.add_zero] at h2
      exact Rat.le_trans h2 hsplit_eq1
    have hmul := Rat.mul_le_mul_of_nonneg_right hle2r (Rat.le_of_lt hDIw_pos)
    rw [Rat.mul_assoc, rat_div_mul_cancel hDIw_ne] at hmul
    have h2nat : (b + Iw) * (2 * D) ≤ 2 * r * (D + Iw) := by
      have hcast : (((b + Iw) * (2 * D) : Nat) : Rat) ≤ ((2 * r * (D + Iw) : Nat) : Rat) := by
        simpa [Rat.natCast_mul] using hmul
      exact_mod_cast hcast
    have h2 : 2 * ((b + Iw) * D) ≤ 2 * (r * (D + Iw)) := by
      have hl : 2 * ((b + Iw) * D) = (b + Iw) * (2 * D) := by
        rw [Nat.mul_comm (b + Iw) (2 * D), Nat.mul_assoc 2 D (b + Iw), Nat.mul_comm D (b + Iw)]
      have hr' : 2 * (r * (D + Iw)) = 2 * r * (D + Iw) := (Nat.mul_assoc 2 r _).symm
      rw [hl, hr']; exact h2nat
    exact Nat.le_of_mul_le_mul_left h2 (by omega : 0 < 2)
  -- Deduce `b < r`
  have hbr : b < r := by
    apply Classical.byContradiction
    intro hrb
    have hr_le_b : r ≤ b := by omega
    have h1 : r * D + Iw * D ≤ (b + Iw) * D := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right D hr_le_b) (Iw * D)
    have h2 : r * D + Iw * D ≤ r * D + r * Iw := by
      rw [← Nat.mul_add]; exact Nat.le_trans h1 hnat_key
    have h3 : Iw * D ≤ Iw * r := by rw [Nat.mul_comm Iw r]; omega
    have hDr_le := Nat.le_of_mul_le_mul_left h3 hIw_pos
    omega
  let a := r - b
  have ha_pos : 0 < a := by omega
  have hab : a + b = r := by omega
  have hat_eq : a + (k - r) = k - b := by omega
  -- Deduce `3 * Iw ≤ 4 * a`
  have hded_bound : 3 * Iw ≤ 4 * a := by
    have h1 : b * D + Iw * D ≤ a * D + b * D + r * Iw := by
      have hl : b * D + Iw * D = (b + Iw) * D := (Nat.add_mul b Iw D).symm
      have hr' : a * D + b * D + r * Iw = r * (D + Iw) := by
        rw [← Nat.add_mul a b D, hab, ← Nat.mul_add]
      rw [hl, hr']; exact hnat_key
    have h2 : Iw * D ≤ a * D + r * Iw := by omega
    have h3 : 4 * (Iw * D) ≤ 4 * (a * D + r * Iw) := Nat.mul_le_mul_left 4 h2
    have h4 : 4 * (r * Iw) ≤ D * Iw := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right Iw hDr
    rw [Nat.mul_add] at h3
    have h5 : 4 * (Iw * D) ≤ 4 * (a * D) + Iw * D := by
      rw [Nat.mul_comm D Iw] at h4; omega
    have h6 : (3 * Iw) * D ≤ (4 * a) * D := by
      have ha1 : 4 * (Iw * D) = (4 * Iw) * D := (Nat.mul_assoc 4 Iw D).symm
      have ha2 : 4 * (a * D) = (4 * a) * D := (Nat.mul_assoc 4 a D).symm
      have ha3 : (3 * Iw) * D + Iw * D = (4 * Iw) * D := by
        rw [← Nat.add_mul]
        have h31 : 3 * Iw + Iw = 4 * Iw := by omega
        rw [h31]
      omega
    exact Nat.le_of_mul_le_mul_right h6 hD_pos
  -- Prove eq. (2) budget
  have hbudget :
      finSum (fun i : Fin (a + (k - r)) =>
        let base := max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)
        if i.val < Iw then base - (2 * (b : Rat)) / ((D + Iw : Nat) : Rat) else base)
      + ((1 : Rat) / 2 - (2 * (b : Rat)) / (D : Rat)) * (q : Rat) ≤ 2 * (a : Rat) := by
    let fbase : Fin (a + (k - r)) → Rat := fun i =>
      max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)
    let ded : Rat := (2 * (b : Rat)) / ((D + Iw : Nat) : Rat)
    have hded_sum :
        finSum (fun i : Fin (a + (k - r)) =>
          if i.val < Iw then fbase i - ded else fbase i) =
        finSum fbase - (Iw : Rat) * ded := by
      have hIw_le_at : Iw ≤ a + (k - r) := by omega
      rw [finSum_split hIw_le_at, finSum_split hIw_le_at fbase]
      have hleft : finSum (fun i : Fin Iw =>
          if i.val < Iw then fbase ⟨i.val, by omega⟩ - ded else fbase ⟨i.val, by omega⟩) =
          finSum (fun i : Fin Iw => fbase ⟨i.val, by omega⟩) - (Iw : Rat) * ded := by
        have h1 : finSum (fun i : Fin Iw =>
            if i.val < Iw then fbase ⟨i.val, by omega⟩ - ded else fbase ⟨i.val, by omega⟩) =
            finSum (fun i : Fin Iw => fbase ⟨i.val, by omega⟩ + (-ded)) := by
          congr 1; funext i; rw [ite_eq_left i.isLt, Rat.sub_eq_add_neg]
        rw [h1, finSum_add, finSum_const, Rat.mul_neg, ← Rat.sub_eq_add_neg]
      have hright : finSum (fun i : Fin (a + (k - r) - Iw) =>
          if Iw + i.val < Iw then fbase ⟨Iw + i.val, by omega⟩ - ded
          else fbase ⟨Iw + i.val, by omega⟩) =
          finSum (fun i : Fin (a + (k - r) - Iw) => fbase ⟨Iw + i.val, by omega⟩) := by
        congr 1; funext i; rw [ite_eq_right (by omega : ¬ (Iw + i.val < Iw))]
      rw [hleft, hright, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, Rat.add_comm (-((Iw : Rat) * ded)), ← Rat.add_assoc]
    change finSum (fun i : Fin (a + (k - r)) =>
        if i.val < Iw then fbase i - ded else fbase i) +
      ((1 : Rat) / 2 - (2 * (b : Rat)) / (D : Rat)) * (q : Rat) ≤ 2 * (a : Rat)
    rw [hded_sum]
    have hbq_le : ((1 : Rat) / 2 - (2 * (b : Rat)) / (D : Rat)) * (q : Rat) ≤ (q : Rat) / 2 := by
      have hsub_le : (1 : Rat) / 2 - (2 * (b : Rat)) / (D : Rat) ≤ (1 : Rat) / 2 := by
        have hnn : (0 : Rat) ≤ (2 * (b : Rat)) / (D : Rat) :=
          rat_div_nonneg
            (Rat.mul_nonneg (rat_natCast_le (Nat.zero_le 2)) (rat_natCast_le (Nat.zero_le b)))
            hD_pos_r
        have h1 := rat_sub_le_sub_left hnn ((1 : Rat) / 2)
        rwa [rat_sub_zero] at h1
      have hm := Rat.mul_le_mul_of_nonneg_right hsub_le (rat_natCast_le (Nat.zero_le q))
      have hq2 : (1 : Rat) / 2 * (q : Rat) = (q : Rat) / 2 := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
      rwa [hq2] at hm
    have hstep1 := (Rat.add_le_add_left (c := finSum fbase - (Iw : Rat) * ded)).mpr hbq_le
    -- Compare `2 * b` with `b * (2D / (D + Iw)) + Iw * (2b / (D + Iw))`
    have hident : (b : Rat) * ((2 * (D : Rat)) / ((D + Iw : Nat) : Rat)) + (Iw : Rat) * ded =
        2 * (b : Rat) := by
      dsimp only [ded]
      rw [rat_mul_div_assoc, rat_mul_div_assoc, ← rat_add_div,
          ← Rat.mul_assoc (b : Rat) 2 (D : Rat), Rat.mul_comm (b : Rat) 2,
          ← Rat.mul_assoc (Iw : Rat) 2 (b : Rat), Rat.mul_comm (Iw : Rat) 2,
          rat_mul_right_comm 2 (Iw : Rat) (b : Rat),
          ← Rat.mul_add (2 * (b : Rat)) (D : Rat) (Iw : Rat),
          ← Rat.natCast_add, rat_mul_div_cancel_right hDIw_ne]
    rw [finSum_split hb_le] at heq1
    have hfirst_b : (b : Rat) * ((2 * (D : Rat)) / ((D + Iw : Nat) : Rat)) ≤
        finSum (fun i : Fin b =>
          max ((2 * (D : Rat)) / (d ⟨i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) := by
      rw [← finSum_const]
      exact finSum_le (fun i => hbase_ge ⟨i.val, by omega⟩ (by dsimp only; omega))
    have hfbase_eq : finSum fbase = finSum (fun i : Fin (k - b) =>
        max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)) :=
      finSum_congr_len hat_eq (fun _ => rfl)
    have hstep2 : finSum fbase - (Iw : Rat) * ded + (q : Rat) / 2 ≤ 2 * (a : Rat) := by
      have h2r : 2 * (r : Rat) = 2 * (b : Rat) + 2 * (a : Rat) := by
        rw [← Rat.mul_add, ← Rat.natCast_add, Nat.add_comm b a, hab]
      have hcomb := Rat.le_trans
        ((Rat.add_le_add_right (c := (q : Rat) / 2)).mpr
          ((Rat.add_le_add_right (c := finSum (fun i : Fin (k - b) =>
            max ((2 * (D : Rat)) / (d ⟨b + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)))).mpr hfirst_b))
        heq1
      rw [← hfbase_eq, h2r] at hcomb
      have hadd_Iw := (Rat.add_le_add_left (c := (Iw : Rat) * ded)).mpr hcomb
      have hl : (Iw : Rat) * ded +
          ((b : Rat) * ((2 * (D : Rat)) / ((D + Iw : Nat) : Rat)) + finSum fbase + (q : Rat) / 2) =
          2 * (b : Rat) + (finSum fbase + (q : Rat) / 2) := by
        rw [← Rat.add_assoc ((Iw : Rat) * ded), ← Rat.add_assoc ((Iw : Rat) * ded),
            Rat.add_comm ((Iw : Rat) * ded), hident, Rat.add_assoc]
      have hr' : (Iw : Rat) * ded + (2 * (b : Rat) + 2 * (a : Rat)) =
          2 * (b : Rat) + ((Iw : Rat) * ded + 2 * (a : Rat)) := by
        rw [← Rat.add_assoc, Rat.add_comm ((Iw : Rat) * ded) (2 * (b : Rat)), Rat.add_assoc]
      rw [hl, hr'] at hadd_Iw
      have hcancel := (Rat.add_le_add_left (c := 2 * (b : Rat))).mp hadd_Iw
      have hsub := rat_sub_le_sub_right hcancel ((Iw : Rat) * ded)
      have hl2 : finSum fbase + (q : Rat) / 2 - (Iw : Rat) * ded =
          finSum fbase - (Iw : Rat) * ded + (q : Rat) / 2 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
            Rat.add_comm ((q : Rat) / 2), ← Rat.add_assoc]
      have hr2 : (Iw : Rat) * ded + 2 * (a : Rat) - (Iw : Rat) * ded = 2 * (a : Rat) := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm ((Iw : Rat) * ded), Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero]
      rwa [hl2, hr2] at hsub
    exact Rat.le_trans hstep1 hstep2
  refine ⟨{
    D := D
    r := r
    b := b
    a := a
    t := k - r
    q := q
    dedLen := Iw
    hr := hr
    hDr := hDr
    ha_pos := ha_pos
    hab := hab
    ht_pos := by omega
    dVal := fun i => d ⟨b + i.val, by omega⟩
    hd_sorted := fun i j hij => hd_sorted ⟨b + i.val, by omega⟩ ⟨b + j.val, by omega⟩ (by dsimp only; omega)
    hd_gt_D := fun i => hd_gt_D ⟨b + i.val, by omega⟩
    hs_suffix := fun i => hsuf ⟨i.val, by omega⟩
    hded_le := by omega
    hded_bound := hded_bound
    hded_d := fun i hi => hpref_le ⟨b + i.val, by omega⟩ (by dsimp only; omega)
    hbudget := hbudget
  }, rfl, rfl, rfl, rfl, rfl, fun i h => rfl⟩

/-- Construct `ReducedInput` from the first-cut data `(k, q, d)` satisfying eq. (1). -/
private theorem buildReducedInput {D r k q : Nat} {d : Fin k → Nat}
    (hr : 0 < r) (hDr : 4 * r ≤ D) (hrk : r < k) (hqD : q < D)
    (hd_sorted : ∀ i j : Fin k, i.val ≤ j.val → d i ≤ d j)
    (hd_gt_D : ∀ i : Fin k, D < d i)
    (heq1 : finSum (fun i : Fin k => max ((2 * (D : Rat)) / (d i : Rat)) ((2 : Rat) / 3)) +
      (q : Rat) / 2 ≤ 2 * (r : Rat)) :
    ∃ I : ReducedInput, I.D = D ∧ I.r = r ∧ I.b ≤ k ∧ I.t = k - r ∧ I.q = q ∧
      ∀ (i : Fin (I.a + I.t)) (h : I.b + i.val < k), I.dVal i = d ⟨I.b + i.val, h⟩ := by
  have hD_pos : 0 < D := by omega
  have hk_le_3r : k ≤ 3 * r := eq1_k_le_3r heq1
  let Good : Nat → Prop := fun b =>
    b ≤ k ∧ ∀ i : Fin (k - b), max (i.val + 1) q ≤ min D (d ⟨b + i.val, by omega⟩ - D)
  have hGood_k : Good k := ⟨Nat.le_refl k, fun i => by omega⟩
  rcases exists_min_nat hGood_k with ⟨b, hb_le, ⟨_, hsuf⟩, hb_min⟩
  by_cases hb0 : b = 0
  · -- Subcase 6a: `b = 0`
    subst hb0
    have hbudget :
        finSum (fun i : Fin (r + (k - r)) =>
          let base := max ((2 * (D : Rat)) / (d ⟨0 + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)
          if i.val < 0 then base - (2 * ((0 : Nat) : Rat)) / ((D + 0 : Nat) : Rat) else base)
        + ((1 : Rat) / 2 - (2 * ((0 : Nat) : Rat)) / (D : Rat)) * (q : Rat) ≤ 2 * (r : Rat) := by
      have h1 : finSum (fun i : Fin (r + (k - r)) =>
          let base := max ((2 * (D : Rat)) / (d ⟨0 + i.val, by omega⟩ : Rat)) ((2 : Rat) / 3)
          if i.val < 0 then base - (2 * ((0 : Nat) : Rat)) / ((D + 0 : Nat) : Rat) else base) =
          finSum (fun i : Fin k => max ((2 * (D : Rat)) / (d i : Rat)) ((2 : Rat) / 3)) :=
        finSum_congr_len (by omega) (fun i => by
          have h0 : ¬ (i.val < 0) := Nat.not_lt_zero _
          simp only [h0, ↓reduceIte, Nat.zero_add])
      have h2 : ((1 : Rat) / 2 - (2 * ((0 : Nat) : Rat)) / (D : Rat)) * (q : Rat) = (q : Rat) / 2 := by
        have hzero : (2 * ((0 : Nat) : Rat)) / (D : Rat) = 0 := by
          change (2 * (0 : Rat)) / (D : Rat) = 0
          rw [Rat.mul_zero, Rat.div_def, Rat.zero_mul]
        rw [hzero, rat_sub_zero, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
      rw [h1, h2]
      exact heq1
    refine ⟨{
      D := D
      r := r
      b := 0
      a := r
      t := k - r
      q := q
      dedLen := 0
      hr := hr
      hDr := hDr
      ha_pos := hr
      hab := Nat.add_zero r
      ht_pos := by omega
      dVal := fun i => d ⟨0 + i.val, by omega⟩
      hd_sorted := fun i j hij => hd_sorted ⟨0 + i.val, by omega⟩ ⟨0 + j.val, by omega⟩ (by dsimp only; omega)
      hd_gt_D := fun i => hd_gt_D ⟨0 + i.val, by omega⟩
      hs_suffix := fun i => hsuf ⟨i.val, by omega⟩
      hded_le := Nat.zero_le _
      hded_bound := Nat.zero_le _
      hded_d := fun _ hi => absurd hi (Nat.not_lt_zero _)
      hbudget := hbudget
    }, rfl, rfl, Nat.zero_le k, rfl, rfl, fun i h => rfl⟩
  · -- Subcase 6b: `0 < b`
    have hb_pos : 0 < b := by omega
    have hnot : ¬ Good (b - 1) := hb_min (b - 1) (by omega)
    have hex_w : ∃ j : Fin (k - (b - 1)),
        min D (d ⟨(b - 1) + j.val, by omega⟩ - D) < max (j.val + 1) q := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      refine ⟨by omega, fun j => ?_⟩
      apply Classical.byContradiction
      intro hlt
      exact hno ⟨j, by omega⟩
    rcases hex_w with ⟨jw, hjw⟩
    let Iw := jw.val
    have hIw_le : Iw ≤ k - b := by omega
    have hs_le : min D (d ⟨b - 1 + Iw, by omega⟩ - D) ≤ max Iw (q - 1) := by
      change min D (d ⟨b - 1 + Iw, by omega⟩ - D) < max (Iw + 1) q at hjw
      omega
    have hmax_lt_D : max Iw (q - 1) < D := by omega
    have hd_w_le : d ⟨b - 1 + Iw, by omega⟩ ≤ D + max Iw (q - 1) := by
      have := hd_gt_D ⟨b - 1 + Iw, by omega⟩; omega
    by_cases hIw_lt_q : Iw < q
    · have hpref_lt : ∀ i : Fin k, i.val < b → d i < D + q := by
        intro i hi
        have hle := hd_sorted i ⟨b - 1 + Iw, by omega⟩ (by dsimp only; omega)
        omega
      rcases prefixCut_case_lt_q hr hDr hrk hb_le hd_sorted hd_gt_D hsuf hpref_lt heq1 with
        ⟨I, hD_eq, hr_eq, hb_eq, ht_eq, hq_eq, hd_eq⟩
      exact ⟨I, hD_eq, hr_eq, hb_eq ▸ hb_le, ht_eq, hq_eq, fun i h => by
        rw [hd_eq i (hb_eq ▸ h)]; congr 1; apply Fin.ext; dsimp only; rw [hb_eq]⟩
    · have hIw_pos : 0 < Iw := by
        have := hd_gt_D ⟨b - 1 + Iw, by omega⟩; omega
      have hpref_le : ∀ i : Fin k, i.val < b + Iw → d i ≤ D + Iw := by
        intro i hi
        have hle := hd_sorted i ⟨b - 1 + Iw, by omega⟩ (by dsimp only; omega)
        omega
      rcases prefixCut_case_ge_q hr hDr hrk hb_le hIw_pos hIw_le hd_sorted hd_gt_D hsuf hpref_le heq1 with
        ⟨I, hD_eq, hr_eq, hb_eq, ht_eq, hq_eq, hd_eq⟩
      exact ⟨I, hD_eq, hr_eq, hb_eq ▸ hb_le, ht_eq, hq_eq, fun i h => by
        rw [hd_eq i (hb_eq ▸ h)]; congr 1; apply Fin.ext; dsimp only; rw [hb_eq]⟩

/-! ## Section 5: Calendar embedding and main theorem -/

private theorem mixedFeasible_of_reducedCalendar
    {D r uBad N k : Nat} {excs : List Nat}
    (hrD : r ≤ D) (hN_le : N ≤ excs.length) (hk_le : k ≤ N) (hrk : r < k)
    (hgtD : ∀ d ∈ excs, D < d)
    (h5T : 5 * (uBad + 1) ≤ 18 * D)
    (hlate : ∀ j : Fin (N - k), 3 * D + (j.val + 1) ≤ excs[k + j.val]'(by omega))
    (hdrop : ∀ i : Fin excs.length, N ≤ i.val → uBad < excs[i])
    (I : ReducedInput) (C : ReducedCalendar I)
    (hD_eq : I.D = D) (hr_eq : I.r = r) (hb_le : I.b ≤ k) (ht_eq : I.t = k - r) (hq_eq : I.q = N - k)
    (hd_eq : ∀ (i : Fin (I.a + I.t)) (h : I.b + i.val < k),
      I.dVal i = excs[I.b + i.val]'(by omega)) :
    MixedFeasible (List.replicate (D - r) D ++ excs)
      (quotaAt (List.replicate (D - r) D ++ excs) uBad) := by
  let ds := List.replicate (D - r) D ++ excs
  change MixedFeasible ds (quotaAt ds uBad)
  have hlen_ds : ds.length = (D - r) + excs.length := by
    simp [ds]
  have hab : I.a + I.b = r := by rw [← hr_eq]; exact I.hab
  have hDa_eq : I.D - I.a = (D - r) + I.b := by omega
  have hat_eq : I.a + I.t = k - I.b := by omega
  have hds_ge_D : ∀ idx : Fin ds.length, D ≤ ds[idx] := by
    intro idx
    by_cases h : idx.val < D - r
    · have heq : ds[idx] = D := by
        change (List.replicate (D - r) D ++ excs)[idx.val] = D
        rw [List.getElem_append_left (by simp [h]), List.getElem_replicate]
      omega
    · have heq : ds[idx] = excs[idx.val - (D - r)]'(by omega) := by
        change (List.replicate (D - r) D ++ excs)[idx.val] = _
        rw [List.getElem_append_right (by simp; omega)]
        simp
      have := hgtD _ (List.getElem_mem (show idx.val - (D - r) < excs.length by omega))
      omega
  have hds_exc : ∀ (idx : Fin ds.length) (h : D - r ≤ idx.val),
      ds[idx] = excs[idx.val - (D - r)]'(by omega) := by
    intro idx h
    change (List.replicate (D - r) D ++ excs)[idx.val] = _
    rw [List.getElem_append_right (by simp; omega)]
    simp
  let emb : Fin ds.length → Option (ReducedTask I.D I.a I.t I.q) := fun idx =>
    if h1 : idx.val < I.D - I.a then
      some (.common ⟨idx.val, h1⟩)
    else if h2 : idx.val < (D - r) + k then
      some (.early ⟨idx.val - (I.D - I.a), by omega⟩)
    else if h3 : idx.val < (D - r) + N then
      some (.late ⟨idx.val - ((D - r) + k), by omega⟩)
    else
      none
  refine ⟨C.toMixedSchedule emb ?_ ?_ ?_⟩
  · -- hnone
    intro idx hnone
    dsimp only [emb] at hnone
    by_cases h1 : idx.val < I.D - I.a
    · rw [dite_eq_left h1] at hnone; cases hnone
    · rw [dite_eq_right h1] at hnone
      by_cases h2 : idx.val < (D - r) + k
      · rw [dite_eq_left h2] at hnone; cases hnone
      · rw [dite_eq_right h2] at hnone
        by_cases h3 : idx.val < (D - r) + N
        · rw [dite_eq_left h3] at hnone; cases hnone
        · have hge : D - r ≤ idx.val := by omega
          have hidx_lt : idx.val < (D - r) + excs.length := hlen_ds ▸ idx.isLt
          have heq := hds_exc idx hge
          have hgt : uBad < ds[idx] := by
            rw [heq]
            exact hdrop ⟨idx.val - (D - r), by omega⟩ (by dsimp only; omega)
          exact quotaAt_eq_zero_of_gt_uBad idx hgt
  · -- hinj
    intro i j τ hi hj
    dsimp only [emb] at hi hj
    by_cases hi1 : i.val < I.D - I.a <;> by_cases hj1 : j.val < I.D - I.a
    · rw [dite_eq_left hi1] at hi; rw [dite_eq_left hj1] at hj
      have hτ := hi.trans hj.symm
      injection hτ with hτ; injection hτ with h'
      exact Fin.ext (congrArg (Fin.val (n := I.D - I.a)) h')
    · rw [dite_eq_left hi1] at hi; rw [dite_eq_right hj1] at hj
      by_cases hj2 : j.val < (D - r) + k
      · rw [dite_eq_left hj2] at hj; have := hi.trans hj.symm; cases this
      · rw [dite_eq_right hj2] at hj
        by_cases hj3 : j.val < (D - r) + N
        · rw [dite_eq_left hj3] at hj; have := hi.trans hj.symm; cases this
        · rw [dite_eq_right hj3] at hj; cases hj
    · rw [dite_eq_right hi1] at hi; rw [dite_eq_left hj1] at hj
      by_cases hi2 : i.val < (D - r) + k
      · rw [dite_eq_left hi2] at hi; have := hi.trans hj.symm; cases this
      · rw [dite_eq_right hi2] at hi
        by_cases hi3 : i.val < (D - r) + N
        · rw [dite_eq_left hi3] at hi; have := hi.trans hj.symm; cases this
        · rw [dite_eq_right hi3] at hi; cases hi
    · rw [dite_eq_right hi1] at hi; rw [dite_eq_right hj1] at hj
      by_cases hi2 : i.val < (D - r) + k <;> by_cases hj2 : j.val < (D - r) + k
      · rw [dite_eq_left hi2] at hi; rw [dite_eq_left hj2] at hj
        have hτ := hi.trans hj.symm
        injection hτ with hτ; injection hτ with h'
        have hv : i.val - (I.D - I.a) = j.val - (I.D - I.a) := congrArg Fin.val h'
        exact Fin.ext (by omega)
      · rw [dite_eq_left hi2] at hi; rw [dite_eq_right hj2] at hj
        by_cases hj3 : j.val < (D - r) + N
        · rw [dite_eq_left hj3] at hj; have := hi.trans hj.symm; cases this
        · rw [dite_eq_right hj3] at hj; cases hj
      · rw [dite_eq_right hi2] at hi; rw [dite_eq_left hj2] at hj
        by_cases hi3 : i.val < (D - r) + N
        · rw [dite_eq_left hi3] at hi; have := hi.trans hj.symm; cases this
        · rw [dite_eq_right hi3] at hi; cases hi
      · rw [dite_eq_right hi2] at hi; rw [dite_eq_right hj2] at hj
        by_cases hi3 : i.val < (D - r) + N <;> by_cases hj3 : j.val < (D - r) + N
        · rw [dite_eq_left hi3] at hi; rw [dite_eq_left hj3] at hj
          have hτ := hi.trans hj.symm
          injection hτ with hτ; injection hτ with h'
          have hv : i.val - ((D - r) + k) = j.val - ((D - r) + k) := congrArg Fin.val h'
          exact Fin.ext (by omega)
        · rw [dite_eq_right hj3] at hj; cases hj
        · rw [dite_eq_right hi3] at hi; cases hi
        · rw [dite_eq_right hi3] at hi; cases hi
  · -- hspec
    intro idx τ hemb
    dsimp only [emb] at hemb
    by_cases h1 : idx.val < I.D - I.a
    · rw [dite_eq_left h1] at hemb
      injection hemb with hτ; subst hτ
      have hge := hds_ge_D idx
      exact ⟨by omega, quotaAt_le_three ds uBad idx⟩
    · rw [dite_eq_right h1] at hemb
      by_cases h2 : idx.val < (D - r) + k
      · rw [dite_eq_left h2] at hemb
        injection hemb with hτ; subst hτ
        let eIdx : Fin (I.a + I.t) := ⟨idx.val - (I.D - I.a), by omega⟩
        have hge : D - r ≤ idx.val := by omega
        have heq_ds := hds_exc idx hge
        have hidx_eq : I.b + eIdx.val = idx.val - (D - r) := by dsimp only [eIdx]; omega
        have hd_val_eq : I.dVal eIdx = ds[idx] := by
          rw [hd_eq eIdx (by omega), heq_ds]
          congr 1
        refine ⟨Nat.le_of_eq hd_val_eq, ?_⟩
        have hve := C.valid_early eIdx
        by_cases h2D : I.dVal eIdx ≤ 2 * I.D
        · rw [hve.2.2 h2D]; exact quotaAt_le_three ds uBad idx
        · have hgt2D : 2 * D < ds[idx] := by omega
          exact Nat.le_trans (quotaAt_le_two_of_gt_2D h5T idx hgt2D) hve.2.1
      · rw [dite_eq_right h2] at hemb
        by_cases h3 : idx.val < (D - r) + N
        · rw [dite_eq_left h3] at hemb
          injection hemb with hτ; subst hτ
          let lIdx : Fin I.q := ⟨idx.val - ((D - r) + k), by omega⟩
          have hge : D - r ≤ idx.val := by omega
          have heq_ds := hds_exc idx hge
          have hlat := hlate ⟨idx.val - ((D - r) + k), by omega⟩
          dsimp only at hlat
          have hidx_eq : k + (idx.val - ((D - r) + k)) = idx.val - (D - r) := by omega
          have hdeq : excs[k + (idx.val - ((D - r) + k))]'(by omega) =
              excs[idx.val - (D - r)]'(by omega) := by congr 1
          have hds_ge : 3 * D + (idx.val - ((D - r) + k) + 1) ≤ ds[idx] := by
            rw [heq_ds, ← hdeq]
            exact hlat
          refine ⟨by change 3 * I.D + (idx.val - ((D - r) + k)) + 1 ≤ ds[idx]; omega, ?_⟩
          exact quotaAt_le_one_of_gt_3D h5T idx (by omega)
        · rw [dite_eq_right h3] at hemb; cases hemb

/-- Main cut reduction (`shifted_guards.md`, Sections 1–2):
any solver for `ReducedInput` yields `Feasible 3 (List.replicate (D - r) D ++ excs)`
for `0 < r`, `4r ≤ D`, sorted `excs` strictly above `D`, and total density `≤ 1`. -/
theorem feasible_of_reduced_solver
    {D r : Nat} {excs : List Nat}
    (hr : 0 < r) (hDr : 4 * r ≤ D)
    (hsort : Sorted excs)
    (hgtD : ∀ d ∈ excs, D < d)
    (hden : density (List.replicate (D - r) D ++ excs) ≤ 1)
    (hsolve : ∀ I : ReducedInput, Nonempty (ReducedCalendar I)) :
    Feasible 3 (List.replicate (D - r) D ++ excs) := by
  let ds := List.replicate (D - r) D ++ excs
  have hD_pos : 0 < D := by omega
  have hrD : r ≤ D := by omega
  have hgeD : ∀ d ∈ ds, D ≤ d := by
    intro d hd
    simp only [ds, List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, hEq⟩ | hd
    · exact hEq ▸ Nat.le_refl D
    · exact Nat.le_of_lt (hgtD d hd)
  have hpos : AllPos ds := fun d hd => Nat.lt_of_lt_of_le hD_pos (hgeD d hd)
  by_cases hP : ∀ u, 3 * D ≤ u → restorationCount ds u ≤ u
  · exact mixed_horizon hpos hD_pos hgeD hP
  · -- Extract maximum violating `uBad ≥ 3 * D`
    have hex_bad : ∃ u, 3 * D ≤ u ∧ u < restorationCount ds u := by
      apply Classical.byContradiction
      intro hno
      apply hP
      intro u hu
      apply Classical.byContradiction
      intro hlt
      exact hno ⟨u, hu, by omega⟩
    have hle_bad : ∀ u, (3 * D ≤ u ∧ u < restorationCount ds u) → u ≤ 3 * ds.length := by
      intro u ⟨_, hu⟩
      have := restorationCount_le_three_mul ds u
      omega
    rcases exists_max_nat hex_bad hle_bad with ⟨uBad, ⟨huBad_ge, huBad_lt⟩, huBad_max⟩
    have huBad_gt : ∀ u, uBad < u → restorationCount ds u ≤ u := by
      intro u hu
      apply Classical.byContradiction
      intro hlt
      exact huBad_max u hu ⟨by omega, by omega⟩
    -- Step 3: `5 * (uBad + 1) ≤ 18 * D`
    have hT_le : uBad + 1 ≤ 3 * (D - r) + restorationCount excs uBad := by
      have hrc : restorationCount ds uBad = 3 * (D - r) + restorationCount excs uBad := by
        dsimp only [ds]
        rw [restorationCount_append, restorationCount_replicate_D hD_pos huBad_ge]
      omega
    have hden_excs : density excs ≤ (r : Rat) / (D : Rat) := density_excs_le hrD hD_pos hden
    have h5T : 5 * (uBad + 1) ≤ 18 * D :=
      threshold_five_T_le_18D hr hDr hgtD hden_excs hT_le
    -- Step 4: Surviving exceptions `0 .. N - 1`
    let N := countLe excs uBad
    have hN_le : N ≤ excs.length := countLe_le_length excs uBad
    let d : Fin N → Nat := fun i => excs[i.val]'(Nat.lt_of_lt_of_le i.isLt hN_le)
    have hd_sorted : ∀ i j : Fin N, i.val ≤ j.val → d i ≤ d j := fun i j hij =>
      sorted_getElem_mono hsort _ _ hij
    have hd_gt_D : ∀ i : Fin N, D < d i := fun i => hgtD _ (List.getElem_mem _)
    have hd_pos : ∀ i : Fin N, 0 < d i := fun i => Nat.lt_trans hD_pos (hd_gt_D i)
    have hd_le_uBad : ∀ i : Fin N, d i ≤ uBad := fun i =>
      (sorted_getElem_le_iff_lt_countLe hsort uBad ⟨i.val, Nat.lt_of_lt_of_le i.isLt hN_le⟩).mpr i.isLt
    have hdrop : ∀ i : Fin excs.length, N ≤ i.val → uBad < excs[i] := by
      intro i hi
      have hiff := sorted_getElem_le_iff_lt_countLe hsort uBad i
      omega
    have hbudN : finSum (fun i : Fin N => (2 * (D : Rat)) / (d i : Rat)) ≤ 2 * (r : Rat) :=
      budget_prefix_le hN_le (fun x hx => Nat.lt_trans hD_pos (hgtD x hx))
        (budget_excs_le hrD hD_pos hden)
    -- Step 5: First cut `(k, q)` and eq. (1)
    let k := firstCutK D d
    have hk_le : k ≤ N := firstCutK_le D d
    have hrk : r < k := firstCutK_gt_r hrD hsort hgtD huBad_ge hT_le h5T
    have hk_pos : 0 < k := Nat.lt_trans hr hrk
    let q := N - k
    have hqD : q < D := by
      by_cases hq0 : q = 0
      · omega
      · have hlat := firstCut_late_ge D d ⟨q - 1, by omega⟩
        dsimp only at hlat
        have hle_u := hd_le_uBad ⟨k + (q - 1), by omega⟩
        change 3 * D + (q - 1 + 1) ≤ d ⟨k + (q - 1), by omega⟩ at hlat
        omega
    have heq1 := firstCut_eq1 hr hDr hd_sorted hd_pos hd_le_uBad h5T hk_pos hbudN
    -- Step 6: Prefix cut -> `ReducedInput`
    let dk : Fin k → Nat := fun i => d ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩
    rcases buildReducedInput (d := dk) hr hDr hrk hqD
        (fun i j hij => hd_sorted _ _ hij) (fun i => hd_gt_D _) heq1 with
      ⟨I, hD_eq, hr_eq, hb_le, ht_eq, hq_eq, hd_eq⟩
    -- Step 7: Solve `I`, embed calendar, and restore
    rcases hsolve I with ⟨C⟩
    have hlate : ∀ j : Fin (N - k), 3 * D + (j.val + 1) ≤ excs[k + j.val]'(by omega) :=
      fun j => firstCut_late_ge D d j
    have hbase : MixedFeasible ds (quotaAt ds uBad) :=
      mixedFeasible_of_reducedCalendar hrD hN_le hk_le hrk hgtD h5T hlate hdrop
        I C hD_eq hr_eq hb_le ht_eq hq_eq hd_eq
    exact restore_from_strict_threshold hpos uBad huBad_gt hbase

end Pinwheel.ThreeVisits.ShiftedGuards
