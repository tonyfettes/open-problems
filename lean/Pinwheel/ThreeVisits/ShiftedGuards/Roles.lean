import Pinwheel.ThreeVisits.ShiftedGuards.Defs

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Role structure, urgent bounds, and master inequality (eqs. (3)–(6))

Develops the basic order and structural properties of `ReducedInput` role parameters
(`u, C, P, g, G, A, R, M, L, z, U, pairA, pairB, pPos, J`), urgent cost bounds (eq. (4)),
the master inequality (eq. (5)) with explicit tail excess, and its structural consequences
(eq. (6) and bounds for `a < 2t`).
-/

/-! ## Private list, filter, and `Rat` helpers -/

private theorem foldl_max_ge_init (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init x) (ih (max init x))

private theorem foldl_max_ge_mem (l : List Nat) (init x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init ys (max init x))
    · exact ih (max init y) hmem

private theorem foldl_max_le_iff (l : List Nat) (init b : Nat) :
    l.foldl max init ≤ b ↔ init ≤ b ∧ ∀ x ∈ l, x ≤ b := by
  constructor
  · intro h
    refine ⟨Nat.le_trans (foldl_max_ge_init l init) h, fun x hx =>
      Nat.le_trans (foldl_max_ge_mem l init x hx) h⟩
  · intro ⟨hinit, hmem⟩
    induction l generalizing init with
    | nil => exact hinit
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have hx : x ≤ b := hmem x (by simp)
      exact ih (max init x) (Nat.max_le.mpr ⟨hinit, hx⟩) (fun y hy => hmem y (by simp [hy]))

private theorem foldl_max_eq_or_mem (l : List Nat) (init : Nat) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max init x) with h | h
    · rw [h]
      by_cases hix : init ≤ x
      · rw [Nat.max_eq_right hix]; exact Or.inr (by simp)
      · rw [Nat.max_eq_left (by omega)]; exact Or.inl rfl
    · exact Or.inr (by simp [h])

private theorem filter_range_length_le (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter p).length ≤ n := by
  have h := List.length_filter_le p (List.range n)
  rwa [List.length_range] at h

private theorem filter_range_antitone_iff (n : Nat) (p : Nat → Bool)
    (hanti : ∀ i j, i ≤ j → j < n → p j = true → p i = true) :
    ∀ k, k < n → (p k = true ↔ k < ((List.range n).filter p).length) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have ih' := ih (fun i j hij hj => hanti i j hij (by omega))
    have hle : ((List.range n).filter p).length ≤ n := filter_range_length_le n p
    rw [List.range_succ, List.filter_append, List.length_append]
    cases hpn : p n with
    | false =>
      have hsing : ([n].filter p).length = 0 := by simp [hpn]
      rw [hsing, Nat.add_zero]
      intro k hk
      by_cases hkn : k < n
      · exact ih' k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        simp only [hpn, Bool.false_eq_true, false_iff]
        omega
    | true =>
      have hall : ∀ k, k < n → p k = true := fun k hk => hanti k n (by omega) (by omega) hpn
      have hlen : ((List.range n).filter p).length = n := by
        have hflt : (List.range n).filter p = List.range n := by
          rw [List.filter_eq_self]
          intro x hx
          exact hall x (List.mem_range.mp hx)
        rw [hflt, List.length_range]
      have hsing : ([n].filter p).length = 1 := by simp [hpn]
      rw [hsing, hlen]
      intro k hk
      constructor
      · intro _; omega
      · intro _
        by_cases hkn : k < n
        · exact hall k hkn
        · have hkeq : k = n := by omega
          subst hkeq; exact hpn

private theorem filter_range_monotone_iff (n : Nat) (p : Nat → Bool)
    (hmono : ∀ i j, i ≤ j → j < n → p i = true → p j = true) :
    ∀ k, k < n → (p k = true ↔ n - ((List.range n).filter p).length ≤ k) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have ih' := ih (fun i j hij hj => hmono i j hij (by omega))
    have hle : ((List.range n).filter p).length ≤ n := filter_range_length_le n p
    rw [List.range_succ, List.filter_append, List.length_append]
    cases hpn : p n with
    | false =>
      have hnone : ∀ k, k < n → p k = false := by
        intro k hk
        cases hpk : p k with
        | false => rfl
        | true =>
          have := hmono k n (by omega) (by omega) hpk
          rw [hpn] at this; exact absurd this (by decide)
      have hzero : ((List.range n).filter p).length = 0 := by
        have hflt : (List.range n).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hpx
          have := hnone x (List.mem_range.mp hx)
          rw [this] at hpx; exact absurd hpx (by decide)
        rw [hflt]; rfl
      have hsing : ([n].filter p).length = 0 := by simp [hpn]
      rw [hzero, hsing, Nat.add_zero, Nat.sub_zero]
      intro k hk
      constructor
      · intro hpk
        by_cases hkn : k < n
        · have := hnone k hkn; rw [this] at hpk; exact absurd hpk (by decide)
        · have hkeq : k = n := by omega
          subst hkeq; rw [hpn] at hpk; exact absurd hpk (by decide)
      · intro hge; omega
    | true =>
      have hsing : ([n].filter p).length = 1 := by simp [hpn]
      rw [hsing]
      intro k hk
      have hsub : n + 1 - (((List.range n).filter p).length + 1) =
          n - ((List.range n).filter p).length := by omega
      rw [hsub]
      by_cases hkn : k < n
      · exact ih' k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        simp only [hpn, true_iff]
        omega

private theorem filter_finRange_eq_filter_range {n : Nat} (p : Fin n → Bool) (q : Nat → Bool)
    (hpq : ∀ i : Fin n, p i = q i.val) :
    ((List.finRange n).filter p).length = ((List.range n).filter q).length := by
  have hmap : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  have hflt : ((List.finRange n).filter p).map Fin.val = (List.range n).filter q := by
    rw [← hmap, List.filter_map]
    congr 1
    apply List.filter_congr
    intro i _
    exact hpq i
  rw [← List.length_map (f := Fin.val), hflt]

private theorem rat_sub_self_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem rat_add_sub_assoc (a b c : Rat) : a + (b - c) = a + b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]

private theorem rat_sub_self_zero (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_max_eq_left {a b : Rat} (h : b ≤ a) : max a b = a := by
  simp only [max, Max.max]
  split
  · rename_i hab
    exact Rat.le_antisymm h hab
  · rfl

private theorem rat_max_eq_right {a b : Rat} (h : a ≤ b) : max a b = b := by
  simp only [max, Max.max]
  split
  · rfl
  · rename_i hna; exact absurd h hna

private theorem rat_nat_sub_cast {a b : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have hadd : ((a - b : Nat) : Rat) + (b : Rat) = (a : Rat) := by
    rw [← Rat.natCast_add, Nat.sub_add_cancel h]
  rw [← hadd, rat_sub_self_cancel]

private theorem rat_div_nat_le_one {a b : Nat} (hb : 0 < b) (hab : a ≤ b) :
    (a : Rat) / (b : Rat) ≤ 1 := by
  rw [rat_div_le_iff (rat_natCast_pos hb), Rat.one_mul]
  exact rat_natCast_le hab

private theorem rat_one_sub_div_eq {a b : Nat} (hb : 0 < a + b) :
    1 - (b : Rat) / ((a + b : Nat) : Rat) = (a : Rat) / ((a + b : Nat) : Rat) := by
  have hpos : (0 : Rat) < ((a + b : Nat) : Rat) := rat_natCast_pos hb
  have hne : ((a + b : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hpos
  have hsum : (a : Rat) / ((a + b : Nat) : Rat) + (b : Rat) / ((a + b : Nat) : Rat) = 1 := by
    rw [← rat_add_div, ← Rat.natCast_add, Rat.div_def, Rat.mul_inv_cancel _ hne]
  rw [← hsum, rat_sub_self_cancel]

private theorem rat_two_thirds_nonneg : (0 : Rat) ≤ (2 : Rat) / 3 :=
  rat_div_nonneg (by decide) (by decide)

private theorem rat_two_thirds_le_one : (2 : Rat) / 3 ≤ 1 := by
  rw [rat_div_le_iff (by decide : (0 : Rat) < 3), Rat.one_mul]
  exact by decide

private theorem rat_one_le_three_halves : (1 : Rat) ≤ (3 : Rat) / 2 := by
  rw [rat_le_div_iff (by decide : (0 : Rat) < 2), Rat.one_mul]
  exact by decide

private theorem rat_four_thirds_mul_six : (4 : Rat) / 3 * 6 = 8 :=
  rat_nat_div_mul (by omega : 0 < 3) (by omega : 4 * 6 = 8 * 3)

private theorem rat_three_halves_mul_six : (3 : Rat) / 2 * 6 = 9 :=
  rat_nat_div_mul (by omega : 0 < 2) (by omega : 3 * 6 = 9 * 2)

private theorem rat_two_thirds_mul_six : (2 : Rat) / 3 * 6 = 4 :=
  rat_nat_div_mul (by omega : 0 < 3) (by omega : 2 * 6 = 4 * 3)

private theorem rat_four_thirds_lt_three_halves : (4 : Rat) / 3 < (3 : Rat) / 2 := by
  have h6 : (0 : Rat) < 6 := by decide
  have hne : (6 : Rat) ≠ 0 := by decide
  have hlt : (4 : Rat) / 3 * 6 < (3 : Rat) / 2 * 6 := by
    rw [rat_four_thirds_mul_six, rat_three_halves_mul_six]; decide
  have hm := Rat.mul_lt_mul_of_pos_right hlt (Rat.inv_pos.mpr h6)
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one,
       Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hm

private theorem rat_four_thirds_sub_one : (4 : Rat) / 3 - 1 = (1 : Rat) / 3 := by
  have h3_ne : (3 : Rat) ≠ 0 := by decide
  have h1 : (3 : Rat) / 3 = 1 := by
    rw [Rat.div_def, Rat.mul_inv_cancel _ h3_ne]
  have hadd : (1 : Rat) / 3 + 1 = (4 : Rat) / 3 := by
    calc (1 : Rat) / 3 + 1 = (1 : Rat) / 3 + (3 : Rat) / 3 := by rw [h1]
      _ = ((1 : Rat) + 3) / 3 := (rat_add_div 1 3 3).symm
      _ = (4 : Rat) / 3 := by
        congr 1
        change ((1 : Nat) : Rat) + ((3 : Nat) : Rat) = ((4 : Nat) : Rat)
        rw [← Rat.natCast_add]
  rw [← hadd, rat_sub_self_cancel]

namespace ReducedInput

/-! ## 1. Auxiliary definitions -/

/-- `n_+`: number of tasks in `0 .. A - 1` with deadline `≤ 2D`. -/
def nPlus (I : ReducedInput) : Nat :=
  ((List.range I.A).filter (fun k => decide (I.dAt k ≤ 2 * I.D))).length

/-- Safe total lookup of `L_k = (c_k - 1)_+` (defaults to `0` out of bounds). -/
def LcostAt (I : ReducedInput) (k : Nat) : Rat :=
  if h : k < I.a + I.t then I.Lcost ⟨k, h⟩ else 0

theorem nPlus_le_A (I : ReducedInput) : I.nPlus ≤ I.A :=
  filter_range_length_le I.A _

theorem Lcost_nonneg (I : ReducedInput) (i : Fin (I.a + I.t)) : (0 : Rat) ≤ I.Lcost i :=
  rat_le_max_right _ _

theorem LcostAt_nonneg (I : ReducedInput) (k : Nat) : (0 : Rat) ≤ I.LcostAt k := by
  unfold LcostAt
  split
  · exact I.Lcost_nonneg _
  · exact Rat.le_refl

theorem Lcost_ge_sub_one (I : ReducedInput) (i : Fin (I.a + I.t)) :
    I.adjCost i - 1 ≤ I.Lcost i :=
  rat_le_max_left _ _

/-! ## 2. Basic index & order lemmas -/

theorem sAt_sorted (I : ReducedInput) {i j : Nat} (hij : i ≤ j) : I.sAt i ≤ I.sAt j := by
  unfold sAt
  by_cases hj : j < I.a + I.t
  · have hi : i < I.a + I.t := by omega
    rw [dite_eq_left hi, dite_eq_left hj]
    exact I.hs_sorted ⟨i, hi⟩ ⟨j, hj⟩ hij
  · rw [dite_eq_right hj]
    by_cases hi : i < I.a + I.t
    · rw [dite_eq_left hi]; exact I.hs_le_D ⟨i, hi⟩
    · rw [dite_eq_right hi]; exact Nat.le_refl _

theorem dAt_sorted (I : ReducedInput) {i j : Nat} (hij : i ≤ j) (hj : j < I.a + I.t) :
    I.dAt i ≤ I.dAt j := by
  unfold dAt
  have hi : i < I.a + I.t := by omega
  rw [dite_eq_left hi, dite_eq_left hj]
  exact I.hd_sorted ⟨i, hi⟩ ⟨j, hj⟩ hij

theorem s_lt_a_iff (I : ReducedInput) (i : Fin (I.a + I.t)) : I.s i < I.a ↔ i.val < I.u := by
  have hu_eq : I.u = ((List.range (I.a + I.t)).filter (fun k => decide (I.sAt k < I.a))).length := by
    unfold u
    apply filter_finRange_eq_filter_range
    intro k
    unfold sAt
    rw [dite_eq_left k.isLt]
  rw [hu_eq]
  have hanti : ∀ x y, x ≤ y → y < I.a + I.t →
      decide (I.sAt y < I.a) = true → decide (I.sAt x < I.a) = true := by
    intro x y hxy _ hy
    rw [decide_eq_true_eq] at hy ⊢
    have hs := I.sAt_sorted hxy
    omega
  have hiff := filter_range_antitone_iff (I.a + I.t) (fun k => decide (I.sAt k < I.a)) hanti
    i.val i.isLt
  have hsat : I.sAt i.val = I.s i := by unfold sAt; rw [dite_eq_left i.isLt]
  rw [hsat, decide_eq_true_eq] at hiff
  exact hiff

theorem u_lt_a (I : ReducedInput) : I.u < I.a := by
  have ha : 0 < I.a := I.ha_pos
  have ht : 0 < I.t := I.ht_pos
  let idx : Fin (I.a + I.t) := ⟨I.a - 1, by omega⟩
  have hsuf := I.hs_suffix idx
  have hs_ge : I.a ≤ I.s idx := by
    unfold s
    dsimp only [idx] at hsuf ⊢
    omega
  have hnot : ¬ (I.s idx < I.a) := by omega
  rw [I.s_lt_a_iff idx] at hnot
  dsimp only [idx] at hnot
  omega

theorem C_ge_w (I : ReducedInput) : I.w ≤ I.C := by
  unfold C
  exact foldl_max_ge_init _ _

theorem C_le_t (I : ReducedInput) (ha : I.a < 2 * I.t) : I.C ≤ I.t := by
  unfold C
  rw [foldl_max_le_iff]
  refine ⟨by unfold w; omega, ?_⟩
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨j, _, rfl⟩
  omega

theorem A_le_at (I : ReducedInput) (ha : I.a < 2 * I.t) : I.A ≤ I.a + I.t := by
  have := I.C_le_t ha
  unfold A; omega

theorem A_add_y_le_at (I : ReducedInput) (ha : I.a < 2 * I.t) {y : Nat} (hy : y ≤ I.t - I.C) :
    I.A + y ≤ I.a + I.t := by
  have := I.C_le_t ha
  unfold A; omega

theorem nPlus_iff (I : ReducedInput) (ha : I.a < 2 * I.t) (k : Nat) (hk : k < I.A) :
    I.dAt k ≤ 2 * I.D ↔ k < I.nPlus := by
  unfold nPlus
  have hA := I.A_le_at ha
  have hanti : ∀ x y, x ≤ y → y < I.A →
      decide (I.dAt y ≤ 2 * I.D) = true → decide (I.dAt x ≤ 2 * I.D) = true := by
    intro x y hxy hy hdy
    rw [decide_eq_true_eq] at hdy ⊢
    have hd := I.dAt_sorted hxy (by omega)
    omega
  have hiff := filter_range_antitone_iff I.A (fun m => decide (I.dAt m ≤ 2 * I.D)) hanti k hk
  rwa [decide_eq_true_eq] at hiff

theorem E_ge_of_gt_C (I : ReducedInput) (j : Fin I.t) (hj : I.C < j.val + 1) :
    2 * I.D + I.u + (j.val + 1 - I.C) ≤ I.E j := by
  have hmem : (j.val + 1) - (I.E j - (2 * I.D + I.u)) ∈
      (List.finRange I.t).map (fun k => (k.val + 1) - (I.E k - (2 * I.D + I.u))) :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hle : (j.val + 1) - (I.E j - (2 * I.D + I.u)) ≤ I.C := by
    unfold C
    exact foldl_max_ge_mem _ _ _ hmem
  omega

theorem dAt_ge_of_ge_A (I : ReducedInput) (i : Nat) (hi : i < I.t - I.C) :
    2 * I.D + I.u + (i + 1) ≤ I.dAt (I.A + i) := by
  have hE := I.E_ge_of_gt_C ⟨I.C + i, by omega⟩ (by dsimp only; omega)
  have hd_eq : I.dAt (I.A + i) = I.E ⟨I.C + i, by omega⟩ := by
    unfold dAt E A
    rw [dite_eq_left (by omega : I.a + I.C + i < I.a + I.t)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hd_eq]
  dsimp only at hE
  omega

theorem exists_C_witness (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) :
    ∃ y : Nat, y ≤ I.t - I.C ∧ 0 < I.C + y ∧ I.C + y ≤ I.t ∧
      I.dAt (I.A + y - 1) ≤ 2 * I.D + I.u + y := by
  have hw_lt : I.w < I.C := by unfold P at hP; omega
  have hor := foldl_max_eq_or_mem
    ((List.finRange I.t).map (fun j => (j.val + 1) - (I.E j - (2 * I.D + I.u)))) I.w
  have hmem : I.C ∈ (List.finRange I.t).map (fun j => (j.val + 1) - (I.E j - (2 * I.D + I.u))) := by
    rcases hor with heq | hm
    · change I.C = I.w at heq; omega
    · exact hm
  rw [List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj_eq⟩
  have hC_pos : 0 < I.C := by omega
  have hC_le_j : I.C ≤ j.val + 1 := by omega
  have hC_le_t : I.C ≤ I.t := I.C_le_t ha
  have hEj : I.E j ≤ 2 * I.D + I.u + (j.val + 1 - I.C) := by omega
  refine ⟨j.val + 1 - I.C, by omega, by omega, by omega, ?_⟩
  have hd_eq : I.dAt (I.A + (j.val + 1 - I.C) - 1) = I.E j := by
    unfold dAt E A
    rw [dite_eq_left (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hd_eq]
  exact hEj

/-! ## 3. Urgent cost bounds (eq. (4)) -/

theorem urgent_cost_ge_div (I : ReducedInput) (i : Fin (I.a + I.t)) (hi : i.val < I.u) :
    (2 * ((I.D - I.b : Nat) : Rat)) / ((I.D + I.a : Nat) : Rat) ≤ I.adjCost i := by
  have hs_lt_a : I.s i < I.a := (I.s_lt_a_iff i).mpr hi
  have hs_lt_D : I.s i < I.D := by have := I.ha_le_D; omega
  have hd_eq : I.dVal i = I.D + I.s i := I.hs_eq_sub_of_lt i hs_lt_D
  have hd_le_Da : I.dVal i ≤ I.D + I.a := by omega
  have hD_pos : 0 < I.D := I.hD_pos
  have hb_le_D : I.b ≤ I.D := by have := I.h4b_le_D; omega
  have hDa_pos : (0 : Rat) < ((I.D + I.a : Nat) : Rat) := rat_natCast_pos (by omega)
  have hd_pos : (0 : Rat) < (I.dVal i : Rat) := rat_natCast_pos (I.hd_pos i)
  have h2D_nn : (0 : Rat) ≤ 2 * (I.D : Rat) :=
    Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have h2Db_nn : (0 : Rat) ≤ 2 * ((I.D - I.b : Nat) : Rat) :=
    Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  by_cases hded : i.val < I.dedLen
  · by_cases hda : I.dedLen ≤ I.a
    · have h1 := I.adjCost_ded_ge i hded
      have hden_pos : (0 : Rat) < ((I.D + I.dedLen : Nat) : Rat) := rat_natCast_pos (by omega)
      have h2 := rat_div_le_div_of_le_right h2Db_nn hden_pos (rat_natCast_le (by omega : I.D + I.dedLen ≤ I.D + I.a))
      exact Rat.le_trans h2 h1
    · unfold adjCost
      rw [ite_eq_left hded]
      have hbase1 : (2 * (I.D : Rat)) / ((I.D + I.a : Nat) : Rat) ≤ (2 * (I.D : Rat)) / (I.dVal i : Rat) :=
        rat_div_le_div_of_le_right h2D_nn hd_pos (rat_natCast_le hd_le_Da)
      have hbase : (2 * (I.D : Rat)) / ((I.D + I.a : Nat) : Rat) ≤
          max ((2 * (I.D : Rat)) / (I.dVal i : Rat)) ((2 : Rat) / 3) :=
        Rat.le_trans hbase1 (rat_le_max_left _ _)
      have h2b_nn : (0 : Rat) ≤ 2 * (I.b : Rat) :=
        Rat.mul_nonneg (by decide) Rat.natCast_nonneg
      have hsub_le : (2 * (I.b : Rat)) / ((I.D + I.dedLen : Nat) : Rat) ≤
          (2 * (I.b : Rat)) / ((I.D + I.a : Nat) : Rat) :=
        rat_div_le_div_of_le_right h2b_nn hDa_pos (rat_natCast_le (by omega : I.D + I.a ≤ I.D + I.dedLen))
      have hstep1 := rat_sub_le_sub_right hbase ((2 * (I.b : Rat)) / ((I.D + I.a : Nat) : Rat))
      have hstep2 := rat_sub_le_sub_left hsub_le (max ((2 * (I.D : Rat)) / (I.dVal i : Rat)) ((2 : Rat) / 3))
      have heq : (2 * (I.D : Rat)) / ((I.D + I.a : Nat) : Rat) -
          (2 * (I.b : Rat)) / ((I.D + I.a : Nat) : Rat) =
          (2 * ((I.D - I.b : Nat) : Rat)) / ((I.D + I.a : Nat) : Rat) := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def, ← rat_sub_mul, ← rat_mul_sub,
            ← rat_nat_sub_cast hb_le_D]
      rw [heq] at hstep1
      exact Rat.le_trans hstep1 hstep2
  · have h1 := I.adjCost_ge_ratio i (by omega)
    have h2 : (2 * (I.D : Rat)) / ((I.D + I.a : Nat) : Rat) ≤ (2 * (I.D : Rat)) / (I.dVal i : Rat) :=
      rat_div_le_div_of_le_right h2D_nn hd_pos (rat_natCast_le hd_le_Da)
    have h3 : (2 * ((I.D - I.b : Nat) : Rat)) / ((I.D + I.a : Nat) : Rat) ≤
        (2 * (I.D : Rat)) / ((I.D + I.a : Nat) : Rat) := by
      apply rat_div_le_div_of_le_left hDa_pos
      exact Rat.mul_le_mul_of_nonneg_left (rat_natCast_le (Nat.sub_le I.D I.b)) (by decide)
    exact Rat.le_trans h3 (Rat.le_trans h2 h1)

theorem urgent_cost_ge_exact (I : ReducedInput) (i : Fin (I.a + I.t)) (hi : i.val < I.u) :
    (3 : Rat) / 2 + (I.a : Rat) / (2 * ((I.D + I.a : Nat) : Rat)) ≤ I.adjCost i := by
  have hdiv := I.urgent_cost_ge_div i hi
  have hD_pos : 0 < I.D := I.hD_pos
  have hDa_pos : (0 : Rat) < ((I.D + I.a : Nat) : Rat) := rat_natCast_pos (by omega)
  have h2_pos : (0 : Rat) < 2 := by decide
  have hden_pos : (0 : Rat) < 2 * ((I.D + I.a : Nat) : Rat) := Rat.mul_pos h2_pos hDa_pos
  have h2_ne : (2 : Rat) ≠ 0 := by decide
  have hDa_ne : ((I.D + I.a : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hDa_pos
  have hden_ne : 2 * ((I.D + I.a : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  have hstep : (3 : Rat) / 2 + (I.a : Rat) / (2 * ((I.D + I.a : Nat) : Rat)) ≤
      (2 * ((I.D - I.b : Nat) : Rat)) / ((I.D + I.a : Nat) : Rat) := by
    apply rat_le_of_mul_le_mul_right hden_pos
    rw [Rat.add_mul]
    have h1 : (3 : Rat) / 2 * (2 * ((I.D + I.a : Nat) : Rat)) = 3 * ((I.D + I.a : Nat) : Rat) := by
      rw [← Rat.mul_assoc, rat_div_mul_cancel h2_ne]
    have h2 : (I.a : Rat) / (2 * ((I.D + I.a : Nat) : Rat)) * (2 * ((I.D + I.a : Nat) : Rat)) =
        (I.a : Rat) := rat_div_mul_cancel hden_ne
    have h3 : (2 * ((I.D - I.b : Nat) : Rat)) / ((I.D + I.a : Nat) : Rat) *
        (2 * ((I.D + I.a : Nat) : Rat)) = 4 * ((I.D - I.b : Nat) : Rat) := by
      have h22 : (2 : Rat) * 2 = 4 := by
        change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
        rw [← Rat.natCast_mul]
      rw [Rat.mul_comm 2 ((I.D + I.a : Nat) : Rat), ← Rat.mul_assoc, rat_div_mul_cancel hDa_ne,
          Rat.mul_comm (2 * ((I.D - I.b : Nat) : Rat)) 2, ← Rat.mul_assoc, h22]
    rw [h1, h2, h3]
    have hnat : 3 * (I.D + I.a) + I.a ≤ 4 * (I.D - I.b) := by
      have := I.hDr; have := I.hab; omega
    have hcast : ((3 * (I.D + I.a) + I.a : Nat) : Rat) ≤ ((4 * (I.D - I.b) : Nat) : Rat) :=
      rat_natCast_le hnat
    simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
  exact Rat.le_trans hstep hdiv

theorem urgent_cost_ge (I : ReducedInput) (i : Fin (I.a + I.t)) (hi : i.val < I.u) :
    (4 : Rat) / 3 + (I.a : Rat) / (I.D : Rat) ≤ I.adjCost i := by
  have hex := I.urgent_cost_ge_exact i hi
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have hDa_rpos : (0 : Rat) < ((I.D + I.a : Nat) : Rat) := rat_natCast_pos (by omega)
  have hM_pos : (0 : Rat) < (6 : Rat) * (I.D : Rat) * ((I.D + I.a : Nat) : Rat) :=
    Rat.mul_pos (Rat.mul_pos (by decide) hD_rpos) hDa_rpos
  have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
  have h2Da_ne : (2 : Rat) * ((I.D + I.a : Nat) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.mul_pos (by decide) hDa_rpos)
  have hstep : (4 : Rat) / 3 + (I.a : Rat) / (I.D : Rat) ≤
      (3 : Rat) / 2 + (I.a : Rat) / (2 * ((I.D + I.a : Nat) : Rat)) := by
    apply rat_le_of_mul_le_mul_right hM_pos
    rw [Rat.add_mul, Rat.add_mul]
    have h43 : (4 : Rat) / 3 * (6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat)) =
        8 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat) := by
      rw [← Rat.mul_assoc, ← Rat.mul_assoc, rat_four_thirds_mul_six]
    have haD : (I.a : Rat) / (I.D : Rat) * (6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat)) =
        6 * (I.a : Rat) * ((I.D + I.a : Nat) : Rat) := by
      rw [← Rat.mul_assoc, Rat.mul_comm 6 (I.D : Rat), ← Rat.mul_assoc, rat_div_mul_cancel hD_ne,
          Rat.mul_comm (I.a : Rat) 6]
    have h32 : (3 : Rat) / 2 * (6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat)) =
        9 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat) := by
      rw [← Rat.mul_assoc, ← Rat.mul_assoc, rat_three_halves_mul_six]
    have ha2Da : (I.a : Rat) / (2 * ((I.D + I.a : Nat) : Rat)) *
        (6 * (I.D : Rat) * ((I.D + I.a : Nat) : Rat)) = 3 * (I.a : Rat) * (I.D : Rat) := by
      have h6_eq : (6 : Rat) = 3 * 2 := by
        change ((6 : Nat) : Rat) = ((3 : Nat) : Rat) * ((2 : Nat) : Rat)
        rw [← Rat.natCast_mul]
      have hre : (6 : Rat) * (I.D : Rat) * ((I.D + I.a : Nat) : Rat) =
          (2 * ((I.D + I.a : Nat) : Rat)) * (3 * (I.D : Rat)) := by
        rw [h6_eq, Rat.mul_assoc 3 2 (I.D : Rat), Rat.mul_comm 2 (I.D : Rat),
            ← Rat.mul_assoc 3 (I.D : Rat) 2, Rat.mul_assoc (3 * (I.D : Rat)) 2 _,
            Rat.mul_comm (3 * (I.D : Rat)) _]
      rw [hre, ← Rat.mul_assoc, rat_div_mul_cancel h2Da_ne,
          Rat.mul_comm (I.a : Rat) (3 * (I.D : Rat)), Rat.mul_assoc, Rat.mul_comm (I.D : Rat) (I.a : Rat),
          ← Rat.mul_assoc]
    rw [h43, haD, h32, ha2Da]
    have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
    have hnat : 8 * I.D * (I.D + I.a) + 6 * I.a * (I.D + I.a) ≤
        9 * I.D * (I.D + I.a) + 3 * I.a * I.D := by
      have hDD : 4 * I.a * I.D ≤ I.D * I.D := Nat.mul_le_mul_right I.D h4a
      have haa : 4 * I.a * I.a ≤ I.a * I.D := by
        have := Nat.mul_le_mul_left I.a h4a
        rw [← Nat.mul_assoc, Nat.mul_comm I.a 4] at this
        exact this
      have h1 : 8 * I.D * (I.D + I.a) = 8 * (I.D * I.D) + 8 * (I.a * I.D) := by
        rw [Nat.mul_add, Nat.mul_assoc 8 I.D I.D, Nat.mul_assoc 8 I.D I.a, Nat.mul_comm I.D I.a]
      have h2 : 6 * I.a * (I.D + I.a) = 6 * (I.a * I.D) + 6 * (I.a * I.a) := by
        rw [Nat.mul_add, Nat.mul_assoc 6 I.a I.D, Nat.mul_assoc 6 I.a I.a]
      have h3 : 9 * I.D * (I.D + I.a) = 9 * (I.D * I.D) + 9 * (I.a * I.D) := by
        rw [Nat.mul_add, Nat.mul_assoc 9 I.D I.D, Nat.mul_assoc 9 I.D I.a, Nat.mul_comm I.D I.a]
      have h4 : 3 * I.a * I.D = 3 * (I.a * I.D) := Nat.mul_assoc 3 I.a I.D
      have h5 : 4 * I.a * I.D = 4 * (I.a * I.D) := Nat.mul_assoc 4 I.a I.D
      have h6 : 4 * I.a * I.a = 4 * (I.a * I.a) := Nat.mul_assoc 4 I.a I.a
      omega
    have hcast : ((8 * I.D * (I.D + I.a) + 6 * I.a * (I.D + I.a) : Nat) : Rat) ≤
        ((9 * I.D * (I.D + I.a) + 3 * I.a * I.D : Nat) : Rat) := rat_natCast_le hnat
    simpa [Rat.natCast_add, Rat.natCast_mul] using hcast
  exact Rat.le_trans hstep hex

theorem s_lt_half_D_cost_gt (I : ReducedInput) (i : Fin (I.a + I.t)) (h : 2 * I.s i < I.D) :
    (4 : Rat) / 3 < I.adjCost i := by
  by_cases hded : i.val < I.dedLen
  · exact rat_lt_of_lt_of_le rat_four_thirds_lt_three_halves (I.adjCost_ded_ge_three_halves i hded)
  · have hratio := I.adjCost_ge_ratio i (by omega)
    have hs_lt_D : I.s i < I.D := by omega
    have hd_eq : I.dVal i = I.D + I.s i := I.hs_eq_sub_of_lt i hs_lt_D
    have hd_pos : (0 : Rat) < (I.dVal i : Rat) := rat_natCast_pos (I.hd_pos i)
    have hlt : (4 : Rat) / 3 < (2 * (I.D : Rat)) / (I.dVal i : Rat) := by
      rw [rat_lt_div_iff hd_pos]
      have h3_pos : (0 : Rat) < 3 := by decide
      have h3_ne : (3 : Rat) ≠ 0 := by decide
      have hm : (4 : Rat) / 3 * (I.dVal i : Rat) * 3 < 2 * (I.D : Rat) * 3 := by
        have hl : (4 : Rat) / 3 * (I.dVal i : Rat) * 3 = 4 * (I.dVal i : Rat) := by
          rw [rat_mul_right_comm, rat_div_mul_cancel h3_ne]
        have hr : 2 * (I.D : Rat) * 3 = 6 * (I.D : Rat) := by
          have h23 : (2 : Rat) * 3 = 6 := by
            change ((2 : Nat) : Rat) * ((3 : Nat) : Rat) = ((6 : Nat) : Rat)
            rw [← Rat.natCast_mul]
          rw [rat_mul_right_comm, h23]
        rw [hl, hr]
        have hnat : 4 * I.dVal i < 6 * I.D := by omega
        have hcast : ((4 * I.dVal i : Nat) : Rat) < ((6 * I.D : Nat) : Rat) := rat_natCast_lt hnat
        simpa [Rat.natCast_mul] using hcast
      have hm' := Rat.mul_lt_mul_of_pos_right hm (Rat.inv_pos.mpr h3_pos)
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ h3_ne, Rat.mul_one,
           Rat.mul_assoc, Rat.mul_inv_cancel _ h3_ne, Rat.mul_one] at hm'
    exact rat_lt_of_lt_of_le hlt hratio

private theorem prefix_three_halves_bound_m (I : ReducedInput) {k : Nat}
    (hk : k ≤ I.a + I.t) (hcost : ∀ i : Fin (I.a + I.t), i.val < k → (3 : Rat) / 2 ≤ I.adjCost i) :
    5 * k ≤ 4 * I.m := by
  have hsplit := finSum_split hk I.adjCost
  have hfirst : (k : Rat) * ((3 : Rat) / 2) ≤ finSum (fun i : Fin k => I.adjCost ⟨i.val, by omega⟩) := by
    have := finSum_le (fun i : Fin k => hcost ⟨i.val, by omega⟩ i.isLt)
    rwa [finSum_const] at this
  have hsecond : ((I.a + I.t - k : Nat) : Rat) * ((2 : Rat) / 3) ≤
      finSum (fun i : Fin (I.a + I.t - k) => I.adjCost ⟨k + i.val, by omega⟩) := by
    have := finSum_le (fun i : Fin (I.a + I.t - k) => I.adjCost_ge_two_thirds ⟨k + i.val, by omega⟩)
    rwa [finSum_const] at this
  have hsum : (k : Rat) * ((3 : Rat) / 2) + ((I.a + I.t - k : Nat) : Rat) * ((2 : Rat) / 3) ≤
      finSum I.adjCost := by
    rw [hsplit]; exact rat_add_le_add hfirst hsecond
  have hbq_nn : (0 : Rat) ≤ I.beta * (I.q : Rat) :=
    Rat.mul_nonneg I.beta_nonneg Rat.natCast_nonneg
  have hle2a : finSum I.adjCost ≤ 2 * (I.a : Rat) := by
    have h0 := (Rat.add_le_add_left (c := finSum I.adjCost)).mpr hbq_nn
    rw [Rat.add_zero] at h0
    exact Rat.le_trans h0 I.hbudget'
  have hcomb := Rat.le_trans hsum hle2a
  have hmul := Rat.mul_le_mul_of_nonneg_right hcomb (by decide : (0 : Rat) ≤ 6)
  rw [Rat.add_mul] at hmul
  have h32 : (k : Rat) * ((3 : Rat) / 2) * 6 = 9 * (k : Rat) := by
    rw [Rat.mul_assoc, rat_three_halves_mul_six, Rat.mul_comm]
  have h23 : ((I.a + I.t - k : Nat) : Rat) * ((2 : Rat) / 3) * 6 =
      4 * ((I.a + I.t - k : Nat) : Rat) := by
    rw [Rat.mul_assoc, rat_two_thirds_mul_six, Rat.mul_comm]
  have h12 : 2 * (I.a : Rat) * 6 = 12 * (I.a : Rat) := by
    have h26 : (2 : Rat) * 6 = 12 := by
      change ((2 : Nat) : Rat) * ((6 : Nat) : Rat) = ((12 : Nat) : Rat)
      rw [← Rat.natCast_mul]
    rw [rat_mul_right_comm, h26]
  rw [h32, h23, h12] at hmul
  have hnat : 9 * k + 4 * (I.a + I.t - k) ≤ 12 * I.a := by
    have hcast : ((9 * k + 4 * (I.a + I.t - k) : Nat) : Rat) ≤ ((12 * I.a : Nat) : Rat) := by
      simpa [Rat.natCast_add, Rat.natCast_mul] using hmul
    exact_mod_cast hcast
  have ht := I.ht_le
  unfold m
  omega

theorem dedLen_bound_m (I : ReducedInput) : 5 * I.dedLen ≤ 4 * I.m :=
  I.prefix_three_halves_bound_m I.hded_le (fun i hi => I.adjCost_ded_ge_three_halves i hi)

theorem u_bound_m (I : ReducedInput) : 5 * I.u ≤ 4 * I.m := by
  have hu : I.u < I.a := I.u_lt_a
  refine I.prefix_three_halves_bound_m (by omega) (fun i hi => ?_)
  have hex := I.urgent_cost_ge_exact i hi
  have hnn : (0 : Rat) ≤ (I.a : Rat) / (2 * ((I.D + I.a : Nat) : Rat)) :=
    rat_div_nonneg Rat.natCast_nonneg
      (Rat.mul_pos (by decide) (rat_natCast_pos (by have := I.hD_pos; omega)))
  have h0 := (Rat.add_le_add_left (c := (3 : Rat) / 2)).mpr hnn
  rw [Rat.add_zero] at h0
  exact Rat.le_trans h0 hex

/-! ## 4. Witness ratio and master inequality (eq. (5)) -/

private theorem adjCost_ge_witness_ratio (I : ReducedInput) (ha : I.a < 2 * I.t)
    {y : Nat} (hy : y ≤ I.t - I.C) (hwit : I.dAt (I.A + y - 1) ≤ 2 * I.D + I.u + y)
    (i : Fin (I.a + I.t)) (hi : i.val < I.A + y) :
    (2 * (I.D : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) ≤ I.adjCost i := by
  have hD_pos : 0 < I.D := I.hD_pos
  have hAy : I.A + y ≤ I.a + I.t := I.A_add_y_le_at ha hy
  have hden_pos : 0 < 2 * I.D + I.u + y := by omega
  by_cases hded : i.val < I.dedLen
  · have h32 := I.adjCost_ded_ge_three_halves i hded
    have hle1 : (2 * (I.D : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) ≤ 1 := by
      have hcast : ((2 * I.D : Nat) : Rat) / ((2 * I.D + I.u + y : Nat) : Rat) ≤ 1 :=
        rat_div_nat_le_one hden_pos (by omega)
      simpa [Rat.natCast_mul] using hcast
    exact Rat.le_trans hle1 (Rat.le_trans rat_one_le_three_halves h32)
  · have hratio := I.adjCost_ge_ratio i (by omega)
    have hd_le : I.dVal i ≤ 2 * I.D + I.u + y := by
      have h1 : I.dAt i.val ≤ I.dAt (I.A + y - 1) :=
        I.dAt_sorted (by omega) (by omega)
      have heq : I.dAt i.val = I.dVal i := by unfold dAt; rw [dite_eq_left i.isLt]
      rw [heq] at h1
      exact Nat.le_trans h1 hwit
    have h2D_nn : (0 : Rat) ≤ 2 * (I.D : Rat) :=
      Rat.mul_nonneg (by decide) Rat.natCast_nonneg
    have hdiv := rat_div_le_div_of_le_right h2D_nn (rat_natCast_pos (I.hd_pos i)) (rat_natCast_le hd_le)
    exact Rat.le_trans hdiv hratio

theorem witness_ratio_le (I : ReducedInput) (ha : I.a < 2 * I.t) (_hP : 0 < I.P)
    {y : Nat} (hy : y ≤ I.t - I.C) (hwit : I.dAt (I.A + y - 1) ≤ 2 * I.D + I.u + y) :
    ((I.A + y : Nat) : Rat) / ((2 * I.D + I.u + y : Nat) : Rat) ≤ (I.a : Rat) / (I.D : Rat) := by
  have hAy : I.A + y ≤ I.a + I.t := I.A_add_y_le_at ha hy
  have hD_pos : 0 < I.D := I.hD_pos
  have hden_pos : (0 : Rat) < ((2 * I.D + I.u + y : Nat) : Rat) := rat_natCast_pos (by omega)
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have hsplit := finSum_split hAy I.adjCost
  have hfirst : ((I.A + y : Nat) : Rat) * ((2 * (I.D : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat)) ≤
      finSum (fun i : Fin (I.A + y) => I.adjCost ⟨i.val, by omega⟩) := by
    have := finSum_le (fun i : Fin (I.A + y) =>
      I.adjCost_ge_witness_ratio ha hy hwit ⟨i.val, by omega⟩ i.isLt)
    rwa [finSum_const] at this
  have hrest_nn : (0 : Rat) ≤
      finSum (fun i : Fin (I.a + I.t - (I.A + y)) => I.adjCost ⟨I.A + y + i.val, by omega⟩) :=
    finSum_nonneg (fun i =>
      Rat.le_trans rat_two_thirds_nonneg (I.adjCost_ge_two_thirds _))
  have hsum_le : ((I.A + y : Nat) : Rat) * ((2 * (I.D : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat)) ≤
      2 * (I.a : Rat) := by
    have h1 : finSum (fun i : Fin (I.A + y) => I.adjCost ⟨i.val, by omega⟩) ≤ finSum I.adjCost := by
      rw [hsplit]
      have h0 := (Rat.add_le_add_left (c := finSum (fun i : Fin (I.A + y) => I.adjCost ⟨i.val, by omega⟩))).mpr hrest_nn
      rwa [Rat.add_zero] at h0
    have hbq_nn : (0 : Rat) ≤ I.beta * (I.q : Rat) :=
      Rat.mul_nonneg I.beta_nonneg Rat.natCast_nonneg
    have h2 : finSum I.adjCost ≤ 2 * (I.a : Rat) := by
      have h0 := (Rat.add_le_add_left (c := finSum I.adjCost)).mpr hbq_nn
      rw [Rat.add_zero] at h0
      exact Rat.le_trans h0 I.hbudget'
    exact Rat.le_trans hfirst (Rat.le_trans h1 h2)
  have hmul := Rat.mul_le_mul_of_nonneg_right hsum_le (Rat.le_of_lt hden_pos)
  have hden_ne : ((2 * I.D + I.u + y : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  have hl : ((I.A + y : Nat) : Rat) * ((2 * (I.D : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat)) *
      ((2 * I.D + I.u + y : Nat) : Rat) = 2 * (((I.A + y : Nat) : Rat) * (I.D : Rat)) := by
    rw [Rat.mul_assoc, rat_div_mul_cancel hden_ne, ← Rat.mul_assoc,
        Rat.mul_comm ((I.A + y : Nat) : Rat) 2, Rat.mul_assoc]
  rw [hl, Rat.mul_assoc 2 (I.a : Rat)] at hmul
  have h2_pos : (0 : Rat) < 2 := by decide
  have hstep : ((I.A + y : Nat) : Rat) * (I.D : Rat) ≤ (I.a : Rat) * ((2 * I.D + I.u + y : Nat) : Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_left hmul (Rat.le_of_lt (Rat.inv_pos.mpr h2_pos))
    have h2_ne : (2 : Rat) ≠ 0 := by decide
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2_ne, Rat.one_mul,
         ← Rat.mul_assoc, Rat.inv_mul_cancel _ h2_ne, Rat.one_mul] at h
  rw [rat_div_le_iff hden_pos, Rat.mul_comm ((I.a : Rat) / (I.D : Rat)),
      rat_mul_div_assoc, rat_le_div_iff hD_rpos]
  rwa [Rat.mul_comm ((2 * I.D + I.u + y : Nat) : Rat) (I.a : Rat)]

private theorem adjCost_ge_one_of_dVal_le_2D (I : ReducedInput) (i : Fin (I.a + I.t))
    (hd : I.dVal i ≤ 2 * I.D) : (1 : Rat) ≤ I.adjCost i := by
  by_cases hded : i.val < I.dedLen
  · exact Rat.le_trans rat_one_le_three_halves (I.adjCost_ded_ge_three_halves i hded)
  · have hratio := I.adjCost_ge_ratio i (by omega)
    have hd_pos : (0 : Rat) < (I.dVal i : Rat) := rat_natCast_pos (I.hd_pos i)
    have h1 : (1 : Rat) ≤ (2 * (I.D : Rat)) / (I.dVal i : Rat) := by
      rw [rat_le_div_iff hd_pos, Rat.one_mul]
      have hcast : (I.dVal i : Rat) ≤ ((2 * I.D : Nat) : Rat) := rat_natCast_le hd
      simpa [Rat.natCast_mul] using hcast
    exact Rat.le_trans h1 hratio

private theorem Lcost_eq_zero_of_dVal_gt_2D (I : ReducedInput) (i : Fin (I.a + I.t))
    (hd : 2 * I.D < I.dVal i) : I.Lcost i = 0 := by
  have hnot_ded : ¬ (i.val < I.dedLen) := by
    intro hded
    have h1 := I.hded_d i hded
    have h2 := I.hded_bound
    have h3 := I.h4a_le_D
    omega
  have hcost_le_one : I.adjCost i ≤ 1 := by
    unfold adjCost
    rw [ite_eq_right hnot_ded]
    have hd_pos : (0 : Rat) < (I.dVal i : Rat) := rat_natCast_pos (I.hd_pos i)
    have h1 : (2 * (I.D : Rat)) / (I.dVal i : Rat) ≤ 1 := by
      rw [rat_div_le_iff hd_pos, Rat.one_mul]
      have hcast : ((2 * I.D : Nat) : Rat) ≤ (I.dVal i : Rat) := rat_natCast_le (by omega)
      simpa [Rat.natCast_mul] using hcast
    simp only [max, Max.max]
    split
    · exact rat_two_thirds_le_one
    · exact h1
  unfold Lcost
  have hsub_le : I.adjCost i - 1 ≤ 0 := by
    have h := rat_sub_le_sub_right hcost_le_one 1
    rwa [rat_sub_self_zero] at h
  exact rat_max_eq_right hsub_le

/-- Raw (non-subtracted) master inequality (eq. (5)) with explicit tail excess.
Avoids `Nat` subtraction in `G = m - P`, so it can be used to prove `P ≤ m` first. -/
theorem master_ineq_eq5_raw (I : ReducedInput) (ha : I.a < 2 * I.t)
    {y : Nat} (hy : y ≤ I.t - I.C) (hwit : I.dAt (I.A + y - 1) ≤ 2 * I.D + I.u + y) :
    finSum (fun i : Fin I.A => I.LcostAt i.val)
      + finSum (fun i : Fin (I.t - I.C - y) =>
          I.adjCost ⟨I.A + y + i.val, by have := I.C_le_t ha; unfold A; omega⟩ - (2 : Rat) / 3)
      + I.beta * (I.q : Rat)
      + ((I.P + I.H + y : Nat) : Rat) / 3
    ≤ (I.m : Rat) / 3
      + (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
          ((2 * I.D + I.u + y : Nat) : Rat) := by
  have hD_pos : 0 < I.D := I.hD_pos
  have hC_le_t : I.C ≤ I.t := I.C_le_t ha
  have hA_le_at : I.A ≤ I.a + I.t := I.A_le_at ha
  have hAy_le_at : I.A + y ≤ I.a + I.t := I.A_add_y_le_at ha hy
  have hnP_le_A : I.nPlus ≤ I.A := I.nPlus_le_A
  let qErr : Rat := ((I.u + y : Nat) : Rat) / ((2 * I.D + I.u + y : Nat) : Rat)
  have h1sub : 1 - qErr = (2 * (I.D : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) := by
    have h := rat_one_sub_div_eq (a := 2 * I.D) (b := I.u + y) (by omega)
    have hadd : 2 * I.D + (I.u + y) = 2 * I.D + I.u + y := by omega
    rw [hadd] at h
    simpa [qErr, Rat.natCast_mul] using h
  have hsplit_top := finSum_split hAy_le_at I.adjCost
  have hsplit_Ay := finSum_split (by omega : I.A ≤ I.A + y)
    (fun i : Fin (I.A + y) => I.adjCost ⟨i.val, by omega⟩)
  have hsplit_A := finSum_split hnP_le_A
    (fun i : Fin I.A => I.adjCost ⟨i.val, by omega⟩)
  -- Piece 1: `0 .. nPlus - 1`
  have hp1 : (I.nPlus : Rat) + finSum (fun i : Fin I.nPlus => I.LcostAt i.val) ≤
      finSum (fun i : Fin I.nPlus => I.adjCost ⟨i.val, by omega⟩) := by
    have hconst : (I.nPlus : Rat) = finSum (fun _ : Fin I.nPlus => (1 : Rat)) := by
      rw [finSum_const, Rat.mul_one]
    rw [hconst, ← finSum_add]
    apply finSum_le
    intro i
    have hd_le : I.dVal ⟨i.val, by omega⟩ ≤ 2 * I.D := by
      have hiff := (I.nPlus_iff ha i.val (by omega)).mpr i.isLt
      unfold dAt at hiff; rwa [dite_eq_left (by omega)] at hiff
    have h1 := I.adjCost_ge_one_of_dVal_le_2D ⟨i.val, by omega⟩ hd_le
    have hL : I.LcostAt i.val = I.adjCost ⟨i.val, by omega⟩ - 1 := by
      unfold LcostAt Lcost
      rw [dite_eq_left (by omega)]
      have hnn : (0 : Rat) ≤ I.adjCost ⟨i.val, by omega⟩ - 1 := by
        have h := rat_sub_le_sub_right h1 1
        rwa [rat_sub_self_zero] at h
      exact rat_max_eq_left hnn
    rw [hL, Rat.add_comm, rat_sub_add_cancel]
    exact Rat.le_refl
  -- Piece 2: `nPlus .. A - 1`
  have hp2 : ((I.A - I.nPlus : Nat) : Rat) * (1 - qErr) +
      finSum (fun i : Fin (I.A - I.nPlus) => I.LcostAt (I.nPlus + i.val)) ≤
      finSum (fun i : Fin (I.A - I.nPlus) => I.adjCost ⟨I.nPlus + i.val, by omega⟩) := by
    have hzero : finSum (fun i : Fin (I.A - I.nPlus) => I.LcostAt (I.nPlus + i.val)) = 0 := by
      have h0 : (0 : Rat) = finSum (fun _ : Fin (I.A - I.nPlus) => (0 : Rat)) := by
        rw [finSum_const, Rat.mul_zero]
      rw [h0]; congr 1; funext i
      unfold LcostAt; rw [dite_eq_left (by omega)]
      have hd_gt : 2 * I.D < I.dVal ⟨I.nPlus + i.val, by omega⟩ := by
        have hnot : ¬ (I.nPlus + i.val < I.nPlus) := by omega
        have hiff := I.nPlus_iff ha (I.nPlus + i.val) (by omega)
        have hnd : ¬ (I.dAt (I.nPlus + i.val) ≤ 2 * I.D) := fun h => hnot (hiff.mp h)
        unfold dAt at hnd; rw [dite_eq_left (by omega)] at hnd; omega
      exact I.Lcost_eq_zero_of_dVal_gt_2D ⟨I.nPlus + i.val, by omega⟩ hd_gt
    rw [hzero, Rat.add_zero, ← finSum_const]
    apply finSum_le
    intro i
    rw [h1sub]
    exact I.adjCost_ge_witness_ratio ha hy hwit ⟨I.nPlus + i.val, by omega⟩ (by dsimp only; omega)
  -- Piece 3: `A .. A + y - 1`
  have hp3 : (y : Rat) * (1 - qErr) ≤
      finSum (fun i : Fin (I.A + y - I.A) => I.adjCost ⟨I.A + i.val, by omega⟩) := by
    have hlen : I.A + y - I.A = y := by omega
    have hrhs : finSum (fun i : Fin (I.A + y - I.A) => I.adjCost ⟨I.A + i.val, by omega⟩) =
        finSum (fun i : Fin y => I.adjCost ⟨I.A + i.val, by omega⟩) :=
      finSum_congr_len hlen (fun _ => rfl)
    rw [hrhs, ← finSum_const]
    apply finSum_le
    intro i
    rw [h1sub]
    exact I.adjCost_ge_witness_ratio ha hy hwit ⟨I.A + i.val, by omega⟩ (by dsimp only; omega)
  -- Piece 4: `A + y .. a + t - 1`
  let tailSum : Rat := finSum (fun i : Fin (I.t - I.C - y) =>
    I.adjCost ⟨I.A + y + i.val, by unfold A; omega⟩ - (2 : Rat) / 3)
  have hp4 : ((I.t - I.C - y : Nat) : Rat) * ((2 : Rat) / 3) + tailSum =
      finSum (fun i : Fin (I.a + I.t - (I.A + y)) => I.adjCost ⟨I.A + y + i.val, by omega⟩) := by
    have hlen : I.t - I.C - y = I.a + I.t - (I.A + y) := by unfold A; omega
    have hconst : ((I.t - I.C - y : Nat) : Rat) * ((2 : Rat) / 3) =
        finSum (fun _ : Fin (I.t - I.C - y) => (2 : Rat) / 3) := (finSum_const _ _).symm
    rw [hconst, ← finSum_add]
    exact finSum_congr_len hlen (fun i => by
      dsimp only
      rw [Rat.add_comm, rat_sub_add_cancel])
  -- Combine pieces 1 + 2 + 3
  have hLsplit : finSum (fun i : Fin I.A => I.LcostAt i.val) =
      finSum (fun i : Fin I.nPlus => I.LcostAt i.val) +
      finSum (fun i : Fin (I.A - I.nPlus) => I.LcostAt (I.nPlus + i.val)) :=
    finSum_split hnP_le_A (fun i : Fin I.A => I.LcostAt i.val)
  have h123 : finSum (fun i : Fin I.A => I.LcostAt i.val) +
      (((I.A + y : Nat) : Rat) - ((I.A + y - I.nPlus : Nat) : Rat) * qErr) ≤
      finSum (fun i : Fin (I.A + y) => I.adjCost ⟨i.val, by omega⟩) := by
    have halg : (I.nPlus : Rat) + ((I.A - I.nPlus : Nat) : Rat) * (1 - qErr) + (y : Rat) * (1 - qErr) =
        ((I.A + y : Nat) : Rat) - ((I.A + y - I.nPlus : Nat) : Rat) * qErr := by
      have hcomb1 : ((I.A - I.nPlus : Nat) : Rat) * (1 - qErr) + (y : Rat) * (1 - qErr) =
          ((I.A + y - I.nPlus : Nat) : Rat) * (1 - qErr) := by
        rw [← Rat.add_mul, ← Rat.natCast_add]
        congr 2; omega
      rw [Rat.add_assoc, hcomb1, rat_mul_sub, Rat.mul_one, rat_add_sub_assoc, ← Rat.natCast_add]
      congr 2; omega
    have hsum123 : ((I.nPlus : Rat) + finSum (fun i : Fin I.nPlus => I.LcostAt i.val)) +
        (((I.A - I.nPlus : Nat) : Rat) * (1 - qErr) +
          finSum (fun i : Fin (I.A - I.nPlus) => I.LcostAt (I.nPlus + i.val))) +
        (y : Rat) * (1 - qErr) ≤
        finSum (fun i : Fin (I.A + y) => I.adjCost ⟨i.val, by omega⟩) := by
      rw [hsplit_Ay, hsplit_A]
      exact rat_add_le_add (rat_add_le_add hp1 hp2) hp3
    have hrearr : ((I.nPlus : Rat) + finSum (fun i : Fin I.nPlus => I.LcostAt i.val)) +
        (((I.A - I.nPlus : Nat) : Rat) * (1 - qErr) +
          finSum (fun i : Fin (I.A - I.nPlus) => I.LcostAt (I.nPlus + i.val))) +
        (y : Rat) * (1 - qErr) =
        finSum (fun i : Fin I.A => I.LcostAt i.val) +
        (((I.A + y : Nat) : Rat) - ((I.A + y - I.nPlus : Nat) : Rat) * qErr) := by
      rw [hLsplit, ← halg]
      have hstep : ∀ a b c d e : Rat, (a + b) + (c + d) + e = (b + d) + (a + c + e) := by
        intro a b c d e
        rw [Rat.add_comm a b, Rat.add_assoc b a (c + d), ← Rat.add_assoc a c d,
            Rat.add_comm (a + c) d, ← Rat.add_assoc b d (a + c), Rat.add_assoc (b + d) (a + c) e]
      exact hstep _ _ _ _ _
    rwa [hrearr] at hsum123
  -- Combine with piece 4 and budget
  have hbudget_comb : finSum (fun i : Fin I.A => I.LcostAt i.val) +
      (((I.A + y : Nat) : Rat) - ((I.A + y - I.nPlus : Nat) : Rat) * qErr) +
      (((I.t - I.C - y : Nat) : Rat) * ((2 : Rat) / 3) + tailSum) +
      I.beta * (I.q : Rat) ≤ 2 * (I.a : Rat) := by
    have htot : finSum (fun i : Fin I.A => I.LcostAt i.val) +
        (((I.A + y : Nat) : Rat) - ((I.A + y - I.nPlus : Nat) : Rat) * qErr) +
        (((I.t - I.C - y : Nat) : Rat) * ((2 : Rat) / 3) + tailSum) ≤ finSum I.adjCost := by
      rw [hsplit_top, hp4]
      exact (Rat.add_le_add_right (c := _)).mpr h123
    exact Rat.le_trans ((Rat.add_le_add_right (c := I.beta * (I.q : Rat))).mpr htot) I.hbudget'
  -- Exact Nat identity: `3 * (A + y) + 2 * (t - C - y) + m = 6 * a + (P + H + y)`
  have hnat_id : 3 * (I.A + y) + 2 * (I.t - I.C - y) + I.m = 6 * I.a + (I.P + I.H + y) := by
    have hCw := I.C_ge_w
    have ht := I.ht_le
    dsimp only [A, m, P, H, w] at hCw ⊢
    omega
  have hrat_id : ((I.A + y : Nat) : Rat) + ((I.t - I.C - y : Nat) : Rat) * ((2 : Rat) / 3) +
      (I.m : Rat) / 3 = 2 * (I.a : Rat) + ((I.P + I.H + y : Nat) : Rat) / 3 := by
    have h3_ne : (3 : Rat) ≠ 0 := by decide
    have hcast : ((3 * (I.A + y) + 2 * (I.t - I.C - y) + I.m : Nat) : Rat) =
        ((6 * I.a + (I.P + I.H + y) : Nat) : Rat) := by rw [hnat_id]
    have hdiv := congrArg (· / (3 : Rat)) hcast
    rw [Rat.natCast_add (3 * (I.A + y) + 2 * (I.t - I.C - y)) I.m,
        Rat.natCast_add (3 * (I.A + y)) (2 * (I.t - I.C - y)),
        Rat.natCast_add (6 * I.a) (I.P + I.H + y),
        Rat.natCast_mul 3 (I.A + y), Rat.natCast_mul 2 (I.t - I.C - y), Rat.natCast_mul 6 I.a,
        rat_add_div, rat_add_div, rat_add_div] at hdiv
    have ha1 : ((3 : Nat) : Rat) * ((I.A + y : Nat) : Rat) / 3 = ((I.A + y : Nat) : Rat) := by
      change (3 : Rat) * ((I.A + y : Nat) : Rat) / 3 = ((I.A + y : Nat) : Rat)
      rw [Rat.mul_comm, rat_mul_div_cancel_right h3_ne]
    have ha2 : ((2 : Nat) : Rat) * ((I.t - I.C - y : Nat) : Rat) / 3 =
        ((I.t - I.C - y : Nat) : Rat) * ((2 : Rat) / 3) := by
      change (2 : Rat) * ((I.t - I.C - y : Nat) : Rat) / 3 =
        ((I.t - I.C - y : Nat) : Rat) * ((2 : Rat) / 3)
      rw [Rat.mul_comm 2, ← rat_mul_div_assoc]
    have ha3 : ((6 : Nat) : Rat) * (I.a : Rat) / 3 = 2 * (I.a : Rat) := by
      change (6 : Rat) * (I.a : Rat) / 3 = 2 * (I.a : Rat)
      have h6 : (6 : Rat) = 2 * 3 := by
        change ((6 : Nat) : Rat) = ((2 : Nat) : Rat) * ((3 : Nat) : Rat)
        rw [← Rat.natCast_mul]
      rw [h6, rat_mul_right_comm, rat_mul_div_cancel_right h3_ne]
    rwa [ha1, ha2, ha3] at hdiv
  -- Add `(I.m : Rat) / 3 + err` to both sides and cancel `2 * (I.a : Rat)`.
  let err : Rat := ((I.A + y - I.nPlus : Nat) : Rat) * qErr
  have herr_eq : err = (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
      ((2 * I.D + I.u + y : Nat) : Rat) :=
    rat_mul_div_assoc _ _ _
  have hadd := (Rat.add_le_add_right (c := (I.m : Rat) / 3 + err)).mpr hbudget_comb
  have hre1 : ∀ L X E T S B M : Rat,
      L + (X - E) + (T + S) + B + (M + E) = (L + S + B) + (X + T + M) := by
    intro L X E T S B M
    have h1 : (X - E) + (T + S) = (X + T + S) - E := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc X (-E) (T + S),
          Rat.add_comm (-E) (T + S), ← Rat.add_assoc X (T + S) (-E), ← Rat.add_assoc X T S]
    have h2 : L + ((X + T + S) - E) + B + (M + E) = L + (X + T + S) + B + M := by
      rw [rat_add_sub_assoc, Rat.sub_eq_add_neg, Rat.add_assoc (L + (X + T + S)) (-E) B,
          Rat.add_comm (-E) B, ← Rat.add_assoc (L + (X + T + S)) B (-E),
          Rat.add_assoc (L + (X + T + S) + B) (-E) (M + E),
          Rat.add_comm M E, ← Rat.add_assoc (-E) E M, Rat.neg_add_cancel, Rat.zero_add]
    have h3 : L + (X + T + S) + B + M = (L + S + B) + (X + T + M) := by
      rw [← Rat.add_assoc L (X + T) S, Rat.add_assoc L (X + T) S, Rat.add_comm (X + T) S,
          ← Rat.add_assoc L S (X + T), Rat.add_assoc (L + S) (X + T) B, Rat.add_comm (X + T) B,
          ← Rat.add_assoc (L + S) B (X + T), Rat.add_assoc (L + S + B) (X + T) M]
    rw [Rat.add_assoc L (X - E) (T + S), h1, h2, h3]
  have hcancel : finSum (fun i : Fin I.A => I.LcostAt i.val) +
      (((I.A + y : Nat) : Rat) - err) +
      (((I.t - I.C - y : Nat) : Rat) * ((2 : Rat) / 3) + tailSum) +
      I.beta * (I.q : Rat) + ((I.m : Rat) / 3 + err) =
      2 * (I.a : Rat) + (finSum (fun i : Fin I.A => I.LcostAt i.val) + tailSum +
        I.beta * (I.q : Rat) + ((I.P + I.H + y : Nat) : Rat) / 3) := by
    rw [hre1, hrat_id]
    have hre2 : ∀ a b c : Rat, a + (b + c) = b + (a + c) := by
      intro a b c; rw [← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc]
    exact hre2 _ _ _
  rw [hcancel] at hadd
  have hfinal := (Rat.add_le_add_left (c := 2 * (I.a : Rat))).mp hadd
  rwa [herr_eq] at hfinal

/-! ## 5. Consequences (eq. (6) and structural bounds for `a < 2t`) -/

private theorem half_D_count_bound (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) :
    ((((List.range I.A).filter (fun k => decide (2 * I.sAt k < I.D))).length + I.P + I.H : Nat) : Rat) +
      3 * I.beta * (I.q : Rat) ≤ (I.m : Rat) := by
  rcases I.exists_C_witness ha hP with ⟨y, hy, _, _, hwit⟩
  have hraw := I.master_ineq_eq5_raw ha hy hwit
  have hA_le_at := I.A_le_at ha
  have hD_pos : 0 < I.D := I.hD_pos
  have h4a : 4 * I.a ≤ I.D := I.h4a_le_D
  let K : Nat := ((List.range I.A).filter (fun k => decide (2 * I.sAt k < I.D))).length
  have hK_le_A : K ≤ I.A := filter_range_length_le I.A _
  have hK_iff : ∀ k, k < I.A → (2 * I.sAt k < I.D ↔ k < K) := by
    intro k hk
    have hanti : ∀ x z, x ≤ z → z < I.A →
        decide (2 * I.sAt z < I.D) = true → decide (2 * I.sAt x < I.D) = true := by
      intro x z hxz _ hz
      rw [decide_eq_true_eq] at hz ⊢
      have := I.sAt_sorted hxz
      omega
    have h := filter_range_antitone_iff I.A (fun k => decide (2 * I.sAt k < I.D)) hanti k hk
    rwa [decide_eq_true_eq] at h
  have hu_le_K : I.u ≤ K := by
    by_cases hu0 : I.u = 0
    · omega
    · have huA : I.u - 1 < I.A := by have := I.u_lt_a; unfold A; omega
      have hs : I.sAt (I.u - 1) < I.a := by
        unfold sAt; rw [dite_eq_left (by omega)]
        exact (I.s_lt_a_iff ⟨I.u - 1, by omega⟩).mpr (by dsimp only; omega)
      have h2s : 2 * I.sAt (I.u - 1) < I.D := by omega
      have hlt := (hK_iff (I.u - 1) huA).mp h2s
      omega
  have h43_sub : (4 : Rat) / 3 - 1 = (1 : Rat) / 3 := rat_four_thirds_sub_one
  -- Lower bound `finSum_{i < A} LcostAt i` by `K / 3 + u * (a / D)`.
  have hL_ge : (K : Rat) / 3 + (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) ≤
      finSum (fun i : Fin I.A => I.LcostAt i.val) := by
    have hsp1 := finSum_split hK_le_A (fun i : Fin I.A => I.LcostAt i.val)
    have hsp2 := finSum_split hu_le_K (fun i : Fin K => I.LcostAt i.val)
    have hpart1 : (I.u : Rat) * ((1 : Rat) / 3 + (I.a : Rat) / (I.D : Rat)) ≤
        finSum (fun i : Fin I.u => I.LcostAt i.val) := by
      rw [← finSum_const]
      apply finSum_le
      intro i
      unfold LcostAt; rw [dite_eq_left (by have := I.u_lt_a; omega)]
      have hurg := I.urgent_cost_ge ⟨i.val, by have := I.u_lt_a; omega⟩ i.isLt
      have hsub := rat_sub_le_sub_right hurg 1
      have heq : (4 : Rat) / 3 + (I.a : Rat) / (I.D : Rat) - 1 =
          (1 : Rat) / 3 + (I.a : Rat) / (I.D : Rat) := by
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm ((I.a : Rat) / (I.D : Rat)) (-1),
            ← Rat.add_assoc, ← Rat.sub_eq_add_neg, h43_sub]
      rw [heq] at hsub
      exact Rat.le_trans hsub (I.Lcost_ge_sub_one _)
    have hpart2 : ((K - I.u : Nat) : Rat) * ((1 : Rat) / 3) ≤
        finSum (fun i : Fin (K - I.u) => I.LcostAt (I.u + i.val)) := by
      rw [← finSum_const]
      apply finSum_le
      intro i
      unfold LcostAt; rw [dite_eq_left (by omega)]
      have h2s : 2 * I.s ⟨I.u + i.val, by omega⟩ < I.D := by
        have h := (hK_iff (I.u + i.val) (by omega)).mpr (by omega)
        unfold sAt at h; rwa [dite_eq_left (by omega)] at h
      have hgt := Rat.le_of_lt (I.s_lt_half_D_cost_gt ⟨I.u + i.val, by omega⟩ h2s)
      have hsub := rat_sub_le_sub_right hgt 1
      rw [h43_sub] at hsub
      exact Rat.le_trans hsub (I.Lcost_ge_sub_one _)
    have hpart3 : (0 : Rat) ≤ finSum (fun i : Fin (I.A - K) => I.LcostAt (K + i.val)) :=
      finSum_nonneg (fun i => I.LcostAt_nonneg _)
    have hcomb := rat_add_le_add (rat_add_le_add hpart1 hpart2) hpart3
    rw [← hsp2, ← hsp1] at hcomb
    have hre : (I.u : Rat) * ((1 : Rat) / 3 + (I.a : Rat) / (I.D : Rat)) +
        ((K - I.u : Nat) : Rat) * ((1 : Rat) / 3) + 0 =
        (K : Rat) / 3 + (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) := by
      rw [Rat.add_zero, Rat.mul_add, Rat.add_assoc,
          Rat.add_comm ((I.u : Rat) * ((I.a : Rat) / (I.D : Rat))),
          ← Rat.add_assoc, ← Rat.add_mul, ← Rat.natCast_add, Nat.add_sub_of_le hu_le_K,
          rat_mul_div_assoc, Rat.mul_one]
    rwa [hre] at hcomb
  -- Tail sum is nonnegative
  have htail_nn : (0 : Rat) ≤ finSum (fun i : Fin (I.t - I.C - y) =>
      I.adjCost ⟨I.A + y + i.val, by have := I.C_le_t ha; unfold A; omega⟩ - (2 : Rat) / 3) :=
    finSum_nonneg (fun i => by
      have h := rat_sub_le_sub_right (I.adjCost_ge_two_thirds ⟨I.A + y + i.val, by have := I.C_le_t ha; unfold A; omega⟩) ((2 : Rat) / 3)
      rwa [rat_sub_self_zero] at h)
  -- Error term bound `≤ u * (a / D) + y / 3`
  have herr_le : (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
      ((2 * I.D + I.u + y : Nat) : Rat) ≤
      (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3 := by
    have hden_pos : (0 : Rat) < ((2 * I.D + I.u + y : Nat) : Rat) := rat_natCast_pos (by omega)
    have h1 : (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
        ((2 * I.D + I.u + y : Nat) : Rat) ≤
        (((I.A + y : Nat) : Rat) * ((I.u + y : Nat) : Rat)) / ((2 * I.D + I.u + y : Nat) : Rat) := by
      apply rat_div_le_div_of_le_left hden_pos
      exact Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (Nat.sub_le _ _)) Rat.natCast_nonneg
    have h2 : (((I.A + y : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
        ((2 * I.D + I.u + y : Nat) : Rat) ≤
        ((I.a : Rat) / (I.D : Rat)) * ((I.u + y : Nat) : Rat) := by
      rw [Rat.mul_comm ((I.A + y : Nat) : Rat), ← rat_mul_div_assoc, Rat.mul_comm ((I.u + y : Nat) : Rat)]
      exact Rat.mul_le_mul_of_nonneg_right (I.witness_ratio_le ha hP hy hwit) Rat.natCast_nonneg
    have h3 : ((I.a : Rat) / (I.D : Rat)) * ((I.u + y : Nat) : Rat) ≤
        (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3 := by
      rw [Rat.natCast_add, Rat.mul_add, Rat.mul_comm ((I.a : Rat) / (I.D : Rat)) (I.u : Rat)]
      apply (Rat.add_le_add_left (c := (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)))).mpr
      have haD_le : (I.a : Rat) / (I.D : Rat) ≤ (1 : Rat) / 3 := by
        rw [rat_div_le_iff (rat_natCast_pos hD_pos), Rat.mul_comm ((1 : Rat) / 3),
            rat_mul_div_assoc, Rat.mul_one, rat_le_div_iff (by decide : (0 : Rat) < 3)]
        have hcast : ((I.a * 3 : Nat) : Rat) ≤ (I.D : Rat) := rat_natCast_le (by omega)
        simpa [Rat.natCast_mul] using hcast
      have hm := Rat.mul_le_mul_of_nonneg_right haD_le (Rat.natCast_nonneg (a := y))
      rwa [Rat.mul_comm ((1 : Rat) / 3), rat_mul_div_assoc, Rat.mul_one] at hm
    exact Rat.le_trans h1 (Rat.le_trans h2 h3)
  -- Put everything together
  have hLHS : ((K : Rat) / 3 + (I.u : Rat) * ((I.a : Rat) / (I.D : Rat))) + 0 +
      I.beta * (I.q : Rat) + ((I.P + I.H + y : Nat) : Rat) / 3 ≤
      (I.m : Rat) / 3 + ((I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3) := by
    have hstep1 := rat_add_le_add hL_ge htail_nn
    have hstep2 := (Rat.add_le_add_right (c := I.beta * (I.q : Rat))).mpr hstep1
    have hstep3 := (Rat.add_le_add_right (c := ((I.P + I.H + y : Nat) : Rat) / 3)).mpr hstep2
    have hstep4 := (Rat.add_le_add_left (c := (I.m : Rat) / 3)).mpr herr_le
    exact Rat.le_trans hstep3 (Rat.le_trans hraw hstep4)
  -- Cancel `u * (a / D)` and `y / 3`
  have hPHy : ((I.P + I.H + y : Nat) : Rat) / 3 = ((I.P + I.H : Nat) : Rat) / 3 + (y : Rat) / 3 := by
    rw [Rat.natCast_add, rat_add_div]
  rw [Rat.add_zero, hPHy] at hLHS
  have hclean : (((K + I.P + I.H : Nat) : Rat) / 3 + I.beta * (I.q : Rat)) +
      ((I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3) ≤
      (I.m : Rat) / 3 + ((I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3) := by
    have hl : (K : Rat) / 3 + (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + I.beta * (I.q : Rat) +
        (((I.P + I.H : Nat) : Rat) / 3 + (y : Rat) / 3) =
        (((K + I.P + I.H : Nat) : Rat) / 3 + I.beta * (I.q : Rat)) +
        ((I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3) := by
      have hKPH : ((K + I.P + I.H : Nat) : Rat) / 3 =
          (K : Rat) / 3 + ((I.P + I.H : Nat) : Rat) / 3 := by
        rw [Nat.add_assoc, Rat.natCast_add, rat_add_div]
      rw [hKPH]
      have hre : ∀ a b c d e : Rat, a + b + c + (d + e) = (a + d + c) + (b + e) := by
        intro a b c d e
        rw [← Rat.add_assoc (a + b + c) d e, Rat.add_assoc (a + b) c d, Rat.add_comm c d,
            ← Rat.add_assoc (a + b) d c, Rat.add_assoc a b d, Rat.add_comm b d,
            ← Rat.add_assoc a d b, Rat.add_assoc (a + d) b c, Rat.add_comm b c,
            ← Rat.add_assoc (a + d) c b, Rat.add_assoc (a + d + c) b e]
      exact hre _ _ _ _ _
    rwa [hl] at hLHS
  have hcancel := (Rat.add_le_add_right (c := (I.u : Rat) * ((I.a : Rat) / (I.D : Rat)) + (y : Rat) / 3)).mp hclean
  have hmul3 := Rat.mul_le_mul_of_nonneg_left hcancel (by decide : (0 : Rat) ≤ 3)
  have h3_ne : (3 : Rat) ≠ 0 := by decide
  rw [Rat.mul_add, rat_mul_div_cancel h3_ne, rat_mul_div_cancel h3_ne, ← Rat.mul_assoc] at hmul3
  exact hmul3

theorem P_le_m (I : ReducedInput) (ha : I.a < 2 * I.t) : I.P ≤ I.m := by
  by_cases hP : 0 < I.P
  · have h := I.half_D_count_bound ha hP
    have hnn : (0 : Rat) ≤ 3 * I.beta * (I.q : Rat) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) I.beta_nonneg) Rat.natCast_nonneg
    have h1 : ((((List.range I.A).filter (fun k => decide (2 * I.sAt k < I.D))).length + I.P + I.H : Nat) : Rat) ≤
        (I.m : Rat) := by
      have h0 := (Rat.add_le_add_left (c := ((((List.range I.A).filter (fun k => decide (2 * I.sAt k < I.D))).length + I.P + I.H : Nat) : Rat))).mpr hnn
      rw [Rat.add_zero] at h0
      exact Rat.le_trans h0 h
    have hnat : ((List.range I.A).filter (fun k => decide (2 * I.sAt k < I.D))).length + I.P + I.H ≤ I.m := by
      exact_mod_cast h1
    omega
  · omega

/-- Full master inequality (eq. (5)) including the nonnegative tail excess sum. -/
theorem master_ineq_eq5_full (I : ReducedInput) (ha : I.a < 2 * I.t) (_hP : 0 < I.P)
    {y : Nat} (hy : y ≤ I.t - I.C) (hwit : I.dAt (I.A + y - 1) ≤ 2 * I.D + I.u + y) :
    finSum (fun i : Fin I.A => I.LcostAt i.val)
      + finSum (fun i : Fin (I.t - I.C - y) =>
          I.adjCost ⟨I.A + y + i.val, by have := I.C_le_t ha; unfold A; omega⟩ - (2 : Rat) / 3)
      + I.beta * (I.q : Rat)
      + ((I.H + y : Nat) : Rat) / 3
    ≤ (I.G : Rat) / 3
      + (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
          ((2 * I.D + I.u + y : Nat) : Rat) := by
  have hraw := I.master_ineq_eq5_raw ha hy hwit
  have hPm := I.P_le_m ha
  have hm_eq : (I.m : Rat) / 3 = (I.G : Rat) / 3 + (I.P : Rat) / 3 := by
    have hnat : I.m = I.G + I.P := by unfold G; omega
    rw [hnat, Rat.natCast_add, rat_add_div]
  have hPHy_eq : ((I.P + I.H + y : Nat) : Rat) / 3 =
      ((I.H + y : Nat) : Rat) / 3 + (I.P : Rat) / 3 := by
    have hnat : I.P + I.H + y = (I.H + y) + I.P := by omega
    rw [hnat, Rat.natCast_add, rat_add_div]
  rw [hm_eq, hPHy_eq] at hraw
  have hre : (I.G : Rat) / 3 + (I.P : Rat) / 3 +
      (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
        ((2 * I.D + I.u + y : Nat) : Rat) =
      ((I.G : Rat) / 3 + (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
        ((2 * I.D + I.u + y : Nat) : Rat)) + (I.P : Rat) / 3 := by
    rw [Rat.add_assoc, Rat.add_comm ((I.P : Rat) / 3), ← Rat.add_assoc]
  rw [hre, ← Rat.add_assoc] at hraw
  exact (Rat.add_le_add_right (c := (I.P : Rat) / 3)).mp hraw

/-- Master inequality (eq. (5)) dropping the nonnegative tail excess sum. -/
theorem master_ineq_eq5 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {y : Nat} (hy : y ≤ I.t - I.C) (hwit : I.dAt (I.A + y - 1) ≤ 2 * I.D + I.u + y) :
    finSum (fun i : Fin I.A => I.LcostAt i.val)
      + I.beta * (I.q : Rat)
      + ((I.H + y : Nat) : Rat) / 3
    ≤ (I.G : Rat) / 3
      + (((I.A + y - I.nPlus : Nat) : Rat) * ((I.u + y : Nat) : Rat)) /
          ((2 * I.D + I.u + y : Nat) : Rat) := by
  have hfull := I.master_ineq_eq5_full ha hP hy hwit
  have htail_nn : (0 : Rat) ≤ finSum (fun i : Fin (I.t - I.C - y) =>
      I.adjCost ⟨I.A + y + i.val, by have := I.C_le_t ha; unfold A; omega⟩ - (2 : Rat) / 3) :=
    finSum_nonneg (fun i => by
      have h := rat_sub_le_sub_right (I.adjCost_ge_two_thirds ⟨I.A + y + i.val, by have := I.C_le_t ha; unfold A; omega⟩) ((2 : Rat) / 3)
      rwa [rat_sub_self_zero] at h)
  have h0 := (Rat.add_le_add_left (c := finSum (fun i : Fin I.A => I.LcostAt i.val))).mpr htail_nn
  rw [Rat.add_zero] at h0
  have h1 := (Rat.add_le_add_right (c := I.beta * (I.q : Rat))).mpr h0
  have h2 := (Rat.add_le_add_right (c := ((I.H + y : Nat) : Rat) / 3)).mpr h1
  exact Rat.le_trans h2 hfull

theorem H_le_G_of_P_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) : I.H ≤ I.G := by
  have h := I.half_D_count_bound ha hP
  have hnn : (0 : Rat) ≤ 3 * I.beta * (I.q : Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) I.beta_nonneg) Rat.natCast_nonneg
  have h1 : ((((List.range I.A).filter (fun k => decide (2 * I.sAt k < I.D))).length + I.P + I.H : Nat) : Rat) ≤
      (I.m : Rat) := by
    have h0 := (Rat.add_le_add_left (c := ((((List.range I.A).filter (fun k => decide (2 * I.sAt k < I.D))).length + I.P + I.H : Nat) : Rat))).mpr hnn
    rw [Rat.add_zero] at h0
    exact Rat.le_trans h0 h
  have hnat : ((List.range I.A).filter (fun k => decide (2 * I.sAt k < I.D))).length + I.P + I.H ≤ I.m := by
    exact_mod_cast h1
  unfold G; omega

theorem C_add_H_le_t (I : ReducedInput) (ha : I.a < 2 * I.t) : I.C + I.H ≤ I.t := by
  by_cases hat : I.t ≤ I.a
  · have hH : I.H = 0 := by unfold H; omega
    have hC := I.C_le_t ha
    omega
  · have hw : I.w = 0 := by unfold w; omega
    have hCP : I.C = I.P := by unfold P; omega
    by_cases hP : 0 < I.P
    · have hHG := I.H_le_G_of_P_pos ha hP
      have hPm := I.P_le_m ha
      dsimp only [G, m, H, P, w] at hHG hPm ⊢
      omega
    · dsimp only [H] at *; omega

theorem G_add_H_eq (I : ReducedInput) (ha : I.a < 2 * I.t) : I.G + I.H = 3 * I.w + I.g := by
  have hPm := I.P_le_m ha
  have hCw := I.C_ge_w
  have hCH := I.C_add_H_le_t ha
  have ht := I.ht_le
  dsimp only [G, H, w, g, m, P] at *
  omega

theorem A_eq (I : ReducedInput) (ha : I.a < 2 * I.t) : I.A = I.G + 2 * I.P + I.H := by
  have hPm := I.P_le_m ha
  have hCw := I.C_ge_w
  have ht := I.ht_le
  dsimp only [A, G, P, H, m, w] at *
  omega

theorem R_eq (I : ReducedInput) (ha : I.a < 2 * I.t) : I.R = I.G + I.g + I.H + I.P := by
  have hPm := I.P_le_m ha
  have hCw := I.C_ge_w
  have hCH := I.C_add_H_le_t ha
  have ht := I.ht_le
  dsimp only [R, G, g, H, P, m, w] at *
  omega

theorem A_add_g_add_H_eq (I : ReducedInput) (ha : I.a < 2 * I.t) : I.A + I.g + I.H = I.a + I.t := by
  have hCH := I.C_add_H_le_t ha
  dsimp only [A, g] at *
  omega

theorem sAt_ge_half_D_after_G (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    {k : Nat} (hk1 : I.G ≤ k) (_hk2 : k < I.a + I.t) : I.D ≤ 2 * I.sAt k := by
  have h := I.half_D_count_bound ha hP
  have hnn : (0 : Rat) ≤ 3 * I.beta * (I.q : Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) I.beta_nonneg) Rat.natCast_nonneg
  let K : Nat := ((List.range I.A).filter (fun j => decide (2 * I.sAt j < I.D))).length
  have h1 : ((K + I.P + I.H : Nat) : Rat) ≤ (I.m : Rat) := by
    have h0 := (Rat.add_le_add_left (c := ((K + I.P + I.H : Nat) : Rat))).mpr hnn
    rw [Rat.add_zero] at h0
    exact Rat.le_trans h0 h
  have hnat : K + I.P + I.H ≤ I.m := by exact_mod_cast h1
  have hK_le_G : K ≤ I.G := by unfold G; omega
  have hG_lt_A : I.G < I.A := by have := I.A_eq ha; omega
  have hanti : ∀ x z, x ≤ z → z < I.A →
      decide (2 * I.sAt z < I.D) = true → decide (2 * I.sAt x < I.D) = true := by
    intro x z hxz _ hz
    rw [decide_eq_true_eq] at hz ⊢
    have := I.sAt_sorted hxz
    omega
  have hG_iff := filter_range_antitone_iff I.A (fun j => decide (2 * I.sAt j < I.D)) hanti I.G hG_lt_A
  rw [decide_eq_true_eq] at hG_iff
  have hG_ge : I.D ≤ 2 * I.sAt I.G := by
    by_cases hlt : 2 * I.sAt I.G < I.D
    · have := hG_iff.mp hlt; omega
    · omega
  have hs := I.sAt_sorted hk1
  omega

theorem dedLen_le_G_of_P_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) :
    I.dedLen ≤ I.G := by
  by_cases hd0 : I.dedLen = 0
  · omega
  · by_cases hlt : I.G < I.dedLen
    · have hG_lt_at : I.G < I.a + I.t := by have := I.hded_le; omega
      have hge := I.sAt_ge_half_D_after_G ha hP (Nat.le_refl I.G) hG_lt_at
      have hd_le := I.hded_d ⟨I.G, hG_lt_at⟩ hlt
      have h3ded := I.hded_bound
      have h4a := I.h4a_le_D
      have hsat : I.sAt I.G = I.s ⟨I.G, hG_lt_at⟩ := by unfold sAt; rw [dite_eq_left hG_lt_at]
      rw [hsat] at hge
      unfold s at hge
      omega
    · omega

theorem u_le_G (I : ReducedInput) (ha : I.a < 2 * I.t) : I.u ≤ I.G := by
  by_cases hP : 0 < I.P
  · by_cases hlt : I.G < I.u
    · have hG_lt_at : I.G < I.a + I.t := by have := I.u_lt_a; omega
      have hge := I.sAt_ge_half_D_after_G ha hP (Nat.le_refl I.G) hG_lt_at
      have hs_lt : I.s ⟨I.G, hG_lt_at⟩ < I.a := (I.s_lt_a_iff ⟨I.G, hG_lt_at⟩).mpr hlt
      have h4a := I.h4a_le_D
      have hsat : I.sAt I.G = I.s ⟨I.G, hG_lt_at⟩ := by unfold sAt; rw [dite_eq_left hG_lt_at]
      rw [hsat] at hge
      omega
    · omega
  · have hP0 : I.P = 0 := by omega
    have hu := I.u_bound_m
    unfold G; omega

theorem H_le_g (I : ReducedInput) (ha : I.a < 2 * I.t) : I.H ≤ I.g := by
  have hPm := I.P_le_m ha
  have hCw := I.C_ge_w
  have hCH := I.C_add_H_le_t ha
  have ht := I.ht_le
  dsimp only [H, g, P, m, w] at *
  omega

theorem R_le_two_a (I : ReducedInput) (_ha : I.a < 2 * I.t) : I.R ≤ 2 * I.a := by
  unfold R; omega

theorem two_R_le_D (I : ReducedInput) (ha : I.a < 2 * I.t) : 2 * I.R ≤ I.D := by
  have h1 := I.R_le_two_a ha
  have h2 := I.h4a_le_D
  omega

theorem two_w_add_P_le_a (I : ReducedInput) (ha : I.a < 2 * I.t) (hw : 0 < I.w) :
    2 * I.w + I.P ≤ I.a := by
  have hC := I.C_le_t ha
  have hCw := I.C_ge_w
  dsimp only [w, P] at *
  omega

theorem M_le_G (I : ReducedInput) : I.M ≤ I.G :=
  filter_range_length_le I.G _

theorem avail_guard_iff (I : ReducedInput) (k : Nat) (hk : k < I.G) :
    I.D ≤ 2 * I.sAt k ↔ I.G - I.M ≤ k := by
  unfold M
  have hmono : ∀ x y, x ≤ y → y < I.G →
      decide (I.D ≤ 2 * I.sAt x) = true → decide (I.D ≤ 2 * I.sAt y) = true := by
    intro x y hxy _ hx
    rw [decide_eq_true_eq] at hx ⊢
    have := I.sAt_sorted hxy
    omega
  have h := filter_range_monotone_iff I.G (fun j => decide (I.D ≤ 2 * I.sAt j)) hmono k hk
  rwa [decide_eq_true_eq] at h

theorem M_ge_eq6 (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) :
    (I.H : Rat) + 3 * I.beta * (I.q : Rat) ≤ (I.M : Rat) := by
  have h := I.half_D_count_bound ha hP
  let K : Nat := ((List.range I.A).filter (fun k => decide (2 * I.sAt k < I.D))).length
  have hK_le_G : K ≤ I.G := by
    have hnn : (0 : Rat) ≤ 3 * I.beta * (I.q : Rat) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) I.beta_nonneg) Rat.natCast_nonneg
    have h1 : ((K + I.P + I.H : Nat) : Rat) ≤ (I.m : Rat) := by
      have h0 := (Rat.add_le_add_left (c := ((K + I.P + I.H : Nat) : Rat))).mpr hnn
      rw [Rat.add_zero] at h0
      exact Rat.le_trans h0 h
    have hnat : K + I.P + I.H ≤ I.m := by exact_mod_cast h1
    unfold G; omega
  have hG_le_A : I.G ≤ I.A := by have := I.A_eq ha; omega
  have hanti : ∀ x z, x ≤ z → z < I.A →
      decide (2 * I.sAt z < I.D) = true → decide (2 * I.sAt x < I.D) = true := by
    intro x z hxz _ hz
    rw [decide_eq_true_eq] at hz ⊢
    have := I.sAt_sorted hxz
    omega
  have hK_iff : ∀ k, k < I.A → (2 * I.sAt k < I.D ↔ k < K) := by
    intro k hk
    have hf := filter_range_antitone_iff I.A (fun j => decide (2 * I.sAt j < I.D)) hanti k hk
    rwa [decide_eq_true_eq] at hf
  have hKM : K + I.M = I.G := by
    have hMG := I.M_le_G
    by_cases hlt : K < I.G - I.M
    · have hkA : K < I.A := by omega
      have hnot : ¬ (2 * I.sAt K < I.D) := fun h1 => by have := (hK_iff K hkA).mp h1; omega
      have hge : I.D ≤ 2 * I.sAt K := by omega
      have hiff := (I.avail_guard_iff K (by omega)).mp hge
      omega
    · by_cases hgt : I.G - I.M < K
      · have hkG : I.G - I.M < I.G := by omega
        have hge : I.D ≤ 2 * I.sAt (I.G - I.M) := (I.avail_guard_iff (I.G - I.M) hkG).mpr (Nat.le_refl _)
        have hlt2 : 2 * I.sAt (I.G - I.M) < I.D := (hK_iff (I.G - I.M) (by omega)).mpr hgt
        omega
      · omega
  have hPm := I.P_le_m ha
  have hm_eq : I.m = K + I.M + I.P := by unfold G at hKM; omega
  have hre_lhs : ((K + I.P + I.H : Nat) : Rat) + 3 * I.beta * (I.q : Rat) =
      ((K + I.P : Nat) : Rat) + ((I.H : Rat) + 3 * I.beta * (I.q : Rat)) := by
    rw [Rat.natCast_add, Rat.add_assoc]
  have hre_rhs : (I.m : Rat) = ((K + I.P : Nat) : Rat) + (I.M : Rat) := by
    have : I.m = (K + I.P) + I.M := by omega
    rw [this, Rat.natCast_add]
  change ((K + I.P + I.H : Nat) : Rat) + 3 * I.beta * (I.q : Rat) ≤ (I.m : Rat) at h
  rw [hre_lhs, hre_rhs] at h
  exact (Rat.add_le_add_left (c := ((K + I.P : Nat) : Rat))).mp h

theorem P_add_two_H_le_a_of_P_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P)
    (hH : 0 < I.H) : I.P + 2 * I.H ≤ I.a := by
  have hHG := I.H_le_G_of_P_pos ha hP
  have hPm := I.P_le_m ha
  dsimp only [G, m, H] at *
  omega

theorem four_q_le_D_of_P_pos (I : ReducedInput) (ha : I.a < 2 * I.t) (hP : 0 < I.P) :
    4 * I.q ≤ I.D := by
  have heq6 := I.M_ge_eq6 ha hP
  have h3bq : 3 * I.beta * (I.q : Rat) ≤ (I.M : Rat) := by
    have h0 := (Rat.add_le_add_right (c := 3 * I.beta * (I.q : Rat))).mpr (Rat.natCast_nonneg (a := I.H))
    rw [Rat.zero_add] at h0
    exact Rat.le_trans h0 heq6
  have hbeta := I.beta_ge
  have hstep1 : 3 * ((2 * (I.a : Rat)) / (I.D : Rat)) * (I.q : Rat) ≤ (I.M : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hbeta (by decide : (0 : Rat) ≤ 3)
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.natCast_nonneg (a := I.q))
    exact Rat.le_trans h2 h3bq
  have hD_pos : 0 < I.D := I.hD_pos
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos hD_pos
  have h2D_pos : (0 : Rat) < 2 * (I.D : Rat) := Rat.mul_pos (by decide) hD_rpos
  have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
  have hmul := Rat.mul_le_mul_of_nonneg_right hstep1 (Rat.le_of_lt h2D_pos)
  have hl : 3 * ((2 * (I.a : Rat)) / (I.D : Rat)) * (I.q : Rat) * (2 * (I.D : Rat)) =
      12 * (I.a : Rat) * (I.q : Rat) := by
    have h322 : (3 : Rat) * 2 * 2 = 12 := by
      change ((3 : Nat) : Rat) * ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((12 : Nat) : Rat)
      rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    rw [Rat.mul_comm 2 (I.D : Rat), rat_mul_right_comm (3 * ((2 * (I.a : Rat)) / (I.D : Rat))) (I.q : Rat),
        ← Rat.mul_assoc (3 * ((2 * (I.a : Rat)) / (I.D : Rat))) (I.D : Rat) 2,
        Rat.mul_assoc 3 ((2 * (I.a : Rat)) / (I.D : Rat)) (I.D : Rat),
        rat_div_mul_cancel hD_ne, ← Rat.mul_assoc 3 2 (I.a : Rat),
        rat_mul_right_comm ((3 : Rat) * 2) (I.a : Rat) 2, h322]
  have hr : (I.M : Rat) * (2 * (I.D : Rat)) = 2 * (I.M : Rat) * (I.D : Rat) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (I.M : Rat) 2]
  rw [hl, hr] at hmul
  have hnat : 12 * I.a * I.q ≤ 2 * I.M * I.D := by
    have hcast : ((12 * I.a * I.q : Nat) : Rat) ≤ ((2 * I.M * I.D : Nat) : Rat) := by
      simpa [Rat.natCast_mul] using hmul
    exact_mod_cast hcast
  have hM_le_m : I.M ≤ I.m := by have := I.M_le_G; unfold G at this; omega
  have h2m_le : 2 * I.M ≤ 3 * I.a := by unfold m at hM_le_m; omega
  have hbound : 2 * I.M * I.D ≤ 3 * I.a * I.D := Nat.mul_le_mul_right I.D h2m_le
  have h12 : 12 * I.a * I.q ≤ 3 * I.a * I.D := Nat.le_trans hnat hbound
  have ha_pos : 0 < I.a := I.ha_pos
  have hrew1 : 12 * I.a * I.q = (3 * I.a) * (4 * I.q) := by
    calc 12 * I.a * I.q = (3 * 4) * I.a * I.q := rfl
      _ = 3 * (4 * I.a) * I.q := by rw [Nat.mul_assoc 3 4 I.a]
      _ = 3 * (I.a * 4) * I.q := by rw [Nat.mul_comm 4 I.a]
      _ = (3 * I.a) * (4 * I.q) := by rw [← Nat.mul_assoc 3 I.a 4, Nat.mul_assoc (3 * I.a) 4 I.q]
  rw [hrew1] at h12
  exact Nat.le_of_mul_le_mul_left h12 (by omega : 0 < 3 * I.a)

/-! ## 6. Additional handy lemmas on `M, z, U, pairA, pairB, pPos, J` -/

theorem u_le_G_sub_M (I : ReducedInput) (ha : I.a < 2 * I.t) : I.u ≤ I.G - I.M := by
  by_cases hu0 : I.u = 0
  · omega
  · have huG := I.u_le_G ha
    have hkG : I.u - 1 < I.G := by omega
    have hkat : I.u - 1 < I.a + I.t := by have := I.u_lt_a; omega
    have hs_lt : I.s ⟨I.u - 1, hkat⟩ < I.a := (I.s_lt_a_iff ⟨I.u - 1, hkat⟩).mpr (by dsimp only; omega)
    have h4a := I.h4a_le_D
    have hsat : I.sAt (I.u - 1) = I.s ⟨I.u - 1, hkat⟩ := by unfold sAt; rw [dite_eq_left hkat]
    have hnot : ¬ (I.D ≤ 2 * I.sAt (I.u - 1)) := by rw [hsat]; omega
    rw [I.avail_guard_iff (I.u - 1) hkG] at hnot
    omega

theorem z_le_g (I : ReducedInput) : I.z ≤ I.g := by
  unfold z
  rw [foldl_max_le_iff]
  refine ⟨Nat.zero_le _, ?_⟩
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨j0, hj0, rfl⟩
  rw [List.mem_range] at hj0
  split <;> omega

theorem z_witness (I : ReducedInput) (hz : 0 < I.z) :
    I.dAt (I.A + I.z - 1) < 2 * I.D + I.u + I.L + I.H + I.z := by
  have hor := foldl_max_eq_or_mem
    ((List.range I.g).map (fun j0 =>
      if I.dAt (I.A + j0) < 2 * I.D + I.u + I.L + I.H + (j0 + 1) then j0 + 1 else 0)) 0
  have hmem : I.z ∈ (List.range I.g).map (fun j0 =>
      if I.dAt (I.A + j0) < 2 * I.D + I.u + I.L + I.H + (j0 + 1) then j0 + 1 else 0) := by
    rcases hor with heq | hm
    · change I.z = 0 at heq; omega
    · exact hm
  rw [List.mem_map] at hmem
  rcases hmem with ⟨j0, _, hj0_eq⟩
  by_cases hcond : I.dAt (I.A + j0) < 2 * I.D + I.u + I.L + I.H + (j0 + 1)
  · rw [ite_eq_left hcond] at hj0_eq
    have heq : I.A + I.z - 1 = I.A + j0 := by omega
    rw [heq, ← hj0_eq]
    exact hcond
  · rw [ite_eq_right hcond] at hj0_eq
    omega

theorem dAt_ge_of_ge_z (I : ReducedInput) (j0 : Nat) (hj1 : I.z ≤ j0) (hj2 : j0 < I.g) :
    2 * I.D + I.u + I.L + I.H + (j0 + 1) ≤ I.dAt (I.A + j0) := by
  have hmem : (if I.dAt (I.A + j0) < 2 * I.D + I.u + I.L + I.H + (j0 + 1) then j0 + 1 else 0) ∈
      (List.range I.g).map (fun k =>
        if I.dAt (I.A + k) < 2 * I.D + I.u + I.L + I.H + (k + 1) then k + 1 else 0) :=
    List.mem_map.mpr ⟨j0, List.mem_range.mpr hj2, rfl⟩
  have hle : (if I.dAt (I.A + j0) < 2 * I.D + I.u + I.L + I.H + (j0 + 1) then j0 + 1 else 0) ≤ I.z := by
    unfold z
    exact foldl_max_ge_mem _ _ _ hmem
  by_cases hcond : I.dAt (I.A + j0) < 2 * I.D + I.u + I.L + I.H + (j0 + 1)
  · rw [ite_eq_left hcond] at hle; omega
  · omega

theorem pairA_anti (I : ReducedInput) {i j : Nat} (hij : i ≤ j) : I.pairA j ≤ I.pairA i := by
  unfold pairA
  have := I.sAt_sorted (by omega : I.G + 2 * i ≤ I.G + 2 * j)
  omega

theorem pairA_ge_pairB (I : ReducedInput) (i : Nat) : I.pairB i ≤ I.pairA i := by
  unfold pairA pairB
  have := I.sAt_sorted (by omega : I.G + 2 * i ≤ I.G + 2 * i + 1)
  omega

theorem pairB_ge_next_pairA (I : ReducedInput) (i : Nat) : I.pairA (i + 1) ≤ I.pairB i := by
  unfold pairA pairB
  have := I.sAt_sorted (by omega : I.G + 2 * i + 1 ≤ I.G + 2 * (i + 1))
  omega

theorem pPos_le_P (I : ReducedInput) : I.pPos ≤ I.P :=
  filter_range_length_le I.P _

theorem pairA_pos_iff (I : ReducedInput) (i : Nat) (hi : i < I.P) :
    0 < I.pairA i ↔ i < I.pPos := by
  unfold pPos
  have hanti : ∀ x y, x ≤ y → y < I.P →
      decide (0 < I.pairA y) = true → decide (0 < I.pairA x) = true := by
    intro x y hxy _ hy
    rw [decide_eq_true_eq] at hy ⊢
    have := I.pairA_anti hxy
    omega
  have h := filter_range_antitone_iff I.P (fun k => decide (0 < I.pairA k)) hanti i hi
  rwa [decide_eq_true_eq] at h

theorem J_le_Gg (I : ReducedInput) (ha : I.a < 2 * I.t) : I.J ≤ I.G + I.g := by
  unfold J
  cases hins : I.isInsertion with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_refl _
  | true =>
    simp only [↓reduceIte]
    unfold isInsertion at hins
    rw [decide_eq_true_eq] at hins
    rcases hins with ⟨h2wP, hHMg⟩
    have huGM := I.u_le_G_sub_M ha
    have hMG := I.M_le_G
    have hPm := I.P_le_m ha
    have hCw := I.C_ge_w
    have hCH := I.C_add_H_le_t ha
    have ht := I.ht_le
    have h1 : I.G + I.H ≤ I.G + I.g := by omega
    have h2 : I.g + I.u + I.M ≤ I.G + I.g := by omega
    have h3 : I.m ≤ I.G + I.g := by
      dsimp only [G, g, m, P, H, w] at *
      omega
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, h2⟩, h3⟩

theorem J_ge_GH (I : ReducedInput) (ha : I.a < 2 * I.t) : I.G + I.H ≤ I.J := by
  unfold J
  cases I.isInsertion with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have := I.H_le_g ha
    omega
  | true =>
    simp only [↓reduceIte]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem J_ge_guL (I : ReducedInput) (ha : I.a < 2 * I.t) : I.g + I.u + I.L ≤ I.J := by
  have hLM : I.L ≤ I.M := Nat.min_le_right I.P I.M
  unfold J
  cases I.isInsertion with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have huGM := I.u_le_G_sub_M ha
    have hMG := I.M_le_G
    omega
  | true =>
    simp only [↓reduceIte]
    have hle : I.g + I.u + I.L ≤ I.g + I.u + I.M := by omega
    exact Nat.le_trans hle (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

end ReducedInput

end Pinwheel.ThreeVisits.ShiftedGuards
