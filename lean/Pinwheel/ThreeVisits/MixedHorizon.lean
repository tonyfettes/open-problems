import Pinwheel.ThreeVisits.SecondVisitExchange
import Pinwheel.ThreeVisits.LastVisitExchange

namespace Pinwheel.ThreeVisits

/-!
# Three-row mixed-horizon theorem (`mixed_horizon.md`)

Let `W > 0` satisfy `W ≤ d` for every task deadline `d ∈ ds`, and write
`N(u)` (`countLe ds u`) for the number of tasks with `d ≤ u`. Define
`P(u) = N(u) + N(⌊2u/3⌋) + N(⌊(u-1)/2⌋)` (`restorationCount ds u`),
which counts how many entries in the multiset of restoration bounds
`{d_i, ⌈3 d_i / 2⌉, 2 d_i + 1}` are at most `u`.

**Main theorem (`mixed_horizon`)**: If `P(u) ≤ u` for every `u ≥ 3 W`,
then `Feasible 3 ds` (with no density hypothesis).

**Sharpness (`mixed_horizon_sharp`)**: For every `W ≥ 1`, the instance
consisting of `W` tasks of deadline `W` and one task of deadline `2W + 1`
has `P(3W) = 3W + 1` and is infeasible for 3 visits.
-/

/-- Number of tasks in `ds` with deadline at most `u`. -/
def countLe (ds : List Nat) (u : Nat) : Nat :=
  ds.countP (fun d => decide (d ≤ u))

/-- Number of restoration bounds `{d_i, ⌈3 d_i / 2⌉, 2 d_i + 1}` that are at most `u`. -/
def restorationCount (ds : List Nat) (u : Nat) : Nat :=
  countLe ds u + countLe ds (2 * u / 3) + countLe ds ((u - 1) / 2)

/-- Per-task visit quota keeping all visits whose restoration bound is at most `u`. -/
def quotaAt (ds : List Nat) (u : Nat) (i : Fin ds.length) : Nat :=
  (if ds[i] ≤ u then 1 else 0) +
  (if (3 * ds[i] + 1) / 2 ≤ u then 1 else 0) +
  (if 2 * ds[i] + 1 ≤ u then 1 else 0)

/-! ## Section 1: Basic properties of `countLe`, `restorationCount`, and `quotaAt` -/

theorem countLe_perm {ds₁ ds₂ : List Nat} (hp : ds₁.Perm ds₂) (u : Nat) :
    countLe ds₁ u = countLe ds₂ u :=
  hp.countP_eq _

theorem restorationCount_perm {ds₁ ds₂ : List Nat} (hp : ds₁.Perm ds₂) (u : Nat) :
    restorationCount ds₁ u = restorationCount ds₂ u := by
  simp only [restorationCount, countLe_perm hp]

theorem countLe_mono {ds : List Nat} {u₁ u₂ : Nat} (h : u₁ ≤ u₂) :
    countLe ds u₁ ≤ countLe ds u₂ := by
  induction ds with
  | nil => simp [countLe]
  | cons d ds ih =>
    simp only [countLe, List.countP_cons] at ih ⊢
    by_cases h1 : d ≤ u₁ <;> by_cases h2 : d ≤ u₂ <;> simp [h1, h2] <;> omega

private theorem countP_eq_sum_fin {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = ((List.finRange l.length).map (fun i => if p l[i] then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map, List.sum_cons,
      List.countP_cons]
    have hmap : ((List.finRange xs.length).map
        ((fun i : Fin (xs.length + 1) => if p (x :: xs)[i] then 1 else 0) ∘ Fin.succ)) =
        ((List.finRange xs.length).map (fun i => if p xs[i] then 1 else 0)) := by
      apply List.map_congr_left; intro i _; rfl
    rw [hmap, ← ih]
    cases hpx : p x <;> simp [hpx] <;> omega

private theorem totalQuota_add {ds : List Nat} (q₁ q₂ : Fin ds.length → Nat) :
    Pinwheel.TwoVisits.totalQuota (fun i => q₁ i + q₂ i) =
    Pinwheel.TwoVisits.totalQuota q₁ + Pinwheel.TwoVisits.totalQuota q₂ := by
  unfold Pinwheel.TwoVisits.totalQuota
  have hgen : ∀ (l : List (Fin ds.length)),
      (l.map (fun i => q₁ i + q₂ i)).sum = (l.map q₁).sum + (l.map q₂).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  exact hgen (List.finRange ds.length)

private theorem totalQuota_mono {ds : List Nat} {q₁ q₂ : Fin ds.length → Nat}
    (h : ∀ i, q₁ i ≤ q₂ i) :
    Pinwheel.TwoVisits.totalQuota q₁ ≤ Pinwheel.TwoVisits.totalQuota q₂ := by
  unfold Pinwheel.TwoVisits.totalQuota
  have hgen : ∀ (l : List (Fin ds.length)), (l.map q₁).sum ≤ (l.map q₂).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h x) ih
  exact hgen (List.finRange ds.length)

theorem totalQuota_quotaAt {ds : List Nat} (hpos : AllPos ds) (u : Nat) :
    Pinwheel.TwoVisits.totalQuota (quotaAt ds u) = restorationCount ds u := by
  unfold quotaAt restorationCount
  rw [totalQuota_add, totalQuota_add]
  have h1 : Pinwheel.TwoVisits.totalQuota (fun i : Fin ds.length => if ds[i] ≤ u then 1 else 0) =
      countLe ds u := by
    unfold Pinwheel.TwoVisits.totalQuota countLe
    rw [countP_eq_sum_fin]
    congr 1; apply List.map_congr_left; intro i _; simp
  have h2 : Pinwheel.TwoVisits.totalQuota
      (fun i : Fin ds.length => if (3 * ds[i] + 1) / 2 ≤ u then 1 else 0) =
      countLe ds (2 * u / 3) := by
    unfold Pinwheel.TwoVisits.totalQuota countLe
    rw [countP_eq_sum_fin]
    congr 1; apply List.map_congr_left; intro i _
    have hiff : (3 * ds[i.val] + 1) / 2 ≤ u ↔ ds[i.val] ≤ 2 * u / 3 := by omega
    simp [hiff]
  have h3 : Pinwheel.TwoVisits.totalQuota
      (fun i : Fin ds.length => if 2 * ds[i] + 1 ≤ u then 1 else 0) =
      countLe ds ((u - 1) / 2) := by
    unfold Pinwheel.TwoVisits.totalQuota countLe
    rw [countP_eq_sum_fin]
    congr 1; apply List.map_congr_left; intro i _
    have hd : 0 < ds[i.val] := allPos_getElem hpos i
    have hiff : 2 * ds[i.val] + 1 ≤ u ↔ ds[i.val] ≤ (u - 1) / 2 := by omega
    simp [hiff]
  rw [h1, h2, h3]

theorem quotaAt_le_three (ds : List Nat) (u : Nat) (i : Fin ds.length) :
    quotaAt ds u i ≤ 3 := by
  unfold quotaAt; split <;> split <;> split <;> omega

theorem quotaAt_mono {ds : List Nat} {u₁ u₂ : Nat} (h : u₁ ≤ u₂) (i : Fin ds.length) :
    quotaAt ds u₁ i ≤ quotaAt ds u₂ i := by
  unfold quotaAt
  split <;> split <;> split <;> split <;> split <;> split <;> omega

private theorem le_sum_of_mem {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with rfl | hx
    · omega
    · have := ih hx; omega

private theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rcases List.pairwise_cons.mp hnd with ⟨ha, has⟩
    rw [List.map_cons]
    refine List.pairwise_cons.mpr ⟨?_, ih has (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro b hb
    rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
    intro heq
    have := hinj a (by simp) y (List.mem_cons_of_mem a hy) heq
    exact ha y hy this

private theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  by_cases hlt : i < j
  · exact absurd heq (List.pairwise_iff_getElem.mp hnd i j hi hj hlt)
  · by_cases hgt : j < i
    · exact absurd heq.symm (List.pairwise_iff_getElem.mp hnd j i hj hi hgt)
    · omega

private theorem nodup_length_le_of_subset {l₁ l₂ : List Nat} (hnd : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    rcases List.pairwise_cons.mp hnd with ⟨ha, has⟩
    have ha2 : a ∈ l₂ := hsub a (by simp)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha x hx heq.symm
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih has hsub'
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha2]
      have : 0 < l₂.length := List.length_pos_of_mem ha2
      omega
    simp only [List.length_cons]
    omega

/-! ## Section 2: Restoration induction from `quotaAt ds u₀` to `Feasible 3 ds` -/

/-- One unit step from `u` to `u + 1` in the restoration induction: if `P(u + 1) ≤ u + 1`,
every visit whose restoration bound equals `u + 1` can be restored one task at a time
using `first_visit_append`, `second_visit_exchange`, and `last_visit_exchange`. -/
private theorem restore_step {ds : List Nat} (hpos : AllPos ds) (u : Nat)
    (hPu : restorationCount ds (u + 1) ≤ u + 1)
    (hfeas : MixedFeasible ds (quotaAt ds u)) :
    MixedFeasible ds (quotaAt ds (u + 1)) := by
  let qStep (k : Nat) (i : Fin ds.length) : Nat :=
    if i.val < k then quotaAt ds (u + 1) i else quotaAt ds u i
  suffices h : ∀ k ≤ ds.length, MixedFeasible ds (qStep k) by
    have hfull := h ds.length (Nat.le_refl _)
    have heq : qStep ds.length = quotaAt ds (u + 1) := by
      funext i; dsimp only [qStep]; simp [i.isLt]
    rwa [heq] at hfull
  intro k
  induction k with
  | zero =>
    intro _
    have heq : qStep 0 = quotaAt ds u := by
      funext i; dsimp only [qStep]; simp
    rwa [heq]
  | succ k ih =>
    intro hk
    have hprev : MixedFeasible ds (qStep k) := ih (by omega)
    let X : Fin ds.length := ⟨k, hk⟩
    have hdX : 0 < ds[X] := allPos_getElem hpos X
    have hq_le : ∀ i, qStep (k + 1) i ≤ 3 := by
      intro i; dsimp only [qStep]; split
      · exact quotaAt_le_three ds (u + 1) i
      · exact quotaAt_le_three ds u i
    have hT_le : Pinwheel.TwoVisits.totalQuota (qStep (k + 1)) ≤ u + 1 := by
      have hle : ∀ i, qStep (k + 1) i ≤ quotaAt ds (u + 1) i := by
        intro i; dsimp only [qStep]; split
        · exact Nat.le_refl _
        · exact quotaAt_mono (by omega) i
      calc Pinwheel.TwoVisits.totalQuota (qStep (k + 1))
          ≤ Pinwheel.TwoVisits.totalQuota (quotaAt ds (u + 1)) := totalQuota_mono hle
        _ = restorationCount ds (u + 1) := totalQuota_quotaAt hpos (u + 1)
        _ ≤ u + 1 := hPu
    by_cases hsame : quotaAt ds u X = quotaAt ds (u + 1) X
    · have heq : qStep (k + 1) = qStep k := by
        funext i; dsimp only [qStep]
        by_cases h1 : i.val < k
        · simp [h1, show i.val < k + 1 by omega]
        · by_cases h2 : i.val = k
          · have hiX : i = X := Fin.ext h2
            simp [hiX, hsame]
          · simp [h1, show ¬(i.val < k + 1) by omega]
      rwa [heq]
    · have hprev_eq : ∀ v : Nat, v = quotaAt ds u X →
          (fun i => if i = X then v else qStep (k + 1) i) = qStep k := by
        intro v hv
        funext i
        by_cases hiX : i = X
        · subst hiX; dsimp only [qStep, X]; simp [Nat.lt_irrefl, hv]; rfl
        · have hne : i.val ≠ k := fun h => hiX (Fin.ext h)
          simp only [hiX, ↓reduceIte, qStep]
          by_cases h1 : i.val < k
          · simp [h1, show i.val < k + 1 by omega]
          · simp [h1, show ¬(i.val < k + 1) by omega]
      by_cases hc1 : ds[X] = u + 1
      · have hq0 : quotaAt ds u X = 0 := by unfold quotaAt; split <;> split <;> split <;> omega
        have hq1 : quotaAt ds (u + 1) X = 1 := by unfold quotaAt; split <;> split <;> split <;> omega
        have hqX : qStep (k + 1) X = 1 := by dsimp only [qStep]; simp [X, hq1]
        have hpart : MixedFeasible ds (fun i => if i = X then 0 else qStep (k + 1) i) := by
          rw [hprev_eq 0 hq0.symm]; exact hprev
        exact first_visit_append X hqX (by omega) hpart
      · by_cases hc2 : (3 * ds[X] + 1) / 2 = u + 1
        · have hq1 : quotaAt ds u X = 1 := by unfold quotaAt; split <;> split <;> split <;> omega
          have hq2 : quotaAt ds (u + 1) X = 2 := by unfold quotaAt; split <;> split <;> split <;> omega
          have hqX : qStep (k + 1) X = 2 := by dsimp only [qStep]; simp [X, hq2]
          have hpart : MixedFeasible ds (fun i => if i = X then 1 else qStep (k + 1) i) := by
            rw [hprev_eq 1 hq1.symm]; exact hprev
          exact second_visit_exchange hq_le X hqX (by omega) hpart
        · have hc3 : 2 * ds[X] + 1 = u + 1 := by
            unfold quotaAt at hsame
            split at hsame <;> split at hsame <;> split at hsame <;>
            split at hsame <;> split at hsame <;> split at hsame <;> omega
          have hq2 : quotaAt ds u X = 2 := by unfold quotaAt; split <;> split <;> split <;> omega
          have hq3 : quotaAt ds (u + 1) X = 3 := by unfold quotaAt; split <;> split <;> split <;> omega
          have hqX : qStep (k + 1) X = 3 := by dsimp only [qStep]; simp [X, hq3]
          have hpart : MixedFeasible ds (fun i => if i = X then 2 else qStep (k + 1) i) := by
            rw [hprev_eq 2 hq2.symm]; exact hprev
          exact last_visit_exchange hq_le X hqX (by omega) hpart

/-- If `P(u) ≤ u` for all `u > u₀` and the prefix `quotaAt ds u₀` is feasible,
then `Feasible 3 ds`. -/
theorem restore_from_strict_threshold {ds : List Nat} (hpos : AllPos ds) (u₀ : Nat)
    (hP : ∀ u, u₀ < u → restorationCount ds u ≤ u)
    (hbase : MixedFeasible ds (quotaAt ds u₀)) :
    Feasible 3 ds := by
  have hall : ∀ m, MixedFeasible ds (quotaAt ds (u₀ + m)) := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      exact restore_step hpos (u₀ + m) (hP (u₀ + m + 1) (by omega)) ih
  let M := 2 * ds.sum + 1
  have hfull := hall M
  have heq : quotaAt ds (u₀ + M) = (fun _ => 3) := by
    funext i
    have h1 : ds[i] ≤ ds.sum := le_sum_of_mem (List.getElem_mem i.isLt)
    unfold quotaAt
    split <;> split <;> split <;> omega
  rwa [heq] at hfull

/-- If `P(u) ≤ u` for all `u ≥ u₀` and the prefix `quotaAt ds u₀` is feasible,
then `Feasible 3 ds`. -/
theorem restore_from_threshold {ds : List Nat} (hpos : AllPos ds) (u₀ : Nat)
    (hP : ∀ u, u₀ ≤ u → restorationCount ds u ≤ u)
    (hbase : MixedFeasible ds (quotaAt ds u₀)) :
    Feasible 3 ds :=
  restore_from_strict_threshold hpos u₀ (fun u hu => hP u (Nat.le_of_lt hu)) hbase

/-! ## Section 3: Sorted-list count helpers -/

/-- In a sorted list `ds`, `ds[i] ≤ u` iff `i.val < countLe ds u`. -/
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
        have hih := ih hpw.2 j
        unfold countLe at hih
        exact ⟨fun h => by have := hih.mp h; omega, fun h => hih.mpr (by omega)⟩
      · have hzero : ds.countP (fun x => decide (x ≤ u)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hdx := hpw.1 x hx
          simp [show ¬(x ≤ u) by omega]
        have hgt : ¬(ds[j] ≤ u) := by
          have hdx := hpw.1 ds[j] (List.getElem_mem j.isLt)
          omega
        simpa [hd, hzero] using hgt

/-! ## Section 4: Helper lemmas for the `b ≤ p` interval selection -/

/-- A strictly increasing list whose elements are all `≥ start` satisfies `l[k] ≥ start + k`. -/
private theorem pairwise_lt_getElem_ge {l : List Nat} (hpw : l.Pairwise (· < ·))
    (start : Nat) (hge : ∀ x ∈ l, start ≤ x) (k : Nat) (hk : k < l.length) :
    start + k ≤ l[k] := by
  induction k with
  | zero => exact hge l[0] (List.getElem_mem hk)
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 : l[k] < l[k + 1] := List.pairwise_iff_getElem.mp hpw k (k + 1) (by omega) hk (by omega)
    omega

/-- In any interval `[L_I, L_I + len - 1]` of length `len ≤ W`, at most `W - p` integers
have `(t - 1) % W ≥ p`. -/
private theorem count_good_mod_in_interval (W p L_I len : Nat) (hW : 0 < W) (hp : p ≤ W)
    (hlen : len ≤ W) (hL : 0 < L_I) :
    let xs := (List.range len).map (fun j => L_I + j)
    let good := xs.filter (fun t => decide ((t - 1) % W < p))
    len - (W - p) ≤ good.length := by
  intro xs good
  let bad := xs.filter (fun t => !decide ((t - 1) % W < p))
  have hsum : good.length + bad.length = xs.length :=
    length_filter_add_not xs (fun t => decide ((t - 1) % W < p))
  have hxs_len : xs.length = len := by simp [xs]
  let mapped := bad.map (fun t => (t - 1) % W)
  have hbad_nodup : bad.Nodup := by
    have hpw : xs.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun {a b} h => by omega)
    exact (hpw.imp Nat.ne_of_lt).filter _
  have hmap_nodup : mapped.Nodup := by
    apply nodup_map_of_inj_on hbad_nodup
    intro t₁ ht₁ t₂ ht₂ hmod
    have hm₁ := (List.mem_filter.mp ht₁).1
    have hm₂ := (List.mem_filter.mp ht₂).1
    rcases List.mem_map.mp hm₁ with ⟨j₁, hj₁, rfl⟩
    rcases List.mem_map.mp hm₂ with ⟨j₂, hj₂, rfl⟩
    rw [List.mem_range] at hj₁ hj₂
    have hdiv1 := Nat.div_add_mod (L_I + j₁ - 1) W
    have hdiv2 := Nat.div_add_mod (L_I + j₂ - 1) W
    have hq_eq : (L_I + j₁ - 1) / W = (L_I + j₂ - 1) / W := by
      by_cases hlt : (L_I + j₁ - 1) / W < (L_I + j₂ - 1) / W
      · have hmul : W * ((L_I + j₁ - 1) / W + 1) ≤ W * ((L_I + j₂ - 1) / W) :=
          Nat.mul_le_mul_left W hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · by_cases hgt : (L_I + j₂ - 1) / W < (L_I + j₁ - 1) / W
        · have hmul : W * ((L_I + j₂ - 1) / W + 1) ≤ W * ((L_I + j₁ - 1) / W) :=
            Nat.mul_le_mul_left W hgt
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        · omega
    rw [hq_eq] at hdiv1
    omega
  have hbad_le : bad.length ≤ W - p := by
    let target := (List.range (W - p)).map (fun j => p + j)
    have hsub : ∀ r ∈ mapped, r ∈ target := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
      have hcond := (List.mem_filter.mp ht).2
      have hge : p ≤ (t - 1) % W := by simp at hcond; omega
      have hlt : (t - 1) % W < W := Nat.mod_lt _ hW
      exact List.mem_map.mpr ⟨(t - 1) % W - p, List.mem_range.mpr (by omega), by omega⟩
    have hle := nodup_length_le_of_subset hmap_nodup hsub
    have hml : mapped.length = bad.length := List.length_map _
    have htl : target.length = W - p := by simp [target]
    omega
  omega

/-! ## Section 5: Base schedule at horizon `3 W` (sorted `ds`) -/

private theorem case1_pair_ok {W col d : Nat} (hW : 0 < W) (h1 : 1 ≤ col)
    (h2 : col ≤ (W + 1) / 2) (hvd : (3 * W + 1) / 2 ≤ d) :
    ValidVisits d [col, W + (col + (W + 1) / 2)] ∧
    ValidVisits d [col + (W + 1) / 2, 2 * W + col] ∧
    ValidVisits d [W + col, 2 * W + (col + (W + 1) / 2)] := by
  simp only [validVisits_two_iff]
  omega

private def case1Vis (W a b cReal c g s m firstGap idx : Nat) : List Nat :=
  if idx < a then
    let col := if idx < firstGap then m + 1 + idx else s + m + 1 + (idx - firstGap)
    [col, W + col, 2 * W + col]
  else if idx < a + b then
    let k := idx - a
    if k < 3 * g then
      let i := k / 3 + 1
      let j := i + s
      if k % 3 = 0 then [i, W + j]
      else if k % 3 = 1 then [j, 2 * W + i]
      else [W + i, 2 * W + j]
    else if k < 3 * g + 2 * (c / 2) then
      let r := k - 3 * g
      let i := g + r / 2 + 1
      let j := i + s
      if r % 2 = 0 then [j, 2 * W + i]
      else [W + i, 2 * W + j]
    else
      [W + s, 2 * W + s]
  else if idx < a + b + cReal then
    let k := idx - (a + b)
    if k < 2 * (c / 2) then
      let i := g + k / 2 + 1
      let j := i + s
      if k % 2 = 0 then [i] else [W + j]
    else
      [s]
  else
    []

private theorem case1Vis_disjoint {W a b cReal c p g s m firstGap : Nat}
    (hW_pos : 0 < W) (ha_le_W : a ≤ W) (hp : p = W - a) (h2bc : 2 * b + c = 3 * p)
    (hcReal : cReal ≤ c) (hb_gt_p : p < b) (hg : g = b - p) (hs : s = (W + 1) / 2)
    (hm : m = g + c / 2) (hfg : firstGap = s - c % 2 - m)
    {i j t : Nat} (hi : t ∈ case1Vis W a b cReal c g s m firstGap i)
    (hj : t ∈ case1Vis W a b cReal c g s m firstGap j) : i = j := by
  have h2gc : 2 * g + c = p := by omega
  have hm_le_s : m ≤ s := by omega
  have hms_le_W : m + s ≤ W := by omega
  have hodd_m_lt_s : c % 2 = 1 → m < s := by omega
  have hcol_decode : ∀ (col row : Nat), 1 ≤ col → col ≤ W →
      (row * W + col - 1) % W + 1 = col ∧ (row * W + col - 1) / W = row := by
    intro col row h1 h2
    have heq : row * W + col - 1 = (col - 1) + W * row := by
      rw [Nat.mul_comm row W]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hW_pos]
    have hlt : col - 1 < W := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    omega
  let decodeCR (col row : Nat) : Nat :=
    if col ≤ g then
      let qk := col - 1
      if row = 0 then a + 3 * qk
      else if row = 1 then a + 3 * qk + 2
      else a + 3 * qk + 1
    else if col ≤ m then
      let k := col - g - 1
      if row = 0 then a + b + 2 * k
      else if row = 1 then a + 3 * g + 2 * k + 1
      else a + 3 * g + 2 * k
    else if col ≤ s - c % 2 then
      col - (m + 1)
    else if col = s then
      if row = 0 then a + b + 2 * (c / 2)
      else a + 3 * g + 2 * (c / 2)
    else if col ≤ s + g then
      let qk := col - s - 1
      if row = 0 then a + 3 * qk + 1
      else if row = 1 then a + 3 * qk
      else a + 3 * qk + 2
    else if col ≤ s + m then
      let k := col - s - g - 1
      if row = 0 then a + 3 * g + 2 * k
      else if row = 1 then a + b + 2 * k + 1
      else a + 3 * g + 2 * k + 1
    else
      firstGap + (col - (s + m + 1))
  let decodeTask (u : Nat) : Nat := decodeCR ((u - 1) % W + 1) ((u - 1) / W)
  have hdec_band1 : ∀ col row, col ≤ g →
      decodeCR col row = if row = 0 then a + 3 * (col - 1)
        else if row = 1 then a + 3 * (col - 1) + 2 else a + 3 * (col - 1) + 1 := by
    intro col row h; dsimp only [decodeCR]; simp [h]
  have hdec_band2 : ∀ col row, g < col → col ≤ m →
      decodeCR col row = if row = 0 then a + b + 2 * (col - g - 1)
        else if row = 1 then a + 3 * g + 2 * (col - g - 1) + 1
        else a + 3 * g + 2 * (col - g - 1) := by
    intro col row h1 h2; dsimp only [decodeCR]
    simp [show ¬(col ≤ g) by omega, h2]
  have hdec_band3 : ∀ col row, m < col → col ≤ s - c % 2 →
      decodeCR col row = col - (m + 1) := by
    intro col row h1 h2; dsimp only [decodeCR]
    simp [show ¬(col ≤ g) by omega, show ¬(col ≤ m) by omega, h2]
  have hdec_band4 : ∀ row, c % 2 = 1 →
      decodeCR s row = if row = 0 then a + b + 2 * (c / 2) else a + 3 * g + 2 * (c / 2) := by
    intro row hodd
    have hms := hodd_m_lt_s hodd
    dsimp only [decodeCR]
    simp [show ¬(s ≤ g) by omega, show ¬(s ≤ m) by omega, show ¬(s ≤ s - c % 2) by omega]
  have hdec_band5 : ∀ col row, s < col → col ≤ s + g →
      decodeCR col row = if row = 0 then a + 3 * (col - s - 1) + 1
        else if row = 1 then a + 3 * (col - s - 1) else a + 3 * (col - s - 1) + 2 := by
    intro col row h1 h2; dsimp only [decodeCR]
    simp [show ¬(col ≤ g) by omega, show ¬(col ≤ m) by omega,
      show ¬(col ≤ s - c % 2) by omega, show col ≠ s by omega, h2]
  have hdec_band6 : ∀ col row, s + g < col → col ≤ s + m →
      decodeCR col row = if row = 0 then a + 3 * g + 2 * (col - s - g - 1)
        else if row = 1 then a + b + 2 * (col - s - g - 1) + 1
        else a + 3 * g + 2 * (col - s - g - 1) + 1 := by
    intro col row h1 h2; dsimp only [decodeCR]
    simp [show ¬(col ≤ g) by omega, show ¬(col ≤ m) by omega,
      show ¬(col ≤ s - c % 2) by omega, show col ≠ s by omega,
      show ¬(col ≤ s + g) by omega, h2]
  have hdec_band7 : ∀ col row, s + m < col →
      decodeCR col row = firstGap + (col - (s + m + 1)) := by
    intro col row h1; dsimp only [decodeCR]
    simp [show ¬(col ≤ g) by omega, show ¬(col ≤ m) by omega,
      show ¬(col ≤ s - c % 2) by omega, show col ≠ s by omega,
      show ¬(col ≤ s + g) by omega, show ¬(col ≤ s + m) by omega]
  have hdecode : ∀ (idx u : Nat), u ∈ case1Vis W a b cReal c g s m firstGap idx → decodeTask u = idx := by
    intro idx u hu
    unfold case1Vis at hu
    by_cases h1 : idx < a
    · simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
      let col := if idx < firstGap then m + 1 + idx else s + m + 1 + (idx - firstGap)
      have htri : ∀ row, decodeCR col row = idx := by
        intro row
        dsimp only [col]
        by_cases hfg' : idx < firstGap
        · simp only [hfg', ↓reduceIte]
          rw [hdec_band3 _ _ (by omega) (by omega)]; omega
        · simp only [hfg', ↓reduceIte]
          rw [hdec_band7 _ _ (by omega)]; omega
      have hcol_range : 1 ≤ col ∧ col ≤ W := by
        dsimp only [col]; split <;> omega
      rcases hu with rfl | rfl | rfl
      · have hd := hcol_decode col 0 hcol_range.1 hcol_range.2
        simp only [Nat.zero_mul, Nat.zero_add] at hd
        dsimp only [decodeTask]; rw [hd.1, htri]
      · have hd := hcol_decode col 1 hcol_range.1 hcol_range.2
        simp only [Nat.one_mul] at hd
        dsimp only [decodeTask]; rw [hd.1, htri]
      · have hd := hcol_decode col 2 hcol_range.1 hcol_range.2
        dsimp only [decodeTask]; rw [hd.1, htri]
    · by_cases h2 : idx < a + b
      · simp only [h1, h2, ↓reduceIte] at hu
        let k := idx - a
        have hk : k < b := by omega
        by_cases hk1 : k < 3 * g
        · have hk1' : idx - a < 3 * g := hk1
          simp only [hk1', ↓reduceIte] at hu
          have hcol1 : 1 ≤ k / 3 + 1 ∧ k / 3 + 1 ≤ W := by omega
          have hcol2 : 1 ≤ k / 3 + 1 + s ∧ k / 3 + 1 + s ≤ W := by omega
          by_cases hm0 : k % 3 = 0
          · have hm0' : (idx - a) % 3 = 0 := hm0
            simp only [hm0', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · have hd := hcol_decode (k / 3 + 1) 0 hcol1.1 hcol1.2
              simp only [Nat.zero_mul, Nat.zero_add] at hd
              dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band1 _ _ (by omega)]; simp; omega
            · have hd := hcol_decode (k / 3 + 1 + s) 1 hcol2.1 hcol2.2
              simp only [Nat.one_mul] at hd
              dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band5 _ _ (by omega) (by omega)]; simp; omega
          · by_cases hm1 : k % 3 = 1
            · have hm1' : (idx - a) % 3 = 1 := hm1
              simp only [hm1', ↓reduceIte, Nat.one_ne_zero, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · have hd := hcol_decode (k / 3 + 1 + s) 0 hcol2.1 hcol2.2
                simp only [Nat.zero_mul, Nat.zero_add] at hd
                dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band5 _ _ (by omega) (by omega)]; simp; omega
              · have hd := hcol_decode (k / 3 + 1) 2 hcol1.1 hcol1.2
                dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band1 _ _ (by omega)]; simp; omega
            · have hm0' : ¬((idx - a) % 3 = 0) := hm0
              have hm1' : ¬((idx - a) % 3 = 1) := hm1
              simp only [hm0', hm1', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · have hd := hcol_decode (k / 3 + 1) 1 hcol1.1 hcol1.2
                simp only [Nat.one_mul] at hd
                dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band1 _ _ (by omega)]; simp; omega
              · have hd := hcol_decode (k / 3 + 1 + s) 2 hcol2.1 hcol2.2
                dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band5 _ _ (by omega) (by omega)]; simp; omega
        · by_cases hk2 : k < 3 * g + 2 * (c / 2)
          · have hk1' : ¬(idx - a < 3 * g) := hk1
            have hk2' : idx - a < 3 * g + 2 * (c / 2) := hk2
            simp only [hk1', hk2', ↓reduceIte] at hu
            let r := k - 3 * g
            have hcol1 : 1 ≤ g + r / 2 + 1 ∧ g + r / 2 + 1 ≤ W := by omega
            have hcol2 : 1 ≤ g + r / 2 + 1 + s ∧ g + r / 2 + 1 + s ≤ W := by omega
            by_cases hm0 : r % 2 = 0
            · have hm0' : (idx - a - 3 * g) % 2 = 0 := hm0
              simp only [hm0', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · have hd := hcol_decode (g + r / 2 + 1 + s) 0 hcol2.1 hcol2.2
                simp only [Nat.zero_mul, Nat.zero_add] at hd
                dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band6 _ _ (by omega) (by omega)]; simp; omega
              · have hd := hcol_decode (g + r / 2 + 1) 2 hcol1.1 hcol1.2
                dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band2 _ _ (by omega) (by omega)]; simp; omega
            · have hm0' : ¬((idx - a - 3 * g) % 2 = 0) := hm0
              simp only [hm0', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · have hd := hcol_decode (g + r / 2 + 1) 1 hcol1.1 hcol1.2
                simp only [Nat.one_mul] at hd
                dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band2 _ _ (by omega) (by omega)]; simp; omega
              · have hd := hcol_decode (g + r / 2 + 1 + s) 2 hcol2.1 hcol2.2
                dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band6 _ _ (by omega) (by omega)]; simp; omega
          · have hk1' : ¬(idx - a < 3 * g) := hk1
            have hk2' : ¬(idx - a < 3 * g + 2 * (c / 2)) := hk2
            simp only [hk1', hk2', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
            have hodd : c % 2 = 1 := by omega
            have hcols : 1 ≤ s ∧ s ≤ W := by omega
            rcases hu with rfl | rfl
            · have hd := hcol_decode s 1 hcols.1 hcols.2
              simp only [Nat.one_mul] at hd
              dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band4 _ hodd]; simp; omega
            · have hd := hcol_decode s 2 hcols.1 hcols.2
              dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band4 _ hodd]; simp; omega
      · by_cases h3 : idx < a + b + cReal
        · simp only [h1, h2, h3, ↓reduceIte] at hu
          let k := idx - (a + b)
          have hk : k < c := by omega
          by_cases hk1 : k < 2 * (c / 2)
          · have hk1' : idx - (a + b) < 2 * (c / 2) := hk1
            simp only [hk1', ↓reduceIte] at hu
            have hcol1 : 1 ≤ g + k / 2 + 1 ∧ g + k / 2 + 1 ≤ W := by omega
            have hcol2 : 1 ≤ g + k / 2 + 1 + s ∧ g + k / 2 + 1 + s ≤ W := by omega
            by_cases hm0 : k % 2 = 0
            · have hm0' : (idx - (a + b)) % 2 = 0 := hm0
              simp only [hm0', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
              subst hu
              have hd := hcol_decode (g + k / 2 + 1) 0 hcol1.1 hcol1.2
              simp only [Nat.zero_mul, Nat.zero_add] at hd
              dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band2 _ _ (by omega) (by omega)]; simp; omega
            · have hm0' : ¬((idx - (a + b)) % 2 = 0) := hm0
              simp only [hm0', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
              subst hu
              have hd := hcol_decode (g + k / 2 + 1 + s) 1 hcol2.1 hcol2.2
              simp only [Nat.one_mul] at hd
              dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band6 _ _ (by omega) (by omega)]; simp; omega
          · have hk1' : ¬(idx - (a + b) < 2 * (c / 2)) := hk1
            simp only [hk1', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
            rw [hu]
            have hodd : c % 2 = 1 := by omega
            have hcols : 1 ≤ s ∧ s ≤ W := by omega
            have hd := hcol_decode s 0 hcols.1 hcols.2
            simp only [Nat.zero_mul, Nat.zero_add] at hd
            dsimp only [decodeTask]; rw [hd.1, hd.2, hdec_band4 _ hodd]; simp; omega
        · simp only [h1, h2, h3, ↓reduceIte] at hu; cases hu
  have h1 := hdecode i t hi
  have h2 := hdecode j t hj
  omega

/-- Case 1 (`b > p`): Three rows of width `W` with `g = b - p` full column pairs,
`⌊c/2⌋` split column pairs, an optional odd column `s`, and `a` free triple columns. -/
private theorem mixed_horizon_base_case1 {ds : List Nat} (hsort : Sorted ds)
    (W : Nat) (hW_pos : 0 < W) (hW_le : ∀ d ∈ ds, W ≤ d)
    (hP3W : restorationCount ds (3 * W) ≤ 3 * W)
    (hbp : W - countLe ds ((3 * W - 1) / 2) < countLe ds (2 * W) - countLe ds ((3 * W - 1) / 2)) :
    MixedFeasible ds (quotaAt ds (3 * W)) := by
  let a := countLe ds ((3 * W - 1) / 2)
  let b := countLe ds (2 * W) - a
  let cReal := countLe ds (3 * W) - (a + b)
  have ha_le_ab : a ≤ countLe ds (2 * W) := countLe_mono (by omega)
  have hab_le_abc : countLe ds (2 * W) ≤ countLe ds (3 * W) := countLe_mono (by omega)
  have hP_eq : restorationCount ds (3 * W) = 3 * a + 2 * b + cReal := by
    unfold restorationCount
    have h1 : 2 * (3 * W) / 3 = 2 * W := by omega
    rw [h1]; dsimp only [a, b, cReal]; omega
  let z := 3 * W - (3 * a + 2 * b + cReal)
  let c := cReal + z
  let p := W - a
  have ha_le_W : a ≤ W := by omega
  have h2bc : 2 * b + c = 3 * p := by omega
  have hb_gt_p : p < b := hbp
  let g := b - p
  have h2gc : 2 * g + c = p := by omega
  let s := (W + 1) / 2
  let m := g + c / 2
  let v := (3 * W + 1) / 2
  let firstGap := s - c % 2 - m
  have hq_char : ∀ i : Fin ds.length,
      (i.val < a → quotaAt ds (3 * W) i = 3 ∧ W ≤ ds[i]) ∧
      (a ≤ i.val ∧ i.val < a + b → quotaAt ds (3 * W) i = 2 ∧ v ≤ ds[i]) ∧
      (a + b ≤ i.val ∧ i.val < a + b + cReal → quotaAt ds (3 * W) i = 1 ∧ 2 * W + 1 ≤ ds[i]) ∧
      (a + b + cReal ≤ i.val → quotaAt ds (3 * W) i = 0) := by
    intro i
    have hle1 := sorted_getElem_le_iff_lt_countLe hsort ((3 * W - 1) / 2) i
    have hle2 := sorted_getElem_le_iff_lt_countLe hsort (2 * W) i
    have hle3 := sorted_getElem_le_iff_lt_countLe hsort (3 * W) i
    have hW_i := hW_le ds[i] (List.getElem_mem i.isLt)
    have h1 : countLe ds ((3 * W - 1) / 2) = a := rfl
    have h2 : countLe ds (2 * W) = a + b := by dsimp only [a, b]; omega
    have h3 : countLe ds (3 * W) = a + b + cReal := by dsimp only [a, b, cReal]; omega
    rw [h1] at hle1; rw [h2] at hle2; rw [h3] at hle3
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hi
      have hd1 : ds[i] ≤ (3 * W - 1) / 2 := hle1.mpr hi
      refine ⟨?_, hW_i⟩; unfold quotaAt; split <;> split <;> split <;> omega
    · rintro ⟨hi1, hi2⟩
      have hd1 : ¬(ds[i] ≤ (3 * W - 1) / 2) := fun h => by have := hle1.mp h; omega
      have hd2 : ds[i] ≤ 2 * W := hle2.mpr hi2
      refine ⟨?_, by omega⟩; unfold quotaAt; split <;> split <;> split <;> omega
    · rintro ⟨hi1, hi2⟩
      have hd2 : ¬(ds[i] ≤ 2 * W) := fun h => by have := hle2.mp h; omega
      have hd3 : ds[i] ≤ 3 * W := hle3.mpr hi2
      refine ⟨?_, by omega⟩; unfold quotaAt; split <;> split <;> split <;> omega
    · intro hi
      have hd3 : ¬(ds[i] ≤ 3 * W) := fun h => by have := hle3.mp h; omega
      unfold quotaAt; split <;> split <;> split <;> omega
  refine ⟨{
    visits := fun i => case1Vis W a b cReal c g s m firstGap i.val
    length_eq := fun i => by
      unfold case1Vis
      have hq := hq_char i
      by_cases h1 : i.val < a
      · simp [h1, (hq.1 h1).1]
      · by_cases h2 : i.val < a + b
        · simp only [h1, h2, ↓reduceIte, (hq.2.1 ⟨by omega, h2⟩).1]
          split
          · split
            · rfl
            · split <;> rfl
          · split
            · split <;> rfl
            · rfl
        · by_cases h3 : i.val < a + b + cReal
          · simp only [h1, h2, h3, ↓reduceIte, (hq.2.2.1 ⟨by omega, h3⟩).1]
            split
            · split <;> rfl
            · rfl
          · simp [h1, h2, h3, hq.2.2.2 (by omega)]
    valid := fun i => by
      unfold case1Vis
      have hq := hq_char i
      by_cases h1 : i.val < a
      · simp only [h1, ↓reduceIte, validVisits_three_iff]
        have hd := (hq.1 h1).2
        split <;> omega
      · by_cases h2 : i.val < a + b
        · simp only [h1, h2, ↓reduceIte]
          have hd : v ≤ ds[i] := (hq.2.1 ⟨by omega, h2⟩).2
          by_cases hk1 : i.val - a < 3 * g
          · simp only [hk1, ↓reduceIte]
            have hok := case1_pair_ok hW_pos (col := (i.val - a) / 3 + 1) (d := ds[i])
              (by omega) (by omega) hd
            by_cases hm0 : (i.val - a) % 3 = 0
            · simp only [hm0, ↓reduceIte]; exact hok.1
            · by_cases hm1 : (i.val - a) % 3 = 1
              · simp only [hm1, ↓reduceIte, Nat.one_ne_zero]; exact hok.2.1
              · simp only [hm0, hm1, ↓reduceIte]; exact hok.2.2
          · by_cases hk2 : i.val - a < 3 * g + 2 * (c / 2)
            · simp only [hk1, hk2, ↓reduceIte]
              have hok := case1_pair_ok hW_pos (col := g + (i.val - a - 3 * g) / 2 + 1)
                (d := ds[i]) (by omega) (by omega) hd
              by_cases hm0 : (i.val - a - 3 * g) % 2 = 0
              · simp only [hm0, ↓reduceIte]; exact hok.2.1
              · simp only [hm0, ↓reduceIte]; exact hok.2.2
            · simp only [hk1, hk2, ↓reduceIte, validVisits_two_iff]
              omega
        · by_cases h3 : i.val < a + b + cReal
          · simp only [h1, h2, h3, ↓reduceIte]
            have hd : 2 * W + 1 ≤ ds[i] := (hq.2.2.1 ⟨by omega, h3⟩).2
            by_cases hk1 : i.val - (a + b) < 2 * (c / 2)
            · simp only [hk1, ↓reduceIte]
              by_cases hm0 : (i.val - (a + b)) % 2 = 0
              · simp only [hm0, ↓reduceIte, validVisits_one_iff]; omega
              · simp only [hm0, ↓reduceIte, validVisits_one_iff]; omega
            · simp only [hk1, ↓reduceIte, validVisits_one_iff]; omega
          · simp [h1, h2, h3]
    disjoint := fun i j t hi hj =>
      Fin.ext (case1Vis_disjoint hW_pos ha_le_W rfl h2bc (by omega) hb_gt_p rfl rfl rfl rfl hi hj)
  }⟩

/-- Case 2 (`b ≤ p`): Triples take columns `p + 1, ..., W`; pairs take first visits from
non-triple dates in `(2W + q - v, 3W - v]` and returns at `2W + q + 1, ..., 2W + q + b`;
singles take remaining free dates in `[1, 2W]` and then `2W + 1, ..., 2W + q`. -/
private theorem mixed_horizon_base_case2 {ds : List Nat} (hsort : Sorted ds)
    (W : Nat) (hW_pos : 0 < W) (hW_le : ∀ d ∈ ds, W ≤ d)
    (hP : ∀ u, 3 * W ≤ u → restorationCount ds u ≤ u)
    (hbp : countLe ds (2 * W) - countLe ds ((3 * W - 1) / 2) ≤ W - countLe ds ((3 * W - 1) / 2)) :
    MixedFeasible ds (quotaAt ds (3 * W)) := by
  let a := countLe ds ((3 * W - 1) / 2)
  let b := countLe ds (2 * W) - a
  let cReal := countLe ds (3 * W) - (a + b)
  have ha_le_ab : a ≤ countLe ds (2 * W) := countLe_mono (by omega)
  have hab_le_abc : countLe ds (2 * W) ≤ countLe ds (3 * W) := countLe_mono (by omega)
  have hP3W : restorationCount ds (3 * W) ≤ 3 * W := hP (3 * W) (Nat.le_refl _)
  have hP_eq : restorationCount ds (3 * W) = 3 * a + 2 * b + cReal := by
    unfold restorationCount
    have h1 : 2 * (3 * W) / 3 = 2 * W := by omega
    rw [h1]; dsimp only [a, b, cReal]; omega
  let z := 3 * W - (3 * a + 2 * b + cReal)
  let c := cReal + z
  let p := W - a
  have ha_le_W : a ≤ W := by omega
  have hb_le_p : b ≤ p := hbp
  let q := p - b
  have hc_eq : c = b + 3 * q := by omega
  let v := (3 * W + 1) / 2
  let isNonTriple (t : Nat) : Bool := decide ((t - 1) % W < p)
  let L_I := 2 * W + q - v + 1
  let I_list := (List.range (W - q)).map (fun j => L_I + j)
  let avail := I_list.filter isNonTriple
  have havail_len : b ≤ avail.length := by
    have h := count_good_mod_in_interval W p L_I (W - q) hW_pos (by omega) (by omega) (by omega)
    dsimp only [avail, I_list, isNonTriple] at *
    omega
  let pairFirsts := avail.take b
  have hpf_len : pairFirsts.length = b := by
    rw [List.length_take]; omega
  have havail_pw : avail.Pairwise (· < ·) := by
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {x y} h => by omega)
  have hpf_pw : pairFirsts.Pairwise (· < ·) := havail_pw.take
  have hpf_nodup : pairFirsts.Nodup := hpf_pw.imp Nat.ne_of_lt
  have hpf_mem_I : ∀ t ∈ pairFirsts, L_I ≤ t ∧ t ≤ 3 * W - v ∧ (t - 1) % W < p := by
    intro t ht
    have h1 := List.mem_of_mem_take ht
    have h2 := List.mem_filter.mp h1
    rcases List.mem_map.mp h2.1 with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have h3 : (L_I + j - 1) % W < p := by simpa [isNonTriple] using h2.2
    exact ⟨by omega, by omega, h3⟩
  let earlyAll := ((List.range (2 * W)).map (fun j => j + 1)).filter isNonTriple
  let freeEarly := earlyAll.filter (fun t => !pairFirsts.contains t)
  have hearlyAll_nodup : earlyAll.Nodup := by
    have hpw : ((List.range (2 * W)).map (fun j => j + 1)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun {x y} h => by omega)
    exact (hpw.imp Nat.ne_of_lt).filter _
  have hfreeEarly_nodup : freeEarly.Nodup := hearlyAll_nodup.filter _
  have hearlyAll_len : earlyAll.length = 2 * p := by
    have hsplit : (List.range (2 * W)).map (fun j => j + 1) =
        (List.range W).map (fun j => j + 1) ++ (List.range W).map (fun j => W + j + 1) := by
      have h2W : 2 * W = W + W := by omega
      rw [h2W, List.range_add, List.map_append, List.map_map]; rfl
    rw [show earlyAll = ((List.range (2 * W)).map (fun j => j + 1)).filter isNonTriple from rfl,
      hsplit, List.filter_append, List.length_append]
    have hrangeW : List.range W = List.range p ++ (List.range (W - p)).map (p + ·) := by
      rw [← List.range_add]; congr 1; omega
    have hhalf1 : ((List.range W).map (fun j => j + 1)).filter isNonTriple =
        (List.range p).map (fun j => j + 1) := by
      rw [hrangeW, List.map_append, List.filter_append]
      have hf1 : ((List.range p).map (fun j => j + 1)).filter isNonTriple =
          (List.range p).map (fun j => j + 1) := by
        rw [List.filter_eq_self]
        intro t ht
        rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        simp only [isNonTriple, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega : j < W),
          decide_eq_true_eq]
        omega
      have hf2 : (((List.range (W - p)).map (p + ·)).map (fun j => j + 1)).filter isNonTriple = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
        rcases List.mem_map.mp hj with ⟨x, hx, rfl⟩
        rw [List.mem_range] at hx
        simp only [isNonTriple, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega : p + x < W),
          decide_eq_true_eq]
        omega
      rw [hf1, hf2, List.append_nil]
    have hhalf2 : ((List.range W).map (fun j => W + j + 1)).filter isNonTriple =
        (List.range p).map (fun j => W + j + 1) := by
      rw [hrangeW, List.map_append, List.filter_append]
      have hf1 : ((List.range p).map (fun j => W + j + 1)).filter isNonTriple =
          (List.range p).map (fun j => W + j + 1) := by
        rw [List.filter_eq_self]
        intro t ht
        rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        simp only [isNonTriple, Nat.add_sub_cancel, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : j < W), decide_eq_true_eq]
        omega
      have hf2 : (((List.range (W - p)).map (p + ·)).map (fun j => W + j + 1)).filter isNonTriple = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
        rcases List.mem_map.mp hj with ⟨x, hx, rfl⟩
        rw [List.mem_range] at hx
        simp only [isNonTriple, Nat.add_sub_cancel, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : p + x < W), decide_eq_true_eq]
        omega
      rw [hf1, hf2, List.append_nil]
    rw [hhalf1, hhalf2, List.length_map, List.length_map, List.length_range]
    omega
  have hpf_sub_early : ∀ t ∈ pairFirsts, t ∈ earlyAll := by
    intro t ht
    have hm := hpf_mem_I t ht
    rw [List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    simp [isNonTriple, hm.2.2]
  have hfreeEarly_len : freeEarly.length = b + 2 * q := by
    have hsplit := length_filter_add_not earlyAll (fun t => pairFirsts.contains t)
    have hboth : (earlyAll.filter (fun t => pairFirsts.contains t)).length = pairFirsts.length := by
      have hnd1 : (earlyAll.filter (fun t => pairFirsts.contains t)).Nodup :=
        hearlyAll_nodup.filter _
      have hle1 : (earlyAll.filter (fun t => pairFirsts.contains t)).length ≤ pairFirsts.length :=
        nodup_length_le_of_subset hnd1 (fun t ht => by
          have := (List.mem_filter.mp ht).2
          simpa [List.contains_iff_mem] using this)
      have hle2 : pairFirsts.length ≤ (earlyAll.filter (fun t => pairFirsts.contains t)).length :=
        nodup_length_le_of_subset hpf_nodup (fun t ht => List.mem_filter.mpr
          ⟨hpf_sub_early t ht, by simpa [List.contains_iff_mem] using ht⟩)
      omega
    have hfe_eq : freeEarly = earlyAll.filter (fun t => !pairFirsts.contains t) := rfl
    rw [← hfe_eq] at hsplit
    omega
  have hq_char : ∀ i : Fin ds.length,
      (i.val < a → quotaAt ds (3 * W) i = 3 ∧ W ≤ ds[i]) ∧
      (a ≤ i.val ∧ i.val < a + b → quotaAt ds (3 * W) i = 2 ∧ v ≤ ds[i]) ∧
      (a + b ≤ i.val ∧ i.val < a + b + cReal → quotaAt ds (3 * W) i = 1 ∧ 2 * W + 1 ≤ ds[i]) ∧
      (a + b + cReal ≤ i.val → quotaAt ds (3 * W) i = 0) := by
    intro i
    have hle1 := sorted_getElem_le_iff_lt_countLe hsort ((3 * W - 1) / 2) i
    have hle2 := sorted_getElem_le_iff_lt_countLe hsort (2 * W) i
    have hle3 := sorted_getElem_le_iff_lt_countLe hsort (3 * W) i
    have hW_i := hW_le ds[i] (List.getElem_mem i.isLt)
    have h1 : countLe ds ((3 * W - 1) / 2) = a := rfl
    have h2 : countLe ds (2 * W) = a + b := by dsimp only [a, b]; omega
    have h3 : countLe ds (3 * W) = a + b + cReal := by dsimp only [a, b, cReal]; omega
    rw [h1] at hle1; rw [h2] at hle2; rw [h3] at hle3
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hi; refine ⟨?_, hW_i⟩
      have hd1 := hle1.mpr hi; unfold quotaAt; split <;> split <;> split <;> omega
    · rintro ⟨hi1, hi2⟩
      have hd1 : ¬(ds[i] ≤ (3 * W - 1) / 2) := fun h => by have := hle1.mp h; omega
      have hd2 := hle2.mpr hi2
      refine ⟨?_, by omega⟩; unfold quotaAt; split <;> split <;> split <;> omega
    · rintro ⟨hi1, hi2⟩
      have hd2 : ¬(ds[i] ≤ 2 * W) := fun h => by have := hle2.mp h; omega
      have hd3 := hle3.mpr hi2
      refine ⟨?_, by omega⟩; unfold quotaAt; split <;> split <;> split <;> omega
    · intro hi
      have hd3 : ¬(ds[i] ≤ 3 * W) := fun h => by have := hle3.mp h; omega
      unfold quotaAt; split <;> split <;> split <;> omega
  have hlate_single_valid : ∀ (i : Fin ds.length),
      a + b + (b + 2 * q) ≤ i.val → i.val < a + b + cReal →
      2 * W + 1 + (i.val - (a + b) - (b + 2 * q)) ≤ ds[i] := by
    intro i hi1 hi2
    let idx := i.val - (a + b) - (b + 2 * q) + 1
    have hd_gt : 2 * W + 1 ≤ ds[i] := (hq_char i).2.2.1 ⟨by omega, hi2⟩ |>.2
    let u := (3 * ds[i] + 1) / 2
    have hu_ge : 3 * W ≤ u := by omega
    have hPu := hP u hu_ge
    have hN1 : a + b + cReal ≤ countLe ds u := by
      have : countLe ds (3 * W) ≤ countLe ds u := countLe_mono hu_ge
      dsimp only [a, b, cReal] at *; omega
    have hN2 : i.val + 1 ≤ countLe ds (2 * u / 3) := by
      have hd_le : ds[i] ≤ 2 * u / 3 := by omega
      have hlt := (sorted_getElem_le_iff_lt_countLe hsort (2 * u / 3) i).mp hd_le
      omega
    have hN3 : a ≤ countLe ds ((u - 1) / 2) := countLe_mono (by omega)
    have hP_lb : 3 * W + 2 * idx ≤ restorationCount ds u := by
      unfold restorationCount
      omega
    omega
  let vis (i : Fin ds.length) : List Nat :=
    if h1 : i.val < a then
      let col := p + 1 + i.val
      [col, W + col, 2 * W + col]
    else if h2 : i.val < a + b then
      let k := i.val - a
      [pairFirsts[k]'(by omega), 2 * W + q + 1 + k]
    else if h3 : i.val < a + b + cReal then
      let k := i.val - (a + b)
      if hk : k < b + 2 * q then
        [freeEarly[k]'(by omega)]
      else
        [2 * W + 1 + (k - (b + 2 * q))]
    else
      []
  have htriple_mod : ∀ (k : Nat), k < a → ∀ t ∈ [p + 1 + k, W + (p + 1 + k), 2 * W + (p + 1 + k)],
      p ≤ (t - 1) % W ∧ (t - 1) % W = p + k := by
    intro k hk t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    have hlt : p + k < W := by omega
    rcases ht with rfl | rfl | rfl
    · have : p + 1 + k - 1 = p + k := by omega
      rw [this, Nat.mod_eq_of_lt hlt]; omega
    · have : W + (p + 1 + k) - 1 = W + (p + k) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]; omega
    · have : 2 * W + (p + 1 + k) - 1 = (p + k) + W * 2 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; omega
  have hfreeEarly_prop : ∀ t ∈ freeEarly, 1 ≤ t ∧ t ≤ 2 * W ∧ (t - 1) % W < p ∧ t ∉ pairFirsts := by
    intro t ht
    rcases List.mem_filter.mp ht with ⟨he, hnot⟩
    rcases List.mem_filter.mp he with ⟨hr, hmod⟩
    rcases List.mem_map.mp hr with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simpa [isNonTriple] using hmod
    · simpa [List.contains_iff_mem] using hnot
  refine ⟨{
    visits := vis
    length_eq := fun i => by
      dsimp only [vis]
      have hq := hq_char i
      by_cases h1 : i.val < a
      · simp [h1, (hq.1 h1).1]
      · by_cases h2 : i.val < a + b
        · simp [h1, h2, (hq.2.1 ⟨by omega, h2⟩).1]
        · by_cases h3 : i.val < a + b + cReal
          · by_cases hk : i.val - (a + b) < b + 2 * q
            · simp [h1, h2, h3, hk, (hq.2.2.1 ⟨by omega, h3⟩).1]
            · simp [h1, h2, h3, hk, (hq.2.2.1 ⟨by omega, h3⟩).1]
          · simp [h1, h2, h3, hq.2.2.2 (by omega)]
    valid := fun i => by
      dsimp only [vis]
      have hq := hq_char i
      by_cases h1 : i.val < a
      · simp only [h1, ↓reduceDIte, validVisits_three_iff]
        have hd := (hq.1 h1).2; omega
      · by_cases h2 : i.val < a + b
        · simp only [h1, h2, ↓reduceDIte, validVisits_two_iff]
          have hd := (hq.2.1 ⟨by omega, h2⟩).2
          have hk_lt : i.val - a < pairFirsts.length := by omega
          have hmem := hpf_mem_I pairFirsts[i.val - a] (List.getElem_mem hk_lt)
          have hge := pairwise_lt_getElem_ge hpf_pw L_I (fun x hx => (hpf_mem_I x hx).1) (i.val - a) hk_lt
          dsimp only [L_I, v, q, p] at hmem hge ⊢
          omega
        · by_cases h3 : i.val < a + b + cReal
          · by_cases hk : i.val - (a + b) < b + 2 * q
            · simp only [h1, h2, h3, hk, ↓reduceDIte, validVisits_one_iff]
              have hd := (hq.2.2.1 ⟨by omega, h3⟩).2
              have hm := hfreeEarly_prop freeEarly[i.val - (a + b)] (List.getElem_mem (by omega))
              omega
            · simp only [h1, h2, h3, hk, ↓reduceDIte, validVisits_one_iff]
              have hbd := hlate_single_valid i (by omega) h3
              omega
          · simp [h1, h2, h3]
    disjoint := fun i j t hi hj => by
      have hclass : ∀ (r : Fin ds.length), t ∈ vis r →
          (r.val < a ∧ p ≤ (t - 1) % W ∧ (t - 1) % W = p + r.val) ∨
          (a ≤ r.val ∧ r.val < a + b ∧
            ((∃ hlt : r.val - a < pairFirsts.length,
                t = pairFirsts[r.val - a]'hlt ∧ t ∈ pairFirsts ∧ t ≤ 2 * W ∧ (t - 1) % W < p) ∨
             (t = 2 * W + q + 1 + (r.val - a) ∧ 2 * W + q + 1 ≤ t ∧ t ≤ 2 * W + p ∧ (t - 1) % W < p))) ∨
          (a + b ≤ r.val ∧ r.val < a + b + cReal ∧
            ((∃ hk : r.val - (a + b) < freeEarly.length,
                t = freeEarly[r.val - (a + b)]'hk ∧ t ≤ 2 * W ∧ (t - 1) % W < p ∧ t ∉ pairFirsts) ∨
             (b + 2 * q ≤ r.val - (a + b) ∧ t = 2 * W + 1 + (r.val - (a + b) - (b + 2 * q)) ∧
                2 * W + 1 ≤ t ∧ t ≤ 2 * W + q ∧ (t - 1) % W < p))) := by
        intro r hr
        dsimp only [vis] at hr
        by_cases h1 : r.val < a
        · simp only [h1, ↓reduceDIte] at hr
          left
          have hm := htriple_mod r.val h1 t hr
          exact ⟨h1, hm.1, hm.2⟩
        · by_cases h2 : r.val < a + b
          · simp only [h1, h2, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hr
            right; left
            refine ⟨by omega, h2, ?_⟩
            rcases hr with rfl | rfl
            · left
              have hlt : r.val - a < pairFirsts.length := by omega
              have hm := List.getElem_mem hlt
              have hI := hpf_mem_I _ hm
              exact ⟨hlt, rfl, hm, by omega, hI.2.2⟩
            · right
              have hmod : (2 * W + q + 1 + (r.val - a) - 1) % W < p := by
                have : 2 * W + q + 1 + (r.val - a) - 1 = (q + (r.val - a)) + W * 2 := by omega
                rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
              exact ⟨rfl, by omega, by omega, hmod⟩
          · by_cases h3 : r.val < a + b + cReal
            · by_cases hk : r.val - (a + b) < b + 2 * q
              · simp only [h1, h2, h3, hk, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                right; right
                have hlt : r.val - (a + b) < freeEarly.length := by omega
                refine ⟨by omega, h3, Or.inl ⟨hlt, hr, ?_⟩⟩
                have hm := hfreeEarly_prop _ (hr ▸ List.getElem_mem hlt)
                exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩
              · simp only [h1, h2, h3, hk, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                right; right
                have hmod : (2 * W + 1 + (r.val - (a + b) - (b + 2 * q)) - 1) % W < p := by
                  have : 2 * W + 1 + (r.val - (a + b) - (b + 2 * q)) - 1 =
                      (r.val - (a + b) - (b + 2 * q)) + W * 2 := by omega
                  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
                refine ⟨by omega, h3, Or.inr ⟨by omega, hr, by omega, by omega, ?_⟩⟩
                rw [hr]; exact hmod
            · simp only [h1, h2, h3, ↓reduceDIte] at hr; cases hr
      rcases hclass i hi with ⟨hi1, himod1, himod2⟩ | ⟨hi1, hi2, hip⟩ | ⟨hi1, hi2, his⟩
      · rcases hclass j hj with ⟨hj1, _, hjmod2⟩ | ⟨_, _, hjp⟩ | ⟨_, _, hjs⟩
        · exact Fin.ext (by omega)
        · rcases hjp with ⟨_, _, _, _, hmod⟩ | ⟨_, _, _, hmod⟩ <;> omega
        · rcases hjs with ⟨_, _, _, hmod, _⟩ | ⟨_, _, _, _, hmod⟩ <;> omega
      · rcases hclass j hj with ⟨_, hjmod1, _⟩ | ⟨hj1, hj2, hjp⟩ | ⟨_, _, hjs⟩
        · rcases hip with ⟨_, _, _, _, hmod⟩ | ⟨_, _, _, hmod⟩ <;> omega
        · rcases hip with ⟨hlti, ht1, _, hle1, _⟩ | ⟨ht1, hge1, _, _⟩ <;>
          rcases hjp with ⟨hltj, ht2, _, hle2, _⟩ | ⟨ht2, hge2, _, _⟩
          · have heq : pairFirsts[i.val - a]'hlti = pairFirsts[j.val - a]'hltj := by omega
            have hidx := nodup_getElem_inj hpf_nodup hlti hltj heq
            exact Fin.ext (by omega)
          · omega
          · omega
          · exact Fin.ext (by omega)
        · rcases hip with ⟨_, _, hmem, hle1, _⟩ | ⟨_, hge1, _, _⟩ <;>
          rcases hjs with ⟨_, _, _, _, hnot⟩ | ⟨_, _, _, hle2, _⟩
          · exact absurd hmem hnot
          · omega
          · omega
          · omega
      · rcases hclass j hj with ⟨_, hjmod1, _⟩ | ⟨_, _, hjp⟩ | ⟨hj1, hj2, hjs⟩
        · rcases his with ⟨_, _, _, hmod, _⟩ | ⟨_, _, _, _, hmod⟩ <;> omega
        · rcases his with ⟨_, _, _, _, hnot⟩ | ⟨_, _, _, hle1, _⟩ <;>
          rcases hjp with ⟨_, _, hmem, _, _⟩ | ⟨_, hge2, _, _⟩
          · exact absurd hmem hnot
          · omega
          · omega
          · omega
        · rcases his with ⟨hki, ht1, hle1, _, _⟩ | ⟨hki, ht1, hge1, _, _⟩ <;>
          rcases hjs with ⟨hkj, ht2, hle2, _, _⟩ | ⟨hkj, ht2, hge2, _, _⟩
          · have heq : freeEarly[i.val - (a + b)]'hki = freeEarly[j.val - (a + b)]'hkj := by omega
            have hidx := nodup_getElem_inj hfreeEarly_nodup hki hkj heq
            exact Fin.ext (by omega)
          · omega
          · omega
          · exact Fin.ext (by omega)
  }⟩

/-! ## Section 6: Main theorem and sharpness -/

/-- **Mixed-horizon theorem (`mixed_horizon.md`)**:
If `W > 0` is a lower bound on all deadlines in `ds` and
`P(u) = N(u) + N(⌊2u/3⌋) + N(⌊(u-1)/2⌋) ≤ u` for every `u ≥ 3 W`,
then `Feasible 3 ds` (with no density hypothesis). -/
theorem mixed_horizon {ds : List Nat} (hpos : AllPos ds) {W : Nat} (hW_pos : 0 < W)
    (hW_le : ∀ d ∈ ds, W ≤ d)
    (hP : ∀ u, 3 * W ≤ u → restorationCount ds u ≤ u) :
    Feasible 3 ds := by
  let ds' := ds.mergeSort (fun a b => decide (a ≤ b))
  have hperm : ds'.Perm ds := List.mergeSort_perm ds _
  have hsort : Sorted ds' :=
    (List.pairwise_mergeSort
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) ds).imp (fun {a b} h => by simpa using h)
  have hpos' : AllPos ds' := (allPos_perm hperm).mpr hpos
  have hW_le' : ∀ d ∈ ds', W ≤ d := fun d hd => hW_le d (hperm.mem_iff.mp hd)
  have hP' : ∀ u, 3 * W ≤ u → restorationCount ds' u ≤ u := fun u hu => by
    rw [restorationCount_perm hperm]; exact hP u hu
  have hbase : MixedFeasible ds' (quotaAt ds' (3 * W)) := by
    by_cases hbp : W - countLe ds' ((3 * W - 1) / 2) <
        countLe ds' (2 * W) - countLe ds' ((3 * W - 1) / 2)
    · exact mixed_horizon_base_case1 hsort W hW_pos hW_le' (hP' (3 * W) (Nat.le_refl _)) hbp
    · exact mixed_horizon_base_case2 hsort W hW_pos hW_le' hP' (by omega)
  have hfeas' : Feasible 3 ds' := restore_from_threshold hpos' (3 * W) hP' hbase
  exact (feasible_perm hperm).mp hfeas'

/-- **Sharpness of the mixed-horizon bound (`mixed_horizon.md`)**:
For every `W ≥ 1`, `W` tasks of deadline `W` together with one task of deadline `2W + 1`
have `P(3W) = 3W + 1` and admit no 3-visit schedule. -/
theorem mixed_horizon_sharp {W : Nat} (hW : 0 < W) :
    ¬ Feasible 3 (List.replicate W W ++ [2 * W + 1]) := by
  rintro ⟨S⟩
  let ds := List.replicate W W ++ [2 * W + 1]
  have hlen_ds : ds.length = W + 1 := by simp [ds]
  have hfirst_bound : ∀ (i : Fin ds.length), i.val < W →
      ∀ t ∈ S.visits i, 1 ≤ t ∧ t ≤ 3 * W := by
    intro i hi t ht
    have hd : ds[i] = W := by
      change (List.replicate W W ++ [2 * W + 1])[i.val] = W
      rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]
    have hv := S.valid i
    rw [hd] at hv
    have hl := S.length_eq i
    match hvs : S.visits i with
    | [a, b, c] =>
      rw [hvs, validVisits_three_iff] at hv
      rw [hvs] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rw [hvs] at hl; simp at hl
  let last : Fin ds.length := ⟨W, by omega⟩
  have hlast_d : ds[last] = 2 * W + 1 := by
    change (List.replicate W W ++ [2 * W + 1])[W] = 2 * W + 1
    rw [List.getElem_append_right (by simp)]
    simp
  have hlast_ne : S.visits last ≠ [] := by
    intro h; have := S.length_eq last; rw [h] at this; simp at this
  let t₀ := (S.visits last).head hlast_ne
  have ht₀_mem : t₀ ∈ S.visits last := List.head_mem hlast_ne
  have ht₀_bounds : 1 ≤ t₀ ∧ t₀ ≤ 3 * W := by
    have hv := S.valid last
    rw [hlast_d] at hv
    match hvs : S.visits last with
    | a :: rest =>
      have ha : t₀ = a := by dsimp only [t₀]; simp [hvs]
      rw [hvs, ValidVisits, ValidVisitsFrom] at hv
      omega
    | [] => exact absurd hvs hlast_ne
  let f : Fin (3 * W + 1) → Nat := fun idx =>
    if h : idx.val < 3 * W then
      let task : Fin ds.length := ⟨idx.val / 3, by omega⟩
      (S.visits task)[idx.val % 3]'(by rw [S.length_eq]; omega)
    else
      t₀
  have hf_bounds : ∀ idx : Fin (3 * W + 1), 1 ≤ f idx ∧ f idx ≤ 3 * W := by
    intro idx
    dsimp only [f]
    by_cases h : idx.val < 3 * W
    · simp only [h, ↓reduceDIte]
      exact hfirst_bound ⟨idx.val / 3, by omega⟩ (show idx.val / 3 < W by omega) _ (List.getElem_mem _)
    · simp only [h, ↓reduceDIte]
      exact ht₀_bounds
  rcases pigeonhole_range f hf_bounds (by omega) with ⟨i₁, i₂, hlt, heq⟩
  dsimp only [f] at heq
  by_cases h1 : i₁.val < 3 * W <;> by_cases h2 : i₂.val < 3 * W
  · simp only [h1, h2, ↓reduceDIte] at heq
    let t1 : Fin ds.length := ⟨i₁.val / 3, by omega⟩
    let t2 : Fin ds.length := ⟨i₂.val / 3, by omega⟩
    have hm1 : (S.visits t1)[i₁.val % 3]'(by rw [S.length_eq]; omega) ∈ S.visits t1 :=
      List.getElem_mem _
    have hm2 : (S.visits t2)[i₂.val % 3]'(by rw [S.length_eq]; omega) ∈ S.visits t2 :=
      List.getElem_mem _
    have hteq : t1 = t2 := S.disjoint t1 t2 _ hm1 (heq ▸ hm2)
    have hdiv : i₁.val / 3 = i₂.val / 3 := congrArg Fin.val hteq
    have hnd := validVisits_nodup (S.valid t1)
    have hcast : ∀ (a b : Fin ds.length) (hab : a = b) (p₁ p₂ : Nat)
        (hp₁ : p₁ < (S.visits a).length) (hp₂ : p₂ < (S.visits b).length),
        (S.visits a)[p₁]'hp₁ = (S.visits b)[p₂]'hp₂ →
        (S.visits a)[p₁]'hp₁ = (S.visits a)[p₂]'(hab ▸ hp₂) := by
      rintro a _ rfl _ _ _ _ h; exact h
    have heq' := hcast t1 t2 hteq (i₁.val % 3) (i₂.val % 3) (by rw [S.length_eq]; omega)
      (by rw [S.length_eq]; omega) heq
    have hmod_val := nodup_getElem_inj hnd (by rw [S.length_eq]; omega) (by rw [S.length_eq]; omega) heq'
    omega
  · simp only [h1, h2, ↓reduceDIte] at heq
    let t1 : Fin ds.length := ⟨i₁.val / 3, by omega⟩
    have hm1 : (S.visits t1)[i₁.val % 3]'(by rw [S.length_eq]; omega) ∈ S.visits t1 :=
      List.getElem_mem _
    have hteq : t1 = last := S.disjoint t1 last _ hm1 (heq ▸ ht₀_mem)
    have := congrArg Fin.val hteq
    dsimp only [t1, last] at this; omega
  · simp only [h1, h2, ↓reduceDIte] at heq
    let t2 : Fin ds.length := ⟨i₂.val / 3, by omega⟩
    have hm2 : (S.visits t2)[i₂.val % 3]'(by rw [S.length_eq]; omega) ∈ S.visits t2 :=
      List.getElem_mem _
    have hteq : last = t2 := S.disjoint last t2 _ ht₀_mem (heq ▸ hm2)
    have := congrArg Fin.val hteq
    dsimp only [t2, last] at this; omega
  · omega

end Pinwheel.ThreeVisits
