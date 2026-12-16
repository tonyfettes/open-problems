import Pinwheel.ThreeVisits.ShiftedGuards.StepLayout

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Early + late visit assignment and tail packing (`shifted_guards.md`, Section 8)

Given any `StepLayout I` (for `a < 2t`), constructs the complete visit assignment
for all `a + t` early tasks (guards, pair members, crossings, long tasks) and `q` late singles,
verifies every visit gap, verifies the day-owner map for pairwise disjointness, and verifies
exact row-1/2/3/tail day support (disjoint from `CommonAssignment.day_support`).
-/

/-! ## 1. Key rank and `StepLayout.allKeys` properties -/

/-- Key rank `ρ(y) = countLe S.allKeys y` of a final key `y` in `S.allKeys`. -/
def keyRank {I : ReducedInput} (S : StepLayout I) (y : Nat) : Nat :=
  OuterPressure.countLe S.allKeys y

private theorem nodup_map_finRange_inj {n : Nat} {f : Fin n → Nat}
    (hnd : ((List.finRange n).map f).Nodup) (i₁ i₂ : Fin n) (heq : f i₁ = f i₂) :
    i₁ = i₂ := by
  have hp := List.pairwise_iff_getElem.mp hnd
  have h1 : i₁.val < ((List.finRange n).map f).length := by simp
  have h2 : i₂.val < ((List.finRange n).map f).length := by simp
  by_cases hlt : i₁.val < i₂.val
  · have hne := hp i₁.val i₂.val h1 h2 hlt
    simp only [List.getElem_map, List.getElem_finRange] at hne
    exact absurd heq hne
  · by_cases hgt : i₂.val < i₁.val
    · have hne := hp i₂.val i₁.val h2 h1 hgt
      simp only [List.getElem_map, List.getElem_finRange] at hne
      exact absurd heq.symm hne
    · exact Fin.ext (by omega)

private theorem nodup_map_finRange_of_inj {n : Nat} {f : Fin n → Nat}
    (hinj : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) :
    ((List.finRange n).map f).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro a b ha hb hab heq
  simp only [List.getElem_map, List.getElem_finRange] at heq
  have ha' : a < n := by simp at ha; exact ha
  have hb' : b < n := by simp at hb; exact hb
  have hfin : (⟨a, ha'⟩ : Fin n) = ⟨b, hb'⟩ := hinj ⟨a, ha'⟩ ⟨b, hb'⟩ heq
  have := congrArg Fin.val hfin
  dsimp only at this
  omega

private theorem allKeys_nodup {I : ReducedInput} (S : StepLayout I) : S.allKeys.Nodup := by
  unfold StepLayout.allKeys
  rw [S.finalKeys_perm.nodup_iff]
  refine List.nodup_append.mpr ⟨nodup_map_finRange_of_inj S.guardInitKey_inj, S.stepCols_nodup, ?_⟩
  intro x hx y hy hxy
  rw [List.mem_map] at hx
  rcases hx with ⟨k, _, rfl⟩
  exact S.Z_disj_step (S.guardInitKey_mem_Z k) (hxy ▸ hy)

private theorem allKeys_length {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I) :
    S.allKeys.length = I.m := by
  have hPm := I.P_le_m ha
  unfold StepLayout.allKeys
  simp only [List.length_append, List.length_map, List.length_finRange]
  unfold ReducedInput.G
  omega

private theorem allKeys_bounds {I : ReducedInput} (S : StepLayout I) {y : Nat} (hy : y ∈ S.allKeys) :
    1 ≤ y ∧ y ≤ I.D := by
  have hmem := S.finalKeys_perm.mem_iff.mp hy
  rcases List.mem_append.mp hmem with h1 | h2
  · rw [List.mem_map] at h1
    rcases h1 with ⟨k, _, rfl⟩
    exact S.Z_bounds (S.guardInitKey_mem_Z k)
  · exact S.stepCols_bounds y h2

private theorem allKeys_mem_Z_or_step {I : ReducedInput} (S : StepLayout I)
    {y : Nat} (hy : y ∈ S.allKeys) : y ∈ S.Z ∨ y ∈ S.stepCols := by
  have hmem := S.finalKeys_perm.mem_iff.mp hy
  rcases List.mem_append.mp hmem with h1 | h2
  · rw [List.mem_map] at h1
    rcases h1 with ⟨k, _, rfl⟩
    exact Or.inl (S.guardInitKey_mem_Z k)
  · exact Or.inr h2

private theorem allKeys_disj_longFirst {I : ReducedInput} (S : StepLayout I)
    {y : Nat} (hy : y ∈ S.allKeys) (l : Fin I.g) : y ≠ S.longFirst l := by
  intro heq
  have hmem := S.finalKeys_perm.mem_iff.mp hy
  rcases List.mem_append.mp hmem with h1 | h2
  · rw [List.mem_map] at h1
    rcases h1 with ⟨k, _, rfl⟩
    exact S.guardInitKey_disj_longFirst k l heq
  · exact S.Z_disj_step (S.longFirst_mem_Z l) (heq ▸ h2)

private theorem allKeys_disj_cross {I : ReducedInput} (S : StepLayout I)
    {y : Nat} (hy : y ∈ S.allKeys) : y ∉ I.crossCols := by
  rcases allKeys_mem_Z_or_step S hy with hZ | hS
  · exact S.Z_disj_cross hZ
  · exact S.stepCols_disj_cross y hS

private theorem guardFinalKey_mem_allKeys {I : ReducedInput} (S : StepLayout I) (k : Fin I.G) :
    S.guardFinalKey k ∈ S.allKeys :=
  List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

private theorem pairKey_mem_allKeys {I : ReducedInput} (S : StepLayout I) (p : Fin I.P) :
    S.pairKey p ∈ S.allKeys :=
  List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)

private theorem guardFinalKey_inj {I : ReducedInput} (S : StepLayout I)
    (k₁ k₂ : Fin I.G) (heq : S.guardFinalKey k₁ = S.guardFinalKey k₂) : k₁ = k₂ :=
  nodup_map_finRange_inj (List.nodup_append.mp (allKeys_nodup S)).1 k₁ k₂ heq

private theorem pairKey_inj {I : ReducedInput} (S : StepLayout I)
    (p₁ p₂ : Fin I.P) (heq : S.pairKey p₁ = S.pairKey p₂) : p₁ = p₂ :=
  nodup_map_finRange_inj (List.nodup_append.mp (allKeys_nodup S)).2.1 p₁ p₂ heq

private theorem guardFinalKey_ne_pairKey {I : ReducedInput} (S : StepLayout I)
    (k : Fin I.G) (p : Fin I.P) : S.guardFinalKey k ≠ S.pairKey p := by
  have hdisj := (List.nodup_append.mp (allKeys_nodup S)).2.2
  exact hdisj (S.guardFinalKey k) (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    (S.pairKey p) (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)

private theorem pairStep_mem_stepCols {I : ReducedInput} (S : StepLayout I) (p : Fin I.P) :
    S.pairStep p ∈ S.stepCols := by
  rw [S.stepCols_eq]
  exact List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩

private theorem pairStep_inj {I : ReducedInput} (S : StepLayout I)
    (p₁ p₂ : Fin I.P) (heq : S.pairStep p₁ = S.pairStep p₂) : p₁ = p₂ := by
  have hnd := S.stepCols_nodup
  rw [S.stepCols_eq] at hnd
  exact nodup_map_finRange_inj hnd p₁ p₂ heq

private theorem keyRank_bounds {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    {y : Nat} (hy : y ∈ S.allKeys) : 1 ≤ keyRank S y ∧ keyRank S y ≤ I.m := by
  have hup : keyRank S y ≤ I.m := by
    unfold keyRank
    have h := countLe_le_length S.allKeys y
    rwa [allKeys_length ha S] at h
  have hlo : 1 ≤ keyRank S y := by
    unfold keyRank
    rw [← countLe_sortNat]
    have hy' : y ∈ sortNat S.allKeys := (sortNat_mem_iff S.allKeys y).mpr hy
    rcases List.getElem_of_mem hy' with ⟨idx, hidx, rfl⟩
    rw [countLe_getElem_eq_succ (sortNat_pairwise_lt (allKeys_nodup S)) hidx]
    omega
  exact ⟨hlo, hup⟩

private theorem keyRank_strict_mono {I : ReducedInput} (S : StepLayout I)
    {y₁ y₂ : Nat} (h1 : y₁ ∈ S.allKeys) (h2 : y₂ ∈ S.allKeys) (hlt : y₁ < y₂) :
    keyRank S y₁ < keyRank S y₂ := by
  unfold keyRank
  rw [← countLe_sortNat S.allKeys y₁, ← countLe_sortNat S.allKeys y₂]
  have hp := sortNat_pairwise_lt (allKeys_nodup S)
  rcases List.getElem_of_mem ((sortNat_mem_iff S.allKeys y₁).mpr h1) with ⟨i₁, hi₁, hy₁⟩
  rcases List.getElem_of_mem ((sortNat_mem_iff S.allKeys y₂).mpr h2) with ⟨i₂, hi₂, hy₂⟩
  rw [← hy₁, ← hy₂, countLe_getElem_eq_succ hp hi₁, countLe_getElem_eq_succ hp hi₂]
  by_cases hle : i₂ ≤ i₁
  · have := pairwise_lt_le_of_le hp hi₂ hi₁ hle
    omega
  · omega

private theorem keyRank_inj {I : ReducedInput} (S : StepLayout I)
    {y₁ y₂ : Nat} (h1 : y₁ ∈ S.allKeys) (h2 : y₂ ∈ S.allKeys)
    (heq : keyRank S y₁ = keyRank S y₂) : y₁ = y₂ := by
  by_cases hlt : y₁ < y₂
  · have := keyRank_strict_mono S h1 h2 hlt; omega
  · by_cases hgt : y₂ < y₁
    · have := keyRank_strict_mono S h2 h1 hgt; omega
    · omega

private theorem urgent_prefix_mem_allKeys {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {x : Nat} (hx1 : 1 ≤ x) (hx2 : x ≤ I.u) :
    x ∈ S.allKeys := by
  have huG := I.u_le_G ha
  let k : Fin I.G := ⟨x - 1, by omega⟩
  have hurg : S.guardFinalKey k = k.val + 1 := S.urgent_finalKey k (by dsimp only [k]; omega)
  have hkval : k.val + 1 = x := by dsimp only [k]; omega
  rw [← hkval, ← hurg]
  exact guardFinalKey_mem_allKeys S k

private theorem posList_nodup (n : Nat) : ((List.range n).map (· + 1)).Nodup := by
  have hp : ((List.range n).map (· + 1)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {a b} h => by omega)
  exact pairwise_lt_nodup hp

private theorem countLe_posList_ge {n M : Nat} (hn : n ≤ M) :
    OuterPressure.countLe ((List.range n).map (· + 1)) M = n := by
  unfold OuterPressure.countLe
  have hall : ∀ x ∈ (List.range n).map (· + 1), decide (x ≤ M) = true := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    simp only [decide_eq_true_eq]
    omega
  rw [List.countP_eq_length.mpr hall]
  simp

private theorem keyRank_gt_u_of_ne_urgent {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) {y : Nat} (hy : y ∈ S.allKeys)
    (hne : ∀ k : Fin I.G, k.val < I.u → y ≠ S.guardFinalKey k) :
    I.u < keyRank S y := by
  have huG := I.u_le_G ha
  have hy_pos : 1 ≤ y := (allKeys_bounds S hy).1
  have hy_gt : I.u < y := by
    by_cases hle : y ≤ I.u
    · let k : Fin I.G := ⟨y - 1, by omega⟩
      have hurg : S.guardFinalKey k = k.val + 1 := S.urgent_finalKey k (by dsimp only [k]; omega)
      have hkval : k.val + 1 = y := by dsimp only [k]; omega
      exact absurd (hkval.symm.trans hurg.symm) (hne k (by dsimp only [k]; omega))
    · omega
  let pref := y :: (List.range I.u).map (· + 1)
  have hnd : pref.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, posList_nodup I.u⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨j, hj, hjeq⟩
    rw [List.mem_range] at hj
    omega
  have hsub : ∀ x ∈ pref, x ∈ S.allKeys := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hy
    · rw [List.mem_map] at hmem
      rcases hmem with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      exact urgent_prefix_mem_allKeys ha S (by omega) (by omega)
  have hcnt := countLe_sublist hnd hsub y
  have hpref_cnt : OuterPressure.countLe pref y = I.u + 1 := by
    unfold OuterPressure.countLe pref
    rw [List.countP_cons]
    have hrest : ((List.range I.u).map (· + 1)).countP (fun x => decide (x ≤ y)) = I.u :=
      countLe_posList_ge (by omega)
    simp [hrest]
  unfold keyRank
  omega

private theorem keyRank_nonurgent_gt_u {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) (k : Fin I.G) (hk : I.u ≤ k.val) :
    I.u < keyRank S (S.guardFinalKey k) := by
  refine keyRank_gt_u_of_ne_urgent ha S (guardFinalKey_mem_allKeys S k) ?_
  intro k' hk' heq
  have := guardFinalKey_inj S k k' heq
  omega

private theorem keyRank_pairKey_gt_u {I : ReducedInput} (ha : I.a < 2 * I.t)
    (S : StepLayout I) (p : Fin I.P) :
    I.u < keyRank S (S.pairKey p) := by
  refine keyRank_gt_u_of_ne_urgent ha S (pairKey_mem_allKeys S p) ?_
  intro k' _ heq
  exact guardFinalKey_ne_pairKey S k' p heq.symm

/-! ## 2. Arithmetic bounds for tail gaps -/

private theorem three_a_q_le_m_D (I : ReducedInput) : 3 * I.a * I.q ≤ I.m * I.D := by
  have h2 := I.eq2_bounds.2
  have hb := I.beta_ge
  have hstep1 : 3 * ((2 * (I.a : Rat)) / (I.D : Rat)) * (I.q : Rat) ≤ 2 * (I.m : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hb (by decide : (0 : Rat) ≤ 3)
    have h2' := Rat.mul_le_mul_of_nonneg_right h1 (Rat.natCast_nonneg (a := I.q))
    exact Rat.le_trans h2' h2
  have hD_rpos : (0 : Rat) < (I.D : Rat) := rat_natCast_pos I.hD_pos
  have hD_ne : (I.D : Rat) ≠ 0 := rat_ne_zero_of_pos hD_rpos
  have hmul := Rat.mul_le_mul_of_nonneg_right hstep1 (Rat.le_of_lt hD_rpos)
  have hl : 3 * ((2 * (I.a : Rat)) / (I.D : Rat)) * (I.q : Rat) * (I.D : Rat) =
      6 * (I.a : Rat) * (I.q : Rat) := by
    have h32 : (3 : Rat) * 2 = 6 := by
      change ((3 : Nat) : Rat) * ((2 : Nat) : Rat) = ((6 : Nat) : Rat)
      rw [← Rat.natCast_mul]
    rw [rat_mul_right_comm (3 * ((2 * (I.a : Rat)) / (I.D : Rat))) (I.q : Rat) (I.D : Rat),
        Rat.mul_assoc 3 ((2 * (I.a : Rat)) / (I.D : Rat)) (I.D : Rat),
        rat_div_mul_cancel hD_ne, ← Rat.mul_assoc 3 2 (I.a : Rat), h32]
  rw [hl] at hmul
  have hnat : 6 * I.a * I.q ≤ 2 * I.m * I.D := by
    have hcast : ((6 * I.a * I.q : Nat) : Rat) ≤ ((2 * I.m * I.D : Nat) : Rat) := by
      simpa [Rat.natCast_mul] using hmul
    exact_mod_cast hcast
  have h1 : 6 * I.a * I.q = 2 * (3 * I.a * I.q) := by
    rw [← Nat.mul_assoc 2 (3 * I.a) I.q, ← Nat.mul_assoc 2 3 I.a]
  have h2' : 2 * I.m * I.D = 2 * (I.m * I.D) := Nat.mul_assoc 2 I.m I.D
  rw [h1, h2'] at hnat
  omega

private theorem q_add_a_add_t_le_D (I : ReducedInput) : I.q + I.a + I.t ≤ I.D := by
  have h3aq := three_a_q_le_m_D I
  have h4a := I.h4a_le_D
  have ht := I.ht_le
  have ha_pos := I.ha_pos
  have h3aD : 3 * I.a * (I.a + I.t) ≤ (I.a + I.t) * I.D := by
    have hm := Nat.mul_le_mul_right (I.a + I.t) (by omega : 3 * I.a ≤ I.D)
    rwa [Nat.mul_comm I.D (I.a + I.t)] at hm
  have hsum : 3 * I.a * (I.q + I.a + I.t) ≤ 3 * I.a * I.D := by
    have hl : 3 * I.a * (I.q + I.a + I.t) = 3 * I.a * I.q + 3 * I.a * (I.a + I.t) := by
      rw [Nat.add_assoc I.q I.a I.t, Nat.mul_add]
    have hr : I.m * I.D + (I.a + I.t) * I.D = 3 * I.a * I.D := by
      rw [← Nat.add_mul]
      congr 1
      unfold ReducedInput.m
      omega
    omega
  exact Nat.le_of_mul_le_mul_left hsum (by omega : 0 < 3 * I.a)

private theorem pairFirst_tail_le_s (I : ReducedInput) (ha : I.a < 2 * I.t)
    (p : Fin I.P) :
    I.q + I.H + I.m + (p.val + 1) ≤ I.sAt (I.G + 2 * p.val) := by
  have hp := p.isLt
  have hP : 0 < I.P := by omega
  have h4a := I.h4a_le_D
  have hPm := I.P_le_m ha
  have hA := I.A_eq ha
  have hA_at := I.A_le_at ha
  have hs_le : I.sAt (I.G + 2 * p.val) ≤ I.D := by
    unfold ReducedInput.sAt
    rw [dite_eq_left (by omega)]
    exact I.hs_le_D _
  by_cases hpos : 0 < I.pairA p.val
  · have hm7 := I.margin_eq7_pair ha hP p.isLt hpos
    have h2m : 2 * I.m ≤ I.D := by unfold ReducedInput.m; omega
    unfold ReducedInput.pairA at hm7
    omega
  · have hs_eq : I.sAt (I.G + 2 * p.val) = I.D := by
      unfold ReducedInput.pairA at hpos
      omega
    have h4q := I.four_q_le_D_of_P_pos ha hP
    have hC := I.C_le_t ha
    have ht := I.ht_le
    have hHmP : I.H + I.m + I.P ≤ 3 * I.a := by
      dsimp only [ReducedInput.A, ReducedInput.G] at hA
      omega
    omega

private theorem tail_layout_identities (I : ReducedInput) (ha : I.a < 2 * I.t) :
    I.H + I.m + I.P = I.A ∧
    I.H + I.m + I.P + I.g + I.H = I.a + I.t ∧
    I.a + I.t + I.P ≤ 3 * I.a ∧
    I.a + I.t + I.P + I.H ≤ 4 * I.a := by
  have hPm := I.P_le_m ha
  have hA := I.A_eq ha
  have hAgH := I.A_add_g_add_H_eq ha
  have ht := I.ht_le
  dsimp only [ReducedInput.G, ReducedInput.m, ReducedInput.H] at hPm hA hAgH ⊢
  omega

/-! ## 3. Visit definitions and day-owner map -/

private def guardVisits {I : ReducedInput} (S : StepLayout I) (k : Fin I.G) : List Nat :=
  if k.val < I.u then
    [I.D + S.guardFirst k, 2 * I.D + S.guardFinalKey k, 3 * I.D + I.q + (k.val + 1)]
  else
    [I.D + S.guardFirst k, 2 * I.D + S.guardFinalKey k,
     3 * I.D + I.q + I.H + keyRank S (S.guardFinalKey k)]

private def pairFirstVisits {I : ReducedInput} (S : StepLayout I) (p : Fin I.P) : List Nat :=
  [S.pairStep p, 2 * I.D + S.pairKey p, 3 * I.D + I.q + I.H + I.m + (p.val + 1)]

private def pairSecondVisits {I : ReducedInput} (S : StepLayout I) (p : Fin I.P) : List Nat :=
  [I.D + S.pairStep p, 3 * I.D + I.q + I.H + keyRank S (S.pairKey p),
   3 * I.D + I.q + I.a + I.t + (p.val + 1)]

private def crossingVisits (I : ReducedInput) (j : Fin I.H) : List Nat :=
  [I.D + I.crossX (j.val + 1), 3 * I.D + I.crossTau j.val,
   3 * I.D + I.q + I.a + I.t + I.P + (j.val + 1)]

private def longVisits {I : ReducedInput} (S : StepLayout I) (l : Fin I.g) : List Nat :=
  [2 * I.D + S.longFirst l, 3 * I.D + I.q + I.H + I.m + I.P + (l.val + 1)]

private def crossLongVisits (I : ReducedInput) (j : Fin I.H) : List Nat :=
  [2 * I.D + I.crossX (j.val + 1),
   3 * I.D + I.q + I.H + I.m + I.P + I.g + (j.val + 1)]

private def earlyVisitsOf {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (i : Fin (I.a + I.t)) : List Nat :=
  if h1 : i.val < I.G then
    guardVisits S ⟨i.val, h1⟩
  else if h2 : i.val < I.G + 2 * I.P then
    if (i.val - I.G) % 2 = 0 then
      pairFirstVisits S ⟨(i.val - I.G) / 2, by omega⟩
    else
      pairSecondVisits S ⟨(i.val - I.G) / 2, by omega⟩
  else if h3 : i.val < I.A then
    have hA : I.A = I.G + 2 * I.P + I.H := I.A_eq ha
    crossingVisits I ⟨I.A - 1 - i.val, by omega⟩
  else if h4 : i.val < I.A + I.g then
    longVisits S ⟨i.val - I.A, by omega⟩
  else
    have hAgH : I.A + I.g + I.H = I.a + I.t := I.A_add_g_add_H_eq ha
    crossLongVisits I ⟨i.val - (I.A + I.g), by omega⟩

private def lateVisitsOf (I : ReducedInput) (j : Fin I.q) : List Nat :=
  [3 * I.D + (j.val + 1)]

private def findIdx {n : Nat} (f : Fin n → Nat) (x : Nat) : Option (Fin n) :=
  (List.finRange n).find? (fun i => decide (f i = x))

private theorem findIdx_eq_some {n : Nat} {f : Fin n → Nat}
    (hinj : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) (i : Fin n) :
    findIdx f (f i) = some i := by
  unfold findIdx
  cases h : (List.finRange n).find? (fun k => decide (f k = f i)) with
  | none =>
    have hf := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp at hf
  | some k =>
    have ht := List.find?_some h
    rw [decide_eq_true_eq] at ht
    rw [hinj k i ht]

private theorem findIdx_eq_none {n : Nat} {f : Fin n → Nat} {x : Nat}
    (hnot : ∀ i : Fin n, f i ≠ x) :
    findIdx f x = none := by
  unfold findIdx
  rw [List.find?_eq_none]
  intro i _
  simp [hnot i]

private def row1Owner {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (c : Nat) : Option (Sum (Fin (I.a + I.t)) (Fin I.q)) :=
  have hA := I.A_eq ha
  have hA_at := I.A_le_at ha
  (findIdx S.pairStep c).map (fun p => Sum.inl ⟨I.G + 2 * p.val, by omega⟩)

private def row2Owner {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (c : Nat) : Option (Sum (Fin (I.a + I.t)) (Fin I.q)) :=
  have hA := I.A_eq ha
  have hA_at := I.A_le_at ha
  if c ∈ S.Z then
    (findIdx S.guardFirst c).map (fun k => Sum.inl ⟨k.val, by omega⟩)
  else if c ∈ S.stepCols then
    (findIdx S.pairStep c).map (fun p => Sum.inl ⟨I.G + 2 * p.val + 1, by omega⟩)
  else
    (findIdx (fun j : Fin I.H => I.crossX (j.val + 1)) c).map
      (fun j => Sum.inl ⟨I.A - 1 - j.val, by omega⟩)

private def row3Owner {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (c : Nat) : Option (Sum (Fin (I.a + I.t)) (Fin I.q)) :=
  have hA := I.A_eq ha
  have hAgH := I.A_add_g_add_H_eq ha
  if c ∈ (List.finRange I.G).map S.guardFinalKey then
    (findIdx S.guardFinalKey c).map (fun k => Sum.inl ⟨k.val, by omega⟩)
  else if c ∈ (List.finRange I.P).map S.pairKey then
    (findIdx S.pairKey c).map (fun p => Sum.inl ⟨I.G + 2 * p.val, by omega⟩)
  else if c ∈ S.Z then
    (findIdx S.longFirst c).map (fun l => Sum.inl ⟨I.A + l.val, by omega⟩)
  else
    (findIdx (fun j : Fin I.H => I.crossX (j.val + 1)) c).map
      (fun j => Sum.inl ⟨I.A + I.g + j.val, by omega⟩)

private def tailOwner {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (t : Nat) : Option (Sum (Fin (I.a + I.t)) (Fin I.q)) :=
  have hA := I.A_eq ha
  have hAgH := I.A_add_g_add_H_eq ha
  have huG := I.u_le_G ha
  have hids := tail_layout_identities I ha
  if h1 : t ≤ I.q then
    if h0 : 0 < t then some (Sum.inr ⟨t - 1, by omega⟩) else none
  else if h2 : t ≤ I.q + I.u then
    some (Sum.inl ⟨t - I.q - 1, by omega⟩)
  else if h3 : t ≤ I.q + I.u + I.H then
    (findIdx (fun j : Fin I.H => I.crossTau j.val) t).map
      (fun j => Sum.inl ⟨I.A - 1 - j.val, by omega⟩)
  else if h4 : t ≤ I.q + I.H + I.m then
    let r := t - (I.q + I.H)
    match findIdx (fun k : Fin I.G => keyRank S (S.guardFinalKey k)) r with
    | some k => some (Sum.inl ⟨k.val, by omega⟩)
    | none =>
      (findIdx (fun p : Fin I.P => keyRank S (S.pairKey p)) r).map
        (fun p => Sum.inl ⟨I.G + 2 * p.val + 1, by omega⟩)
  else if h5 : t ≤ I.q + I.H + I.m + I.P then
    some (Sum.inl ⟨I.G + 2 * (t - (I.q + I.H + I.m) - 1), by omega⟩)
  else if h6 : t ≤ I.q + I.H + I.m + I.P + I.g then
    some (Sum.inl ⟨I.A + (t - (I.q + I.H + I.m + I.P) - 1), by omega⟩)
  else if h7 : t ≤ I.q + I.a + I.t then
    some (Sum.inl ⟨I.A + I.g + (t - (I.q + I.H + I.m + I.P + I.g) - 1), by omega⟩)
  else if h8 : t ≤ I.q + I.a + I.t + I.P then
    some (Sum.inl ⟨I.G + 2 * (t - (I.q + I.a + I.t) - 1) + 1, by omega⟩)
  else if h9 : t ≤ I.q + I.a + I.t + I.P + I.H then
    some (Sum.inl ⟨I.A - 1 - (t - (I.q + I.a + I.t + I.P) - 1), by omega⟩)
  else
    none

private def ownerOf {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (day : Nat) : Option (Sum (Fin (I.a + I.t)) (Fin I.q)) :=
  if day ≤ I.D then row1Owner ha S day
  else if day ≤ 2 * I.D then row2Owner ha S (day - I.D)
  else if day ≤ 3 * I.D then row3Owner ha S (day - 2 * I.D)
  else tailOwner ha S (day - 3 * I.D)

/-! ## 4. Owner verification lemmas -/

private theorem owner_of_row1 {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    {day : Nat} (h1 : day ≤ I.D) : ownerOf ha S day = row1Owner ha S day := by
  unfold ownerOf; rw [ite_eq_left h1]

private theorem owner_of_row2 {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    {c : Nat} (hc1 : 1 ≤ c) (hc2 : c ≤ I.D) :
    ownerOf ha S (I.D + c) = row2Owner ha S c := by
  unfold ownerOf
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hsub : I.D + c - I.D = c := by omega
  rw [hsub]

private theorem owner_of_row3 {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    {c : Nat} (hc1 : 1 ≤ c) (hc2 : c ≤ I.D) :
    ownerOf ha S (2 * I.D + c) = row3Owner ha S c := by
  unfold ownerOf
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hsub : 2 * I.D + c - 2 * I.D = c := by omega
  rw [hsub]

private theorem owner_of_tail {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    {day : Nat} (hgt : 3 * I.D < day) :
    ownerOf ha S day = tailOwner ha S (day - 3 * I.D) := by
  unfold ownerOf
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem crossX_fin_inj (I : ReducedInput)
    (j₁ j₂ : Fin I.H) (heq : I.crossX (j₁.val + 1) = I.crossX (j₂.val + 1)) : j₁ = j₂ := by
  by_cases hlt : j₁.val < j₂.val
  · have := I.crossX_strict_mono (by omega : j₁.val + 1 < j₂.val + 1); omega
  · by_cases hgt : j₂.val < j₁.val
    · have := I.crossX_strict_mono (by omega : j₂.val + 1 < j₁.val + 1); omega
    · exact Fin.ext (by omega)

private theorem owner_guardVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (k : Fin I.G) (i : Fin (I.a + I.t)) (hi : i.val = k.val)
    (day : Nat) (hday : day ∈ guardVisits S k) : ownerOf ha S day = some (Sum.inl i) := by
  have hgb := S.Z_bounds (S.guardFirst_mem_Z k)
  have hkb := allKeys_bounds S (guardFinalKey_mem_allKeys S k)
  have hgf_mem : S.guardFinalKey k ∈ (List.finRange I.G).map S.guardFinalKey :=
    List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  have hrow2 : ownerOf ha S (I.D + S.guardFirst k) = some (Sum.inl i) := by
    rw [owner_of_row2 ha S hgb.1 hgb.2]
    unfold row2Owner
    rw [ite_eq_left (S.guardFirst_mem_Z k), findIdx_eq_some S.guardFirst_inj k]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  have hrow3 : ownerOf ha S (2 * I.D + S.guardFinalKey k) = some (Sum.inl i) := by
    rw [owner_of_row3 ha S hkb.1 hkb.2]
    unfold row3Owner
    rw [ite_eq_left hgf_mem, findIdx_eq_some (guardFinalKey_inj S) k]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  unfold guardVisits at hday
  by_cases hu : k.val < I.u
  · rw [ite_eq_left hu] at hday
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
    rcases hday with rfl | rfl | rfl
    · exact hrow2
    · exact hrow3
    · rw [owner_of_tail ha S (by omega)]
      unfold tailOwner
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 2; exact Fin.ext (by dsimp only; omega)
  · rw [ite_eq_right hu] at hday
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
    rcases hday with rfl | rfl | rfl
    · exact hrow2
    · exact hrow3
    · have hkr := keyRank_bounds ha S (guardFinalKey_mem_allKeys S k)
      have hgt := keyRank_nonurgent_gt_u ha S k (by omega)
      rw [owner_of_tail ha S (by omega)]
      unfold tailOwner
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left (by omega)]
      have hsub : 3 * I.D + I.q + I.H + keyRank S (S.guardFinalKey k) - 3 * I.D - (I.q + I.H) =
          keyRank S (S.guardFinalKey k) := by omega
      have hinj : ∀ k₁ k₂ : Fin I.G,
          keyRank S (S.guardFinalKey k₁) = keyRank S (S.guardFinalKey k₂) → k₁ = k₂ :=
        fun k₁ k₂ h => guardFinalKey_inj S k₁ k₂
          (keyRank_inj S (guardFinalKey_mem_allKeys S k₁) (guardFinalKey_mem_allKeys S k₂) h)
      dsimp only
      rw [hsub, findIdx_eq_some hinj k]
      dsimp only
      congr 2; exact Fin.ext hi.symm

private theorem owner_pairFirstVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (p : Fin I.P) (i : Fin (I.a + I.t)) (hi : i.val = I.G + 2 * p.val)
    (day : Nat) (hday : day ∈ pairFirstVisits S p) : ownerOf ha S day = some (Sum.inl i) := by
  have hp := p.isLt
  have hps_mem := pairStep_mem_stepCols S p
  have hps_b := S.stepCols_bounds (S.pairStep p) hps_mem
  unfold pairFirstVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl | rfl
  · rw [owner_of_row1 ha S hps_b.2]
    unfold row1Owner
    rw [findIdx_eq_some (pairStep_inj S) p]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  · have hpk_b := allKeys_bounds S (pairKey_mem_allKeys S p)
    rw [owner_of_row3 ha S hpk_b.1 hpk_b.2]
    unfold row3Owner
    have hnotG : S.pairKey p ∉ (List.finRange I.G).map S.guardFinalKey := by
      rw [List.mem_map]; rintro ⟨k, _, hkeq⟩
      exact guardFinalKey_ne_pairKey S k p hkeq
    have hmemP : S.pairKey p ∈ (List.finRange I.P).map S.pairKey :=
      List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩
    rw [ite_eq_right hnotG, ite_eq_left hmemP, findIdx_eq_some (pairKey_inj S) p]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  · have huG := I.u_le_G ha
    have hPm := I.P_le_m ha
    have hu_le_m : I.u ≤ I.m := by unfold ReducedInput.G at huG; omega
    rw [owner_of_tail ha S (by omega)]
    unfold tailOwner
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 2; exact Fin.ext (by dsimp only; omega)

private theorem owner_pairSecondVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (p : Fin I.P) (i : Fin (I.a + I.t)) (hi : i.val = I.G + 2 * p.val + 1)
    (day : Nat) (hday : day ∈ pairSecondVisits S p) : ownerOf ha S day = some (Sum.inl i) := by
  have hp := p.isLt
  have hps_mem := pairStep_mem_stepCols S p
  have hps_b := S.stepCols_bounds (S.pairStep p) hps_mem
  unfold pairSecondVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl | rfl
  · rw [owner_of_row2 ha S hps_b.1 hps_b.2]
    unfold row2Owner
    have hnotZ : S.pairStep p ∉ S.Z := fun hZ => S.Z_disj_step hZ hps_mem
    rw [ite_eq_right hnotZ, ite_eq_left hps_mem, findIdx_eq_some (pairStep_inj S) p]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  · have hkr := keyRank_bounds ha S (pairKey_mem_allKeys S p)
    have hgt := keyRank_pairKey_gt_u ha S p
    rw [owner_of_tail ha S (by omega)]
    unfold tailOwner
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left (by omega)]
    have hsub : 3 * I.D + I.q + I.H + keyRank S (S.pairKey p) - 3 * I.D - (I.q + I.H) =
        keyRank S (S.pairKey p) := by omega
    have hnone : findIdx (fun k : Fin I.G => keyRank S (S.guardFinalKey k))
        (keyRank S (S.pairKey p)) = none := by
      apply findIdx_eq_none
      intro k hkeq
      exact guardFinalKey_ne_pairKey S k p
        (keyRank_inj S (guardFinalKey_mem_allKeys S k) (pairKey_mem_allKeys S p) hkeq)
    have hinj : ∀ p₁ p₂ : Fin I.P,
        keyRank S (S.pairKey p₁) = keyRank S (S.pairKey p₂) → p₁ = p₂ :=
      fun p₁ p₂ h => pairKey_inj S p₁ p₂
        (keyRank_inj S (pairKey_mem_allKeys S p₁) (pairKey_mem_allKeys S p₂) h)
    dsimp only
    rw [hsub, hnone, findIdx_eq_some hinj p]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  · have huG := I.u_le_G ha
    have hPm := I.P_le_m ha
    have hids := tail_layout_identities I ha
    have hu_le_m : I.u ≤ I.m := by unfold ReducedInput.G at huG; omega
    rw [owner_of_tail ha S (by omega)]
    unfold tailOwner
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 2; exact Fin.ext (by dsimp only; omega)

private theorem owner_crossingVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (j : Fin I.H) (i : Fin (I.a + I.t)) (hi : i.val = I.A - 1 - j.val)
    (day : Nat) (hday : day ∈ crossingVisits I j) : ownerOf ha S day = some (Sum.inl i) := by
  have hj := j.isLt
  unfold crossingVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl | rfl
  · have hxc_mem : I.crossX (j.val + 1) ∈ I.crossCols := (I.mem_crossCols_iff _).mpr ⟨j, rfl⟩
    rw [owner_of_row2 ha S I.crossX_pos (I.crossX_le_D ha j.isLt)]
    unfold row2Owner
    have hnotZ : I.crossX (j.val + 1) ∉ S.Z := fun hZ => S.Z_disj_cross hZ hxc_mem
    have hnotS : I.crossX (j.val + 1) ∉ S.stepCols := fun hS => S.stepCols_disj_cross _ hS hxc_mem
    rw [ite_eq_right hnotZ, ite_eq_right hnotS, findIdx_eq_some (crossX_fin_inj I) j]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  · have htb := I.crossTau_bounds j.isLt
    rw [owner_of_tail ha S (by omega)]
    unfold tailOwner
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    have hsub : 3 * I.D + I.crossTau j.val - 3 * I.D = I.crossTau j.val := by omega
    have hinj : ∀ j₁ j₂ : Fin I.H, I.crossTau j₁.val = I.crossTau j₂.val → j₁ = j₂ :=
      fun j₁ j₂ h => Fin.ext (I.crossTau_inj j₁.isLt j₂.isLt h)
    rw [hsub, findIdx_eq_some hinj j]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  · have huG := I.u_le_G ha
    have hPm := I.P_le_m ha
    have hids := tail_layout_identities I ha
    have hu_le_m : I.u ≤ I.m := by unfold ReducedInput.G at huG; omega
    rw [owner_of_tail ha S (by omega)]
    unfold tailOwner
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 2; exact Fin.ext (by dsimp only; omega)

private theorem owner_longVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (l : Fin I.g) (i : Fin (I.a + I.t)) (hi : i.val = I.A + l.val)
    (day : Nat) (hday : day ∈ longVisits S l) : ownerOf ha S day = some (Sum.inl i) := by
  have hl := l.isLt
  unfold longVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl
  · have hl_b := S.Z_bounds (S.longFirst_mem_Z l)
    rw [owner_of_row3 ha S hl_b.1 hl_b.2]
    unfold row3Owner
    have hnotG : S.longFirst l ∉ (List.finRange I.G).map S.guardFinalKey := by
      rw [List.mem_map]; rintro ⟨k, _, hkeq⟩
      exact allKeys_disj_longFirst S (guardFinalKey_mem_allKeys S k) l hkeq
    have hnotP : S.longFirst l ∉ (List.finRange I.P).map S.pairKey := by
      rw [List.mem_map]; rintro ⟨p, _, hpeq⟩
      exact allKeys_disj_longFirst S (pairKey_mem_allKeys S p) l hpeq
    rw [ite_eq_right hnotG, ite_eq_right hnotP, ite_eq_left (S.longFirst_mem_Z l),
        findIdx_eq_some S.longFirst_inj l]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  · have huG := I.u_le_G ha
    have hPm := I.P_le_m ha
    have hu_le_m : I.u ≤ I.m := by unfold ReducedInput.G at huG; omega
    rw [owner_of_tail ha S (by omega)]
    unfold tailOwner
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 2; exact Fin.ext (by dsimp only; omega)

private theorem owner_crossLongVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (j : Fin I.H) (i : Fin (I.a + I.t)) (hi : i.val = I.A + I.g + j.val)
    (day : Nat) (hday : day ∈ crossLongVisits I j) : ownerOf ha S day = some (Sum.inl i) := by
  have hj := j.isLt
  unfold crossLongVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl
  · have hxc_mem : I.crossX (j.val + 1) ∈ I.crossCols := (I.mem_crossCols_iff _).mpr ⟨j, rfl⟩
    rw [owner_of_row3 ha S I.crossX_pos (I.crossX_le_D ha j.isLt)]
    unfold row3Owner
    have hnotG : I.crossX (j.val + 1) ∉ (List.finRange I.G).map S.guardFinalKey := by
      rw [List.mem_map]; rintro ⟨k, _, hkeq⟩
      exact allKeys_disj_cross S (guardFinalKey_mem_allKeys S k) (hkeq ▸ hxc_mem)
    have hnotP : I.crossX (j.val + 1) ∉ (List.finRange I.P).map S.pairKey := by
      rw [List.mem_map]; rintro ⟨p, _, hpeq⟩
      exact allKeys_disj_cross S (pairKey_mem_allKeys S p) (hpeq ▸ hxc_mem)
    have hnotZ : I.crossX (j.val + 1) ∉ S.Z := fun hZ => S.Z_disj_cross hZ hxc_mem
    rw [ite_eq_right hnotG, ite_eq_right hnotP, ite_eq_right hnotZ,
        findIdx_eq_some (crossX_fin_inj I) j]
    simp only [Option.map_some]
    congr 2; exact Fin.ext hi.symm
  · have huG := I.u_le_G ha
    have hPm := I.P_le_m ha
    have hids := tail_layout_identities I ha
    have hu_le_m : I.u ≤ I.m := by unfold ReducedInput.G at huG; omega
    rw [owner_of_tail ha S (by omega)]
    unfold tailOwner
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 2; exact Fin.ext (by dsimp only; omega)

private theorem owner_early_proof {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (i : Fin (I.a + I.t)) (day : Nat) (hday : day ∈ earlyVisitsOf ha S i) :
    ownerOf ha S day = some (Sum.inl i) := by
  unfold earlyVisitsOf at hday
  by_cases h1 : i.val < I.G
  · rw [dite_eq_left h1] at hday
    exact owner_guardVisits ha S ⟨i.val, h1⟩ i rfl day hday
  · rw [dite_eq_right h1] at hday
    by_cases h2 : i.val < I.G + 2 * I.P
    · rw [dite_eq_left h2] at hday
      by_cases hev : (i.val - I.G) % 2 = 0
      · rw [ite_eq_left hev] at hday
        exact owner_pairFirstVisits ha S ⟨(i.val - I.G) / 2, by omega⟩ i (by dsimp only; omega) day hday
      · rw [ite_eq_right hev] at hday
        exact owner_pairSecondVisits ha S ⟨(i.val - I.G) / 2, by omega⟩ i (by dsimp only; omega) day hday
    · rw [dite_eq_right h2] at hday
      by_cases h3 : i.val < I.A
      · rw [dite_eq_left h3] at hday
        have hA := I.A_eq ha
        exact owner_crossingVisits ha S ⟨I.A - 1 - i.val, by omega⟩ i (by dsimp only; omega) day hday
      · rw [dite_eq_right h3] at hday
        by_cases h4 : i.val < I.A + I.g
        · rw [dite_eq_left h4] at hday
          exact owner_longVisits ha S ⟨i.val - I.A, by omega⟩ i (by dsimp only; omega) day hday
        · rw [dite_eq_right h4] at hday
          have hAgH := I.A_add_g_add_H_eq ha
          exact owner_crossLongVisits ha S ⟨i.val - (I.A + I.g), by omega⟩ i (by dsimp only; omega) day hday

private theorem owner_late_proof {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (j : Fin I.q) (day : Nat) (hday : day ∈ lateVisitsOf I j) :
    ownerOf ha S day = some (Sum.inr j) := by
  have hj := j.isLt
  unfold lateVisitsOf at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  subst hday
  rw [owner_of_tail ha S (by omega)]
  unfold tailOwner
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  congr 2; exact Fin.ext (by dsimp only; omega)

/-! ## 5. Visit-validity verification lemmas -/

private theorem valid_guardVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (k : Fin I.G) (i : Fin (I.a + I.t)) (hi : i.val = k.val) :
    ValidVisits (I.dVal i) (guardVisits S k) ∧
    2 ≤ (guardVisits S k).length ∧
    (I.dVal i ≤ 2 * I.D → (guardVisits S k).length = 3) := by
  have hD := I.hD_pos
  have hgf_b := S.Z_bounds (S.guardFirst_mem_Z k)
  have hgf_v := S.guardFirst_valid k
  have hgr3 := S.guardRow3_valid k
  have hd_eq : I.dAt k.val = I.dVal i := by
    unfold ReducedInput.dAt; rw [dite_eq_left (by omega)]
    congr 1; exact Fin.ext hi.symm
  have hs_eq : I.sAt k.val = I.s i := by
    unfold ReducedInput.sAt; rw [dite_eq_left (by omega)]
    congr 1; exact Fin.ext hi.symm
  have hDs : I.D + I.s i ≤ I.dVal i := I.hs_add_D_le i
  rw [hd_eq] at hgf_v
  rw [hs_eq] at hgr3
  unfold guardVisits
  by_cases hu : k.val < I.u
  · rw [ite_eq_left hu]
    refine ⟨?_, by simp, fun _ => rfl⟩
    rw [validVisits_three_iff]
    have hurg := S.urgent_finalKey k hu
    have hsuf := I.hs_suffix i
    have hqs : I.q ≤ I.s i := by unfold ReducedInput.s; omega
    omega
  · rw [ite_eq_right hu]
    refine ⟨?_, by simp, fun _ => rfl⟩
    rw [validVisits_three_iff]
    have hkb := allKeys_bounds S (guardFinalKey_mem_allKeys S k)
    have hkr := keyRank_bounds ha S (guardFinalKey_mem_allKeys S k)
    have htb := S.guard_tail_bound k (by omega)
    change I.q + I.H + keyRank S (S.guardFinalKey k) ≤ I.sAt k.val + S.guardFinalKey k at htb
    rw [hs_eq] at htb
    omega

private theorem valid_pairFirstVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (p : Fin I.P) (i : Fin (I.a + I.t)) (hi : i.val = I.G + 2 * p.val) :
    ValidVisits (I.dVal i) (pairFirstVisits S p) ∧
    2 ≤ (pairFirstVisits S p).length ∧
    (I.dVal i ≤ 2 * I.D → (pairFirstVisits S p).length = 3) := by
  unfold pairFirstVisits
  refine ⟨?_, by simp, fun _ => rfl⟩
  rw [validVisits_three_iff]
  have hD := I.hD_pos
  have hps_b := S.stepCols_bounds (S.pairStep p) (pairStep_mem_stepCols S p)
  have hpk_b := allKeys_bounds S (pairKey_mem_allKeys S p)
  have heq11 := S.pair_eq11 p
  have hd_gt := I.hd_gt_D i
  have hDs := I.hs_add_D_le i
  have hs_le := I.hs_le_D i
  have hs_eq : I.sAt (I.G + 2 * p.val) = I.s i := by
    unfold ReducedInput.sAt; rw [dite_eq_left (by omega)]
    congr 1; exact Fin.ext hi.symm
  have htail := pairFirst_tail_le_s I ha p
  rw [hs_eq] at htail
  unfold ReducedInput.pairA at heq11
  rw [hs_eq] at heq11
  omega

private theorem valid_pairSecondVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (p : Fin I.P) (i : Fin (I.a + I.t)) (hi : i.val = I.G + 2 * p.val + 1) :
    ValidVisits (I.dVal i) (pairSecondVisits S p) ∧
    2 ≤ (pairSecondVisits S p).length ∧
    (I.dVal i ≤ 2 * I.D → (pairSecondVisits S p).length = 3) := by
  unfold pairSecondVisits
  refine ⟨?_, by simp, fun _ => rfl⟩
  rw [validVisits_three_iff]
  have hp := p.isLt
  have hD := I.hD_pos
  have h4a := I.h4a_le_D
  have hps_b := S.stepCols_bounds (S.pairStep p) (pairStep_mem_stepCols S p)
  have heq11 := S.pair_eq11 p
  have hd_gt := I.hd_gt_D i
  have hDs := I.hs_add_D_le i
  have hs_le := I.hs_le_D i
  have hids := tail_layout_identities I ha
  have hs_eq : I.sAt (I.G + 2 * p.val + 1) = I.s i := by
    unfold ReducedInput.sAt; rw [dite_eq_left (by omega)]
    congr 1; exact Fin.ext hi.symm
  have hkr := keyRank_bounds ha S (pairKey_mem_allKeys S p)
  have htb := S.pair_tail_bound p
  change I.q + I.H + keyRank S (S.pairKey p) + I.pairB p.val ≤ S.pairStep p at htb
  unfold ReducedInput.pairB at heq11 htb
  rw [hs_eq] at heq11 htb
  omega

private theorem valid_crossingVisits {I : ReducedInput} (ha : I.a < 2 * I.t)
    (j : Fin I.H) (i : Fin (I.a + I.t)) (hi : i.val = I.A - 1 - j.val) :
    ValidVisits (I.dVal i) (crossingVisits I j) ∧
    2 ≤ (crossingVisits I j).length ∧
    (I.dVal i ≤ 2 * I.D → (crossingVisits I j).length = 3) := by
  unfold crossingVisits
  refine ⟨?_, by simp, fun _ => rfl⟩
  rw [validVisits_three_iff]
  have hj := j.isLt
  have hD := I.hD_pos
  have h4a := I.h4a_le_D
  have hd_gt := I.hd_gt_D i
  have hDs := I.hs_add_D_le i
  have hs_le := I.hs_le_D i
  have hs_eq : I.sAt (I.A - 1 - j.val) = I.s i := by
    unfold ReducedInput.sAt; rw [dite_eq_left (by omega)]
    congr 1; exact Fin.ext hi.symm
  have hx_sub := I.crossX_le_sub ha j.isLt
  have hx_D := I.crossX_le_D ha j.isLt
  have hx_btau := I.crossX_ge_btau j.val
  have htb := I.crossTau_bounds j.isLt
  have huG := I.u_le_G ha
  have hids := tail_layout_identities I ha
  have hPm := I.P_le_m ha
  have hu_le_m : I.u ≤ I.m := by unfold ReducedInput.G at huG; omega
  unfold ReducedInput.crossB at hx_sub hx_btau
  rw [hs_eq] at hx_sub hx_btau
  omega

private theorem valid_longVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (l : Fin I.g) (i : Fin (I.a + I.t)) (hi : i.val = I.A + l.val) :
    ValidVisits (I.dVal i) (longVisits S l) ∧
    2 ≤ (longVisits S l).length ∧
    (I.dVal i ≤ 2 * I.D → (longVisits S l).length = 3) := by
  have hl := l.isLt
  have hD := I.hD_pos
  have hqat := q_add_a_add_t_le_D I
  have hids := tail_layout_identities I ha
  have hCH := I.C_add_H_le_t ha
  have hlt : l.val < I.t - I.C := by unfold ReducedInput.g at hl; omega
  have hd_gt_2D : 2 * I.D < I.dVal i := by
    have hge := I.dAt_ge_of_ge_A l.val hlt
    unfold ReducedInput.dAt at hge
    rw [dite_eq_left (by omega)] at hge
    have hfin : (⟨I.A + l.val, by omega⟩ : Fin (I.a + I.t)) = i := Fin.ext hi.symm
    rw [hfin] at hge
    omega
  unfold longVisits
  refine ⟨?_, by simp, fun hle => absurd hle (by omega)⟩
  rw [validVisits_two_iff]
  have hl_b := S.Z_bounds (S.longFirst_mem_Z l)
  have hl_v := S.longFirst_valid l
  have hd_eq : I.dAt (I.A + l.val) = I.dVal i := by
    unfold ReducedInput.dAt; rw [dite_eq_left (by omega)]
    congr 1; exact Fin.ext hi.symm
  rw [hd_eq] at hl_v
  omega

private theorem valid_crossLongVisits {I : ReducedInput} (ha : I.a < 2 * I.t)
    (j : Fin I.H) (i : Fin (I.a + I.t)) (hi : i.val = I.A + I.g + j.val) :
    ValidVisits (I.dVal i) (crossLongVisits I j) ∧
    2 ≤ (crossLongVisits I j).length ∧
    (I.dVal i ≤ 2 * I.D → (crossLongVisits I j).length = 3) := by
  have hj := j.isLt
  have hD := I.hD_pos
  have hqat := q_add_a_add_t_le_D I
  have hids := tail_layout_identities I ha
  have hCH := I.C_add_H_le_t ha
  have hlt : I.g + j.val < I.t - I.C := by unfold ReducedInput.g; omega
  have hd_gt_2D : 2 * I.D < I.dVal i := by
    have hge := I.dAt_ge_of_ge_A (I.g + j.val) hlt
    have hassoc : I.A + (I.g + j.val) = I.A + I.g + j.val := by omega
    rw [hassoc] at hge
    unfold ReducedInput.dAt at hge
    rw [dite_eq_left (by omega)] at hge
    have hfin : (⟨I.A + I.g + j.val, by omega⟩ : Fin (I.a + I.t)) = i := Fin.ext hi.symm
    rw [hfin] at hge
    omega
  unfold crossLongVisits
  refine ⟨?_, by simp, fun hle => absurd hle (by omega)⟩
  rw [validVisits_two_iff]
  have hx_pos := I.crossX_pos (j := j.val)
  have hx_D := I.crossX_le_D ha j.isLt
  have hlw := I.cross_long_wait ha j.isLt
  have hd_eq : I.dAt (I.A + I.g + j.val) = I.dVal i := by
    unfold ReducedInput.dAt; rw [dite_eq_left (by omega)]
    congr 1; exact Fin.ext hi.symm
  rw [hd_eq] at hlw
  omega

private theorem valid_early_proof {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (i : Fin (I.a + I.t)) :
    ValidVisits (I.dVal i) (earlyVisitsOf ha S i) ∧
    2 ≤ (earlyVisitsOf ha S i).length ∧
    (I.dVal i ≤ 2 * I.D → (earlyVisitsOf ha S i).length = 3) := by
  unfold earlyVisitsOf
  by_cases h1 : i.val < I.G
  · rw [dite_eq_left h1]
    exact valid_guardVisits ha S ⟨i.val, h1⟩ i rfl
  · rw [dite_eq_right h1]
    by_cases h2 : i.val < I.G + 2 * I.P
    · rw [dite_eq_left h2]
      by_cases hev : (i.val - I.G) % 2 = 0
      · rw [ite_eq_left hev]
        exact valid_pairFirstVisits ha S ⟨(i.val - I.G) / 2, by omega⟩ i (by dsimp only; omega)
      · rw [ite_eq_right hev]
        exact valid_pairSecondVisits ha S ⟨(i.val - I.G) / 2, by omega⟩ i (by dsimp only; omega)
    · rw [dite_eq_right h2]
      by_cases h3 : i.val < I.A
      · rw [dite_eq_left h3]
        have hA := I.A_eq ha
        exact valid_crossingVisits ha ⟨I.A - 1 - i.val, by omega⟩ i (by dsimp only; omega)
      · rw [dite_eq_right h3]
        by_cases h4 : i.val < I.A + I.g
        · rw [dite_eq_left h4]
          exact valid_longVisits ha S ⟨i.val - I.A, by omega⟩ i (by dsimp only; omega)
        · rw [dite_eq_right h4]
          have hAgH := I.A_add_g_add_H_eq ha
          exact valid_crossLongVisits ha ⟨i.val - (I.A + I.g), by omega⟩ i (by dsimp only; omega)

/-! ## 6. Day-support verification -/

private abbrev DaySupportProp {I : ReducedInput} (S : StepLayout I) (day : Nat) : Prop :=
  (1 ≤ day ∧ day ≤ I.D ∧ day ∈ S.stepCols) ∨
  (I.D < day ∧ day ≤ 2 * I.D ∧
    (day - I.D ∈ S.guardFirstList ∨ day - I.D ∈ I.crossCols ∨ day - I.D ∈ S.stepCols)) ∨
  (2 * I.D < day ∧ day ≤ 3 * I.D ∧
    (day - 2 * I.D ∈ S.Z ∨ day - 2 * I.D ∈ I.crossCols ∨ day - 2 * I.D ∈ S.stepCols)) ∨
  (3 * I.D < day)

private theorem support_guardVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (k : Fin I.G) (day : Nat) (hday : day ∈ guardVisits S k) : DaySupportProp S day := by
  have hgf_b := S.Z_bounds (S.guardFirst_mem_Z k)
  have hkb := allKeys_bounds S (guardFinalKey_mem_allKeys S k)
  have hkz := allKeys_mem_Z_or_step S (guardFinalKey_mem_allKeys S k)
  have hgf_list : S.guardFirst k ∈ S.guardFirstList :=
    List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  have hrow2 : DaySupportProp S (I.D + S.guardFirst k) := by
    right; left; refine ⟨by omega, by omega, Or.inl ?_⟩
    simpa [Nat.add_sub_cancel_left] using hgf_list
  have hrow3 : DaySupportProp S (2 * I.D + S.guardFinalKey k) := by
    right; right; left; refine ⟨by omega, by omega, ?_⟩
    have hsub : 2 * I.D + S.guardFinalKey k - 2 * I.D = S.guardFinalKey k := by omega
    rw [hsub]; rcases hkz with hZ | hS; exact Or.inl hZ; exact Or.inr (Or.inr hS)
  unfold guardVisits at hday
  by_cases hu : k.val < I.u
  · rw [ite_eq_left hu] at hday
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
    rcases hday with rfl | rfl | rfl
    · exact hrow2
    · exact hrow3
    · right; right; right; omega
  · rw [ite_eq_right hu] at hday
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
    rcases hday with rfl | rfl | rfl
    · exact hrow2
    · exact hrow3
    · have hkr := keyRank_bounds ha S (guardFinalKey_mem_allKeys S k)
      right; right; right; omega

private theorem support_pairFirstVisits {I : ReducedInput} (S : StepLayout I)
    (p : Fin I.P) (day : Nat) (hday : day ∈ pairFirstVisits S p) : DaySupportProp S day := by
  unfold pairFirstVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl | rfl
  · have hps_mem := pairStep_mem_stepCols S p
    have hps_b := S.stepCols_bounds (S.pairStep p) hps_mem
    left; exact ⟨hps_b.1, hps_b.2, hps_mem⟩
  · have hpk_b := allKeys_bounds S (pairKey_mem_allKeys S p)
    have hpkz := allKeys_mem_Z_or_step S (pairKey_mem_allKeys S p)
    right; right; left; refine ⟨by omega, by omega, ?_⟩
    have hsub : 2 * I.D + S.pairKey p - 2 * I.D = S.pairKey p := by omega
    rw [hsub]; rcases hpkz with hZ | hS; exact Or.inl hZ; exact Or.inr (Or.inr hS)
  · right; right; right; omega

private theorem support_pairSecondVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (p : Fin I.P) (day : Nat) (hday : day ∈ pairSecondVisits S p) : DaySupportProp S day := by
  unfold pairSecondVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl | rfl
  · have hps_mem := pairStep_mem_stepCols S p
    have hps_b := S.stepCols_bounds (S.pairStep p) hps_mem
    right; left; refine ⟨by omega, by omega, Or.inr (Or.inr ?_)⟩
    simpa [Nat.add_sub_cancel_left] using hps_mem
  · have hkr := keyRank_bounds ha S (pairKey_mem_allKeys S p)
    right; right; right; omega
  · right; right; right; omega

private theorem support_crossingVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (j : Fin I.H) (day : Nat) (hday : day ∈ crossingVisits I j) : DaySupportProp S day := by
  unfold crossingVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl | rfl
  · have hx_pos := I.crossX_pos (j := j.val)
    have hx_D := I.crossX_le_D ha j.isLt
    have hxc : I.crossX (j.val + 1) ∈ I.crossCols := (I.mem_crossCols_iff _).mpr ⟨j, rfl⟩
    right; left; refine ⟨by omega, by omega, Or.inr (Or.inl ?_)⟩
    simpa [Nat.add_sub_cancel_left] using hxc
  · have htb := I.crossTau_bounds j.isLt
    right; right; right; omega
  · right; right; right; omega

private theorem support_longVisits {I : ReducedInput} (S : StepLayout I)
    (l : Fin I.g) (day : Nat) (hday : day ∈ longVisits S l) : DaySupportProp S day := by
  unfold longVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl
  · have hl_b := S.Z_bounds (S.longFirst_mem_Z l)
    right; right; left; refine ⟨by omega, by omega, Or.inl ?_⟩
    have hsub : 2 * I.D + S.longFirst l - 2 * I.D = S.longFirst l := by omega
    rw [hsub]; exact S.longFirst_mem_Z l
  · right; right; right; omega

private theorem support_crossLongVisits {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (j : Fin I.H) (day : Nat) (hday : day ∈ crossLongVisits I j) : DaySupportProp S day := by
  unfold crossLongVisits at hday
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hday
  rcases hday with rfl | rfl
  · have hx_pos := I.crossX_pos (j := j.val)
    have hx_D := I.crossX_le_D ha j.isLt
    have hxc : I.crossX (j.val + 1) ∈ I.crossCols := (I.mem_crossCols_iff _).mpr ⟨j, rfl⟩
    right; right; left; refine ⟨by omega, by omega, Or.inr (Or.inl ?_)⟩
    have hsub : 2 * I.D + I.crossX (j.val + 1) - 2 * I.D = I.crossX (j.val + 1) := by omega
    rw [hsub]; exact hxc
  · right; right; right; omega

private theorem support_early_proof {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I)
    (i : Fin (I.a + I.t)) (day : Nat) (hday : day ∈ earlyVisitsOf ha S i) :
    DaySupportProp S day := by
  unfold earlyVisitsOf at hday
  by_cases h1 : i.val < I.G
  · rw [dite_eq_left h1] at hday
    exact support_guardVisits ha S ⟨i.val, h1⟩ day hday
  · rw [dite_eq_right h1] at hday
    by_cases h2 : i.val < I.G + 2 * I.P
    · rw [dite_eq_left h2] at hday
      by_cases hev : (i.val - I.G) % 2 = 0
      · rw [ite_eq_left hev] at hday
        exact support_pairFirstVisits S ⟨(i.val - I.G) / 2, by omega⟩ day hday
      · rw [ite_eq_right hev] at hday
        exact support_pairSecondVisits ha S ⟨(i.val - I.G) / 2, by omega⟩ day hday
    · rw [dite_eq_right h2] at hday
      by_cases h3 : i.val < I.A
      · rw [dite_eq_left h3] at hday
        have hA := I.A_eq ha
        exact support_crossingVisits ha S ⟨I.A - 1 - i.val, by omega⟩ day hday
      · rw [dite_eq_right h3] at hday
        by_cases h4 : i.val < I.A + I.g
        · rw [dite_eq_left h4] at hday
          exact support_longVisits S ⟨i.val - I.A, by omega⟩ day hday
        · rw [dite_eq_right h4] at hday
          have hAgH := I.A_add_g_add_H_eq ha
          exact support_crossLongVisits ha S ⟨i.val - (I.A + I.g), by omega⟩ day hday

/-! ## 7. Exported structure and builder -/

/-- Complete visit assignment for all `a + t` early tasks and `q` late singles
given a `StepLayout I`. -/
structure EarlyLateAssignment (I : ReducedInput) (S : StepLayout I) where
  earlyVisits : Fin (I.a + I.t) → List Nat
  lateVisits : Fin I.q → List Nat
  owner : Nat → Option (Sum (Fin (I.a + I.t)) (Fin I.q))
  owner_early : ∀ i day, day ∈ earlyVisits i → owner day = some (Sum.inl i)
  owner_late : ∀ j day, day ∈ lateVisits j → owner day = some (Sum.inr j)
  valid_early : ∀ i,
    ValidVisits (I.dVal i) (earlyVisits i) ∧
    2 ≤ (earlyVisits i).length ∧
    (I.dVal i ≤ 2 * I.D → (earlyVisits i).length = 3)
  valid_late : ∀ j,
    (lateVisits j).length = 1 ∧ ValidVisits (3 * I.D + j.val + 1) (lateVisits j)
  /-- Exact day support (disjoint from `CommonAssignment.day_support`!):
  - Row 1 (`1 ≤ day ≤ D`): `day ∈ S.stepCols`
  - Row 2 (`D < day ≤ 2D`): `day - D ∈ S.guardFirstList ∨ day - D ∈ I.crossCols ∨ day - D ∈ S.stepCols`
  - Row 3 (`2D < day ≤ 3D`): `day - 2D ∈ S.Z ∨ day - 2D ∈ I.crossCols ∨ day - 2D ∈ S.stepCols`
  - Tail (`3D < day`): allowed (disjoint from common which never uses tail!). -/
  day_support : ∀ day,
    ((∃ i, day ∈ earlyVisits i) ∨ (∃ j, day ∈ lateVisits j)) →
    (1 ≤ day ∧ day ≤ I.D ∧ day ∈ S.stepCols) ∨
    (I.D < day ∧ day ≤ 2 * I.D ∧
      (day - I.D ∈ S.guardFirstList ∨ day - I.D ∈ I.crossCols ∨ day - I.D ∈ S.stepCols)) ∨
    (2 * I.D < day ∧ day ≤ 3 * I.D ∧
      (day - 2 * I.D ∈ S.Z ∨ day - 2 * I.D ∈ I.crossCols ∨ day - 2 * I.D ∈ S.stepCols)) ∨
    (3 * I.D < day)

/-- Construct the early + late visit assignment from any `StepLayout I` (`a < 2t`). -/
def StepLayout.buildEarlyLate {I : ReducedInput} (ha : I.a < 2 * I.t) (S : StepLayout I) :
    EarlyLateAssignment I S where
  earlyVisits := earlyVisitsOf ha S
  lateVisits := lateVisitsOf I
  owner := ownerOf ha S
  owner_early := owner_early_proof ha S
  owner_late := owner_late_proof ha S
  valid_early := valid_early_proof ha S
  valid_late j := by
    refine ⟨rfl, ?_⟩
    unfold lateVisitsOf
    rw [validVisits_one_iff]
    omega
  day_support day hmem := by
    rcases hmem with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact support_early_proof ha S i day hi
    · unfold lateVisitsOf at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      right; right; right; omega

end Pinwheel.ThreeVisits.ShiftedGuards
