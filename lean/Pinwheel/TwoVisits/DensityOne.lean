import Pinwheel.Basic
import Pinwheel.Density
import Pinwheel.Schedule
import Pinwheel.TwoVisits.Calendar
import Pinwheel.TwoVisits.Blocks

namespace Pinwheel.TwoVisits

/-! ## Insertion sort for natural-number deadline lists -/

private def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private theorem insertNat_perm (x : Nat) (l : List Nat) : (insertNat x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertNat
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem sortNat_perm (l : List Nat) : (sortNat l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insertNat_perm x (sortNat xs)).trans (List.Perm.cons x ih)

private theorem insertNat_sorted (x : Nat) {l : List Nat} (hl : Sorted l) :
    Sorted (insertNat x l) := by
  induction l with
  | nil => simp [insertNat, Sorted]
  | cons y ys ih =>
    unfold Sorted at hl ⊢
    rw [List.pairwise_cons] at hl
    unfold insertNat
    split
    · rename_i hle
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hle
      · exact Nat.le_trans hle (hl.1 z hz)
    · rename_i hgt
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      have hmem := (insertNat_perm x ys).mem_iff.mp hz
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · omega
      · exact hl.1 z hmem

private theorem sortNat_sorted (l : List Nat) : Sorted (sortNat l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertNat_sorted x ih

/-! ## Prefix density bound and right-to-left block partition -/

private theorem density_take_le (ds : List Nat) (k : Nat) :
    density (ds.take k) ≤ density ds := by
  have hsp : ds = ds.take k ++ ds.drop k := (List.take_append_drop k ds).symm
  have heq : density ds = density (ds.take k) + density (ds.drop k) := by
    rw [← density_append, ← hsp]
  rw [heq]
  have h1 : density (ds.take k) + 0 ≤ density (ds.take k) + density (ds.drop k) :=
    Rat.add_le_add_left.mpr (density_nonneg _)
  rwa [Rat.add_zero] at h1

private theorem density_drop_le (ds : List Nat) (k : Nat) :
    density (ds.drop k) ≤ density ds := by
  have hsp : ds = ds.take k ++ ds.drop k := (List.take_append_drop k ds).symm
  have heq : density ds = density (ds.take k) + density (ds.drop k) := by
    rw [← density_append, ← hsp]
  rw [heq]
  have h1 : 0 + density (ds.drop k) ≤ density (ds.take k) + density (ds.drop k) :=
    Rat.add_le_add_right.mpr (density_nonneg _)
  rwa [Rat.zero_add] at h1

/-- In a sorted positive-deadline list of density `≤ 1`, the `i`-th deadline satisfies `i + 1 ≤ ds[i]`. -/
private theorem index_le_of_sorted_density_le_one {ds : List Nat}
    (hpos : AllPos ds) (hsort : Sorted ds) (hden : density ds ≤ 1)
    {i : Nat} (hi : i < ds.length) :
    i + 1 ≤ ds[i]'hi := by
  let d := ds[i]'hi
  have hd_pos : 0 < d := hpos d (List.getElem_mem hi)
  have htake_len : (ds.take (i + 1)).length = i + 1 := by
    rw [List.length_take]; exact Nat.min_eq_left (by omega)
  have hanti : density (List.replicate (i + 1) d) ≤ density (ds.take (i + 1)) := by
    have hlen : (ds.take (i + 1)).length = (List.replicate (i + 1) d).length := by
      rw [htake_len, List.length_replicate]
    apply density_anti (fun x hx => hpos x (List.mem_of_mem_take hx)) hlen
    intro j
    have hj_lt : j.val < i + 1 := Nat.lt_of_lt_of_eq j.isLt htake_len
    have hget_r : (List.replicate (i + 1) d)[j.cast hlen] = d := by
      change (List.replicate (i + 1) d)[j.val]'(by rw [List.length_replicate]; exact hj_lt) = d
      exact List.getElem_replicate _
    rw [hget_r]
    have hget_t : (ds.take (i + 1))[j] = ds[j.val]'(by omega) := List.getElem_take
    rw [hget_t]
    by_cases hji : j.val = i
    · simp [d, hji]
    · exact List.pairwise_iff_getElem.mp hsort j.val i (by omega) hi (by omega)
  have hle1 : density (List.replicate (i + 1) d) ≤ 1 :=
    Rat.le_trans hanti (Rat.le_trans (density_take_le ds (i + 1)) hden)
  rw [density_replicate] at hle1
  have hmul := Rat.mul_le_mul_of_nonneg_right hle1 (Rat.natCast_nonneg (a := d))
  rw [Rat.one_mul, Rat.mul_assoc, Rat.div_mul_cancel (rat_natCast_ne_zero hd_pos), Rat.mul_one] at hmul
  exact Rat.natCast_le_natCast.mp hmul

/-- Find the smallest `k ≤ n - 1` such that `∀ j, k ≤ j → j < n → D - (n - 1 - j) ≤ ds[j]`. -/
private def findBlockStart (ds : List Nat) (D : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if h : k < ds.length then
      if D - (ds.length - 1 - k) ≤ ds[k]'h then findBlockStart ds D k else k + 1
    else k + 1

private theorem findBlockStart_le (ds : List Nat) (D k : Nat) :
    findBlockStart ds D k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold findBlockStart
    split
    · split
      · exact Nat.le_trans ih (Nat.le_succ k)
      · exact Nat.le_refl (k + 1)
    · exact Nat.le_refl (k + 1)

private theorem findBlockStart_spec (ds : List Nat) (D k : Nat)
    (hk : k < ds.length)
    (hcur : ∀ j (hj : j < ds.length), k ≤ j → D - (ds.length - 1 - j) ≤ ds[j]'hj) :
    (∀ j (hj : j < ds.length), findBlockStart ds D k ≤ j → D - (ds.length - 1 - j) ≤ ds[j]'hj) ∧
    (∀ (hpos : 0 < findBlockStart ds D k),
      ds[findBlockStart ds D k - 1]'(by have := findBlockStart_le ds D k; omega) <
      D - (ds.length - 1 - (findBlockStart ds D k - 1))) := by
  induction k with
  | zero =>
    unfold findBlockStart
    exact ⟨hcur, fun hpos => absurd hpos (Nat.lt_irrefl 0)⟩
  | succ k ih =>
    unfold findBlockStart
    have hkl : k < ds.length := by omega
    simp only [hkl, ↓reduceDIte]
    by_cases hcond : D - (ds.length - 1 - k) ≤ ds[k]'hkl
    · simp only [hcond, ↓reduceIte]
      apply ih hkl
      intro j hj hkj
      by_cases hjk : j = k
      · subst hjk; exact hcond
      · exact hcur j hj (by omega)
    · simp only [hcond, ↓reduceIte]
      refine ⟨hcur, fun _ => ?_⟩
      simp only [Nat.add_sub_cancel]
      omega

/-- Right-to-left partition of a sorted list `ds` (`AllPos`, `density ≤ 1`, max `≤ M`)
into maximal consecutive `Block`s with strictly separated row intervals `≤ M`. -/
private theorem partition_blocks : ∀ (N : Nat) (ds : List Nat) (M : Nat),
    ds.length ≤ N → AllPos ds → Sorted ds → density ds ≤ 1 →
    (∀ d ∈ ds, d ≤ M) →
    ∃ bs : List Block,
      bs.flatMap Block.ds = ds ∧
      bs.Pairwise (fun B₁ B₂ => B₁.D ≤ B₂.H) ∧
      ∀ B ∈ bs, B.D ≤ M := by
  intro N
  induction N with
  | zero =>
    intro ds M hlen _ _ _ _
    cases ds with
    | nil => exact ⟨[], rfl, List.Pairwise.nil, fun _ h => by cases h⟩
    | cons _ _ => simp at hlen
  | succ N ih =>
    intro ds M hlen hpos hsort hden hM
    cases hds : ds with
    | nil => exact ⟨[], rfl, List.Pairwise.nil, fun _ h => by cases h⟩
    | cons _ _ =>
      rw [← hds]
      have hn_pos : 0 < ds.length := by rw [hds]; exact Nat.succ_pos _
      let n := ds.length
      let D := ds[n - 1]'(by omega)
      have hD_le_M : D ≤ M := hM D (List.getElem_mem _)
      have hD_ge_n : n ≤ D := by
        have h := index_le_of_sorted_density_le_one hpos hsort hden (i := n - 1) (by omega)
        have : n - 1 + 1 = n := by omega
        rwa [this] at h
      let k := findBlockStart ds D (n - 1)
      have hk_le : k ≤ n - 1 := findBlockStart_le ds D (n - 1)
      have hspec := findBlockStart_spec ds D (n - 1) (by omega) (fun j hj hge => by
        have hjeq : j = n - 1 := by omega
        subst hjeq
        simp [D])
      let tail := ds.drop k
      have htail_len : tail.length = n - k := List.length_drop
      have htail_pos : 0 < tail.length := by rw [htail_len]; omega
      have htail_le_D : tail.length ≤ D := by rw [htail_len]; omega
      have htail_sorted : Sorted tail := by
        unfold Sorted
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [tail, List.getElem_drop]
        exact List.pairwise_iff_getElem.mp hsort (k + i) (k + j) (by rw [htail_len] at hi; omega)
          (by rw [htail_len] at hj; omega) (by omega)
      have htail_bounds : ∀ (i : Nat) (hi : i < tail.length),
          (D - tail.length) + i + 1 ≤ tail[i]'hi ∧ tail[i]'hi ≤ D := by
        intro i hi
        have hki : k + i < n := by rw [htail_len] at hi; omega
        simp only [tail, List.getElem_drop]
        have hlb := hspec.1 (k + i) hki (by omega)
        have hsub : D - (n - 1 - (k + i)) = (D - tail.length) + i + 1 := by
          rw [htail_len]; omega
        rw [hsub] at hlb
        refine ⟨hlb, ?_⟩
        by_cases hlast : k + i = n - 1
        · simp [D, hlast]
        · exact List.pairwise_iff_getElem.mp hsort (k + i) (n - 1) hki (by omega) (by omega)
      have htail_last : tail[tail.length - 1]'(by omega) = D := by
        simp only [tail, List.getElem_drop]
        dsimp only [D]
        congr 1
        rw [htail_len]; omega
      let B_last : Block := {
        D := D
        ds := tail
        nonempty := htail_pos
        le_D := htail_le_D
        sorted := htail_sorted
        bounds := htail_bounds
        last_eq := htail_last
        density_le_one := Rat.le_trans (density_drop_le ds k) hden
      }
      -- Recurse on `ds.take k` with upper bound `B_last.H`.
      let pref := ds.take k
      have hpref_len : pref.length ≤ N := by
        rw [List.length_take]; omega
      have hpref_pos : AllPos pref := fun d hd => hpos d (List.mem_of_mem_take hd)
      have hpref_sorted : Sorted pref := by
        unfold Sorted
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [pref, List.getElem_take]
        rw [List.length_take] at hi hj
        exact List.pairwise_iff_getElem.mp hsort i j (by omega) (by omega) hij
      have hpref_den : density pref ≤ 1 := Rat.le_trans (density_take_le ds k) hden
      have hpref_M : ∀ d ∈ pref, d ≤ B_last.H := by
        intro d hd
        rcases List.getElem_of_mem hd with ⟨j, hj, rfl⟩
        rw [List.length_take] at hj
        have hk_pos : 0 < k := by omega
        have hlt_prev : ds[k - 1]'(by omega) < D - (n - 1 - (k - 1)) := hspec.2 hk_pos
        have hsub : D - (n - 1 - (k - 1)) = B_last.H := by
          change D - (n - 1 - (k - 1)) = D - tail.length
          rw [htail_len]; omega
        rw [hsub] at hlt_prev
        simp only [pref, List.getElem_take]
        have hle_prev : ds[j]'(by omega) ≤ ds[k - 1]'(by omega) := by
          by_cases hjeq : j = k - 1
          · simp [hjeq]
          · exact List.pairwise_iff_getElem.mp hsort j (k - 1) (by omega) (by omega) (by omega)
        omega
      rcases ih pref B_last.H hpref_len hpref_pos hpref_sorted hpref_den hpref_M with
        ⟨bs_pref, hflat, hpw, hmax⟩
      refine ⟨bs_pref ++ [B_last], ?_, ?_, ?_⟩
      · rw [List.flatMap_append, hflat]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.take_append_drop k ds
      · rw [List.pairwise_append]
        refine ⟨hpw, by simp, ?_⟩
        intro B₁ hB₁ B₂ hB₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB₂
        subst hB₂
        exact hmax B₁ hB₁
      · intro B hB
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with hB | rfl
        · have h1 := hmax B hB
          have h2 : B_last.H ≤ D := Nat.sub_le _ _
          omega
        · exact hD_le_M

/-! ## Global assembly of blocks -/

/-- Sum of block densities equals the density of the concatenated deadline list. -/
private theorem sum_block_densities (bs : List Block) :
    (bs.map Block.alpha).foldl (· + ·) 0 = density (bs.flatMap Block.ds) := by
  have hshift : ∀ (l : List Rat) (init : Rat),
      l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro init; simp [Rat.add_zero]
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, Rat.zero_add]
      rw [ih (init + x), ih x, Rat.add_assoc]
  induction bs with
  | nil => simp
  | cons B bs ih =>
    simp only [List.map_cons, List.foldl_cons, Rat.zero_add, List.flatMap_cons, density_append]
    rw [hshift _ B.alpha, ih]

/-- For each block, pick either the thin-block or heavy-block reservation,
recording whether it is heavy (`D < 2m`). -/
private theorem assemble_blocks {ds : List Nat} (bs : List Block)
    (hflat : bs.flatMap Block.ds = ds)
    (hpw : bs.Pairwise (fun B₁ B₂ => B₁.D ≤ B₂.H))
    (hmax : ∀ B ∈ bs, B.D ≤ 2 * ds.length)
    (hden : density ds ≤ 1) :
    Feasible 2 ds := by
  -- For each block `B`, construct a `BlockReservation B` with its thin or heavy bound.
  have hchoose : ∀ B : Block, ∃ R : BlockReservation B,
      (2 * B.m ≤ B.D → ∀ u : Nat, ((countReserved R.res u + countDue R.res u : Nat) : Rat) ≤ B.alpha * (u : Rat)) ∧
      (∀ u : Nat, ((countReserved R.res u + countDue R.res u : Nat) : Rat) < B.alpha * (u : Rat) + 1) := by
    intro B
    by_cases hthin : 2 * B.m ≤ B.D
    · refine ⟨B.orderedReservation, fun _ => thin_block_bound B hthin, fun u => ?_⟩
      have h1 := thin_block_bound B hthin u
      have h2 : B.alpha * (u : Rat) + 0 < B.alpha * (u : Rat) + 1 :=
        Rat.add_lt_add_left.mpr (by decide)
      rw [Rat.add_zero] at h2
      exact Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) (fun heq => by
        rw [heq] at h1
        exact Rat.not_lt.mpr h1 h2)
    · rcases heavy_block_reservation B with ⟨R, hR⟩
      exact ⟨R, fun h => absurd h hthin, hR⟩
  let getRes (B : Block) : BlockReservation B := (hchoose B).choose
  have hthin_spec : ∀ (B : Block), 2 * B.m ≤ B.D → ∀ u : Nat,
      ((countReserved (getRes B).res u + countDue (getRes B).res u : Nat) : Rat) ≤ B.alpha * (u : Rat) :=
    fun B => (hchoose B).choose_spec.1
  have hheavy_spec : ∀ (B : Block) (u : Nat),
      ((countReserved (getRes B).res u + countDue (getRes B).res u : Nat) : Rat) < B.alpha * (u : Rat) + 1 :=
    fun B => (hchoose B).choose_spec.2
  -- Show there is at most one heavy block in `bs` (since each heavy block has `α > 1/2`).
  let isHeavy (B : Block) : Bool := decide (B.D < 2 * B.m)
  have hat_most_one_heavy : bs.countP isHeavy ≤ 1 := by
    apply Classical.byContradiction
    intro hgt
    -- Extract two heavy blocks from `bs` and sum their densities `> 1/2 + 1/2 = 1`.
    have htwo : ∀ (l : List Block), 2 ≤ l.countP isHeavy →
        (1 : Rat) < density (l.flatMap Block.ds) := by
      intro l
      induction l with
      | nil => intro h; simp at h
      | cons B rest ih =>
        intro hcnt
        simp only [List.countP_cons, List.flatMap_cons, density_append] at hcnt ⊢
        by_cases hB : isHeavy B = true
        · simp only [hB, ↓reduceIte] at hcnt
          have hB_gt : (1 : Rat) / 2 < B.alpha := B.heavy_density_gt_half (of_decide_eq_true hB)
          -- `rest` has at least 1 heavy block, so `density (rest.flatMap Block.ds) > 1/2`.
          have hrest_gt : (1 : Rat) / 2 < density (rest.flatMap Block.ds) := by
            have hone : ∀ (ls : List Block), 1 ≤ ls.countP isHeavy →
                (1 : Rat) / 2 < density (ls.flatMap Block.ds) := by
              intro ls
              induction ls with
              | nil => intro h; simp at h
              | cons B' rs ih' =>
                intro hc
                simp only [List.countP_cons, List.flatMap_cons, density_append] at hc ⊢
                by_cases hB' : isHeavy B' = true
                · have h1 : (1 : Rat) / 2 < B'.alpha := B'.heavy_density_gt_half (of_decide_eq_true hB')
                  have h2 : B'.alpha + 0 ≤ B'.alpha + density (rs.flatMap Block.ds) :=
                    Rat.add_le_add_left.mpr (density_nonneg _)
                  rw [Rat.add_zero] at h2
                  exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) (fun heq => by
                    rw [← heq] at h2; exact Rat.not_lt.mpr h2 h1)
                · simp only [hB', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
                  have h1 := ih' hc
                  have h2 : 0 + density (rs.flatMap Block.ds) ≤ B'.alpha + density (rs.flatMap Block.ds) :=
                    Rat.add_le_add_right.mpr (density_nonneg _)
                  rw [Rat.zero_add] at h2
                  exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) (fun heq => by
                    rw [← heq] at h2; exact Rat.not_lt.mpr h2 h1)
            exact hone rest (by omega)
          have hhalf : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
            have hmul : ((1 : Rat) / 2 + (1 : Rat) / 2) * 2 = 1 * 2 := by
              have h2 : (2 : Rat) ≠ 0 := by decide
              rw [Rat.add_mul, Rat.div_mul_cancel h2, Rat.one_mul]
              change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat)
              rw [← Rat.natCast_add]
            have h2 : (2 : Rat) ≠ 0 := by decide
            have h' := congrArg (· * (2 : Rat)⁻¹) hmul
            rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h2, Rat.mul_one,
                Rat.mul_assoc, Rat.mul_inv_cancel _ h2, Rat.mul_one] at h'
            exact h'
          rw [← hhalf]
          have h1 : (1 : Rat) / 2 + (1 : Rat) / 2 < B.alpha + (1 : Rat) / 2 :=
            Rat.add_lt_add_right.mpr hB_gt
          have h2 : B.alpha + (1 : Rat) / 2 < B.alpha + density (rest.flatMap Block.ds) :=
            Rat.add_lt_add_left.mpr hrest_gt
          exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) (Rat.le_of_lt h2)) (fun heq => by
            rw [← heq] at h2; exact Rat.not_lt.mpr (Rat.le_of_lt h2) h1)
        · simp only [hB, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
          have h1 := ih hcnt
          have h2 : 0 + density (rest.flatMap Block.ds) ≤ B.alpha + density (rest.flatMap Block.ds) :=
            Rat.add_le_add_right.mpr (density_nonneg _)
          rw [Rat.zero_add] at h2
          exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) (fun heq => by
            rw [← heq] at h2; exact Rat.not_lt.mpr h2 h1)
    have hgt1 := htwo bs (by omega)
    rw [hflat] at hgt1
    exact Rat.not_lt.mpr hden hgt1
  -- Concatenate all block reservations.
  let res : List (Nat × Nat) := bs.flatMap (fun B => (getRes B).res)
  have hperm_ds : (res.map Prod.snd).Perm ds := by
    rw [← hflat]
    unfold res
    have : ∀ (l : List Block), ((l.flatMap (fun B => (getRes B).res)).map Prod.snd).Perm (l.flatMap Block.ds) := by
      intro l
      induction l with
      | nil => exact List.Perm.nil
      | cons B rest ih =>
        simp only [List.flatMap_cons, List.map_append]
        exact (getRes B).perm_ds.append ih
    exact this bs
  have hres_len : res.length = ds.length := by
    have := hperm_ds.length_eq
    rwa [List.length_map] at this
  have hres_valid : ∀ pd ∈ res, 1 ≤ pd.1 ∧ pd.1 ≤ pd.2 ∧ pd.1 ≤ 2 * res.length := by
    intro pd hpd
    rw [List.mem_flatMap] at hpd
    rcases hpd with ⟨B, hB, hpdB⟩
    have hleg := (getRes B).legal pd hpdB
    have hp_row : pd.1 ∈ B.rows :=
      (getRes B).perm_rows.mem_iff.mp (List.mem_map.mpr ⟨pd, hpdB, rfl⟩)
    have hp_le_D := (B.rows_mem.mp hp_row).2
    have hD_le := hmax B hB
    rw [hres_len]
    exact ⟨hleg.1, hleg.2, Nat.le_trans hp_le_D hD_le⟩
  have hres_nodup : (res.map Prod.fst).Nodup := by
    unfold res
    have hrows_nodup_each : ∀ B : Block, ((getRes B).res.map Prod.fst).Nodup := by
      intro B
      rw [(getRes B).perm_rows.nodup_iff]
      unfold Block.rows
      have hpw_r : ((List.range B.m).map (fun i => B.H + i + 1)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [List.length_map, List.length_range] at hi hj
        simp only [List.getElem_map, List.getElem_range]
        omega
      exact hpw_r.imp Nat.ne_of_lt
    have : ∀ (l : List Block), l.Pairwise (fun B₁ B₂ => B₁.D ≤ B₂.H) →
        ((l.flatMap (fun B => (getRes B).res)).map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons B rest ih =>
        intro hl
        rw [List.pairwise_cons] at hl
        simp only [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨hrows_nodup_each B, ih hl.2, ?_⟩
        intro a ha b hb heq
        subst heq
        have ha_row : a ∈ B.rows := (getRes B).perm_rows.mem_iff.mp ha
        have ha_le : a ≤ B.D := (B.rows_mem.mp ha_row).2
        rw [List.mem_map] at hb
        rcases hb with ⟨pd, hpd, rfl⟩
        rw [List.mem_flatMap] at hpd
        rcases hpd with ⟨B', hB', hpd'⟩
        have hb_row : pd.1 ∈ B'.rows :=
          (getRes B').perm_rows.mem_iff.mp (List.mem_map.mpr ⟨pd, hpd', rfl⟩)
        have hb_ge : B'.H + 1 ≤ pd.1 := (B'.rows_mem.mp hb_row).1
        have hsep := hl.1 B' hB'
        omega
    exact this bs hpw
  -- Calendar condition `A(u) + L(u) ≤ u` for all `u`:
  have hcal : ∀ u, u ≤ 2 * res.length → countReserved res u + countDue res u ≤ u := by
    intro u _
    -- Prove `((countReserved + countDue : Nat) : Rat) < density (l.flatMap Block.ds) * u + 1`
    -- (and `≤ density * u` when `l.countP isHeavy = 0`).
    have hsum_bound : ∀ (l : List Block), l.countP isHeavy ≤ 1 →
        (l.countP isHeavy = 0 →
          ((countReserved (l.flatMap (fun B => (getRes B).res)) u +
            countDue (l.flatMap (fun B => (getRes B).res)) u : Nat) : Rat) ≤
          density (l.flatMap Block.ds) * (u : Rat)) ∧
        ((countReserved (l.flatMap (fun B => (getRes B).res)) u +
          countDue (l.flatMap (fun B => (getRes B).res)) u : Nat) : Rat) <
        density (l.flatMap Block.ds) * (u : Rat) + 1 := by
      intro l
      induction l with
      | nil =>
        intro _
        simp only [List.flatMap_nil, countReserved, countDue, List.countP_nil, Nat.add_zero,
                   density_nil, Rat.zero_mul, Rat.zero_add]
        exact ⟨fun _ => Rat.le_refl, by decide⟩
      | cons B rest ih =>
        intro hcnt
        simp only [List.countP_cons, List.flatMap_cons, countReserved_append, countDue_append,
                   density_append, Rat.add_mul] at hcnt ⊢
        have hrearr :
            countReserved (getRes B).res u + countReserved (rest.flatMap (fun B => (getRes B).res)) u +
            (countDue (getRes B).res u + countDue (rest.flatMap (fun B => (getRes B).res)) u) =
            (countReserved (getRes B).res u + countDue (getRes B).res u) +
            (countReserved (rest.flatMap (fun B => (getRes B).res)) u +
             countDue (rest.flatMap (fun B => (getRes B).res)) u) := by omega
        rw [hrearr, Rat.natCast_add]
        by_cases hB : isHeavy B = true
        · simp only [hB, ↓reduceIte] at hcnt
          have hrest0 : rest.countP isHeavy = 0 := by omega
          have hrest_thin := (ih (by omega)).1 hrest0
          have hB_heavy := hheavy_spec B u
          refine ⟨fun h0 => by simp [hB] at h0, ?_⟩
          have h1 : ((countReserved (getRes B).res u + countDue (getRes B).res u : Nat) : Rat) +
              ((countReserved (rest.flatMap (fun B => (getRes B).res)) u +
                countDue (rest.flatMap (fun B => (getRes B).res)) u : Nat) : Rat) <
              (B.alpha * (u : Rat) + 1) + density (rest.flatMap Block.ds) * (u : Rat) := by
            have ha := Rat.add_lt_add_right (c := ((countReserved (rest.flatMap (fun B => (getRes B).res)) u +
                countDue (rest.flatMap (fun B => (getRes B).res)) u : Nat) : Rat)) |>.mpr hB_heavy
            have hb := Rat.add_le_add_left (c := B.alpha * (u : Rat) + 1) |>.mpr hrest_thin
            exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt ha) hb) (fun heq => by
              rw [← heq] at hb; exact Rat.not_lt.mpr hb ha)
          have hcomm : (B.alpha * (u : Rat) + 1) + density (rest.flatMap Block.ds) * (u : Rat) =
              B.alpha * (u : Rat) + density (rest.flatMap Block.ds) * (u : Rat) + 1 := by
            rw [Rat.add_assoc, Rat.add_comm (1 : Rat) _, ← Rat.add_assoc]
          rwa [hcomm] at h1
        · simp only [hB, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
          have hB_le : 2 * B.m ≤ B.D := by
            have hnot : ¬ (B.D < 2 * B.m) := fun h => hB (decide_eq_true h)
            omega
          have hB_thin := hthin_spec B hB_le u
          have hih := ih hcnt
          refine ⟨fun h0 => ?_, ?_⟩
          · simp only [hB, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0
            have hrest_thin := hih.1 h0
            exact Rat.le_trans (Rat.add_le_add_right.mpr hB_thin) (Rat.add_le_add_left.mpr hrest_thin)
          · have h1 := Rat.add_le_add_right (c := ((countReserved (rest.flatMap (fun B => (getRes B).res)) u +
                countDue (rest.flatMap (fun B => (getRes B).res)) u : Nat) : Rat)) |>.mpr hB_thin
            have h2 := Rat.add_lt_add_left (c := B.alpha * (u : Rat)) |>.mpr hih.2
            have h3 := Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) (fun heq => by
              rw [heq] at h1; exact Rat.not_lt.mpr h1 h2)
            rwa [← Rat.add_assoc] at h3
    have hlt := (hsum_bound bs hat_most_one_heavy).2
    rw [hflat] at hlt
    have hden_u : density ds * (u : Rat) ≤ (u : Rat) := by
      have h := Rat.mul_le_mul_of_nonneg_right hden (Rat.natCast_nonneg (a := u))
      rwa [Rat.one_mul] at h
    have hlt_u1 : ((countReserved res u + countDue res u : Nat) : Rat) < ((u + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add u 1, show ((1 : Nat) : Rat) = (1 : Rat) from rfl]
      exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hlt) (Rat.add_le_add_right.mpr hden_u))
        (fun heq => by
          have hle := Rat.add_le_add_right (c := (1 : Rat)) |>.mpr hden_u
          rw [← heq] at hle
          exact Rat.not_lt.mpr hle hlt)
    have hnat := Rat.natCast_lt_natCast.mp hlt_u1
    omega
  exact (feasible_perm hperm_ds).mp (schedule_of_calendar_condition res hres_valid hres_nodup hcal)

/-! ## The density-one theorem for 2-Visits -/

/-- **Density-One Theorem for 2-Visits (`θ₂ = 1`, equality feasible)**:
Every positive-deadline instance of density at most `1` admits a 2-visit schedule. -/
theorem density_one {ds : List Nat} (hpos : AllPos ds) (hden : density ds ≤ 1) :
    Feasible 2 ds := by
  suffices ∀ (N : Nat) (ds : List Nat), ds.length ≤ N → AllPos ds → density ds ≤ 1 →
      Feasible 2 ds from
    this ds.length ds (Nat.le_refl _) hpos hden
  intro N
  induction N with
  | zero =>
    intro ds hlen _ _
    cases ds with
    | nil => exact feasible_nil 2
    | cons _ _ => simp at hlen
  | succ N ih =>
    intro ds hlen hpos hden
    -- Sort `ds` first.
    let sds := sortNat ds
    have hperm : sds.Perm ds := sortNat_perm ds
    have hs_pos : AllPos sds := (allPos_perm hperm).mpr hpos
    have hs_sort : Sorted sds := sortNat_sorted ds
    have hs_den : density sds ≤ 1 := by rwa [density_perm hperm]
    have hs_len : sds.length ≤ N + 1 := by rwa [hperm.length_eq]
    suffices Feasible 2 sds from (feasible_perm hperm).mp this
    cases hs : sds with
    | nil => exact feasible_nil 2
    | cons _ _ =>
      rw [← hs]
      have hn_pos : 0 < sds.length := by rw [hs]; exact Nat.succ_pos _
      let n := sds.length
      let d_last := sds[n - 1]'(by omega)
      by_cases htrail : 2 * (n - 1) + 1 ≤ d_last
      · -- Trailing task `d_last ≥ 2(n - 1) + 1`: recurse on `sds.take (n - 1)` and append `d_last`.
        let init := sds.take (n - 1)
        have hinit_len : init.length = n - 1 := by
          rw [List.length_take]; exact Nat.min_eq_left (by omega)
        have hinit_feas : Feasible 2 init :=
          ih init (by rw [hinit_len]; omega)
            (fun d hd => hs_pos d (List.mem_of_mem_take hd))
            (Rat.le_trans (density_take_le sds (n - 1)) hs_den)
        have hsds_eq : init ++ [d_last] = sds := by
          have h1 : sds.take (n - 1) ++ sds.drop (n - 1) = sds := List.take_append_drop (n - 1) sds
          have hdrop : sds.drop (n - 1) = [d_last] := by
            apply List.ext_getElem
            · simp [List.length_drop]; omega
            · intro i hi1 hi2
              simp only [List.length_singleton] at hi2
              have hi0 : i = 0 := by omega
              subst hi0
              simp [d_last]
          rw [← hdrop]
          exact h1
        rw [← hsds_eq]
        exact feasible_append_trailing (by rw [hinit_len]; exact htrail) hinit_feas
      · -- Every deadline is `≤ d_last ≤ 2n`: partition into maximal blocks and assemble!
        have hall_le : ∀ d ∈ sds, d ≤ 2 * sds.length := by
          intro d hd
          rcases List.getElem_of_mem hd with ⟨j, hj, rfl⟩
          have hle_last : sds[j]'hj ≤ d_last := by
            by_cases hjeq : j = n - 1
            · simp [d_last, hjeq]
            · exact List.pairwise_iff_getElem.mp hs_sort j (n - 1) hj (by omega) (by omega)
          omega
        rcases partition_blocks sds.length sds (2 * sds.length) (Nat.le_refl _)
            hs_pos hs_sort hs_den hall_le with ⟨bs, hflat, hpw, hmax⟩
        exact assemble_blocks bs hflat hpw hmax hs_den

end Pinwheel.TwoVisits
