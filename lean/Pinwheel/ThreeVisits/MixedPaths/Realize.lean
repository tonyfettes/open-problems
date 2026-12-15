import Pinwheel.ThreeVisits.MixedPaths.RealizeOrd

namespace Pinwheel.ThreeVisits.MixedPaths

open Pinwheel.ThreeVisits.OuterPressure

/-!
# Path realization assembly (`mixed_paths.md`, Section 6, Part 2)

Builds on `RealizeOrd` using the explicit row-2 ↔ row-3 bijection `row3Source` / `row3SourceInv`
to prove all guard, pair, key-rank, and complementary-task invariants cleanly and modularly.
-/

namespace MixedInput

/-! ### Part 1: Row-2 / Row-3 bijection along paths -/

/-- Row-2 offset of a guard (`inl g`) or pair (`inr i`). -/
def row2Val (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    Sum (Fin I.G) (Fin I.P) → Nat
  | Sum.inl g => I.guardSrc ha plan g
  | Sum.inr i => I.pCol ha plan i

/-- Row-3 offset of a guard (`inl g`, final offset `gEnd g`) or pair (`inr i`, predecessor `pPred i`). -/
def row3Val (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    Sum (Fin I.G) (Fin I.P) → Nat
  | Sum.inl g => I.gEnd ha plan g
  | Sum.inr i => I.pPred ha plan i

/-- Maps each row-3 slot (`inl g` = `gEnd g`, `inr i` = `pPred i`) to the row-2 slot holding its offset. -/
def row3Source (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    Sum (Fin I.G) (Fin I.P) → Sum (Fin I.G) (Fin I.P)
  | Sum.inl g =>
      if h : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + plan.paths.length then
        let idx := g.val - (I.G - I.M ha)
        have hidx : idx < plan.paths.length := by omega
        have hne := plan.nonempty_mem _ (List.getElem_mem hidx)
        have hPpos := I.Ppos_le_P ha
        Sum.inr ⟨plan.paths[idx].2.1 - 1, by omega⟩
      else Sum.inl g
  | Sum.inr i =>
      if hi : i.val < I.Ppos ha then
        let idx := I.ownerPathIdx ha plan i.val
        have hown := I.ownerPathIdx_spec ha plan i.val hi
        if i.val = (plan.paths[idx]'hown.1).1 then
          Sum.inl ⟨I.G - I.M ha + idx, by have := hown.1; have := plan.length_le; have := I.M_le_G ha; omega⟩
        else
          Sum.inr ⟨i.val - 1, by omega⟩
      else Sum.inr i

/-- Inverse of `row3Source`. -/
def row3SourceInv (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    Sum (Fin I.G) (Fin I.P) → Sum (Fin I.G) (Fin I.P)
  | Sum.inl g =>
      if h : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + plan.paths.length then
        let idx := g.val - (I.G - I.M ha)
        have hidx : idx < plan.paths.length := by omega
        have hne := plan.nonempty_mem _ (List.getElem_mem hidx)
        have hPpos := I.Ppos_le_P ha
        Sum.inr ⟨plan.paths[idx].1, by omega⟩
      else Sum.inl g
  | Sum.inr i =>
      if hi : i.val < I.Ppos ha then
        let idx := I.ownerPathIdx ha plan i.val
        have hown := I.ownerPathIdx_spec ha plan i.val hi
        have hne := plan.nonempty_mem _ (List.getElem_mem hown.1)
        have hPpos := I.Ppos_le_P ha
        if hlt : i.val + 1 < (plan.paths[idx]'hown.1).2.1 then
          Sum.inr ⟨i.val + 1, by dsimp only [idx] at hlt; omega⟩
        else
          Sum.inl ⟨I.G - I.M ha + idx, by have := hown.1; have := plan.length_le; have := I.M_le_G ha; omega⟩
      else Sum.inr i

theorem row2Val_inj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {s1 s2 : Sum (Fin I.G) (Fin I.P)} (heq : I.row2Val ha plan s1 = I.row2Val ha plan s2) :
    s1 = s2 := by
  cases s1 with
  | inl g1 =>
    cases s2 with
    | inl g2 => exact congrArg Sum.inl (I.guardSrc_inj ha plan heq)
    | inr i2 =>
      exfalso
      have hne := (I.pCol_ne_initBase ha plan i2).1 (I.guardReRank ha plan g1) (I.guardReRank_lt ha plan g1)
      exact hne heq.symm
  | inr i1 =>
    cases s2 with
    | inl g2 =>
      exfalso
      have hne := (I.pCol_ne_initBase ha plan i1).1 (I.guardReRank ha plan g2) (I.guardReRank_lt ha plan g2)
      exact hne heq
    | inr i2 => exact congrArg Sum.inr (I.pCol_inj ha plan heq)

theorem row3Source_inv_left (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (s : Sum (Fin I.G) (Fin I.P)) :
    I.row3SourceInv ha plan (I.row3Source ha plan s) = s := by
  cases s with
  | inl g =>
    unfold row3Source; dsimp only
    by_cases h : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + plan.paths.length
    · rw [dite_eq_left h]
      let idx := g.val - (I.G - I.M ha)
      have hidx : idx < plan.paths.length := by omega
      have hne := plan.nonempty_mem _ (List.getElem_mem hidx)
      have hi : plan.paths[idx].2.1 - 1 < I.Ppos ha := by omega
      unfold row3SourceInv; dsimp only; rw [dite_eq_left hi]
      have hown := I.ownerPathIdx_spec ha plan (plan.paths[idx].2.1 - 1) hi
      have heq_idx : I.ownerPathIdx ha plan (plan.paths[idx].2.1 - 1) = idx :=
        I.ownerPathIdx_unique ha plan hown.1 hidx hown.2 ⟨by omega, by omega⟩
      have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
          a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
      have hp_eq := hcongr hown.1 hidx heq_idx
      have hnot : ¬ (plan.paths[idx].2.1 - 1 + 1 < (plan.paths[I.ownerPathIdx ha plan (plan.paths[idx].2.1 - 1)]'hown.1).2.1) := by
        rw [hp_eq]; omega
      rw [dite_eq_right hnot]
      exact congrArg Sum.inl (Fin.ext (by dsimp only [idx] at heq_idx ⊢; omega))
    · rw [dite_eq_right h]; unfold row3SourceInv; dsimp only; rw [dite_eq_right h]
  | inr i =>
    unfold row3Source; dsimp only
    by_cases hi : i.val < I.Ppos ha
    · rw [dite_eq_left hi]
      have hown := I.ownerPathIdx_spec ha plan i.val hi
      have hidx := hown.1
      by_cases hfst : i.val = (plan.paths[I.ownerPathIdx ha plan i.val]'hidx).1
      · rw [ite_eq_left hfst]
        unfold row3SourceInv; dsimp only
        have hM := I.M_le_G ha
        have hrange : I.G - I.M ha ≤ I.G - I.M ha + I.ownerPathIdx ha plan i.val ∧
            I.G - I.M ha + I.ownerPathIdx ha plan i.val < I.G - I.M ha + plan.paths.length := by omega
        rw [dite_eq_left hrange]
        have hsub : I.G - I.M ha + I.ownerPathIdx ha plan i.val - (I.G - I.M ha) = I.ownerPathIdx ha plan i.val := by omega
        have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
            a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
        have hp_eq := hcongr (by omega) hidx hsub
        exact congrArg Sum.inr (Fin.ext (by dsimp only; rw [hp_eq]; exact hfst.symm))
      · rw [ite_eq_right hfst]
        unfold row3SourceInv; dsimp only
        have hi' : i.val - 1 < I.Ppos ha := by omega
        rw [dite_eq_left hi']
        have hown' := I.ownerPathIdx_spec ha plan (i.val - 1) hi'
        have heq_idx : I.ownerPathIdx ha plan (i.val - 1) = I.ownerPathIdx ha plan i.val :=
          I.ownerPathIdx_unique ha plan hown'.1 hidx hown'.2 ⟨by have := hown.2; omega, by have := hown.2; omega⟩
        have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
            a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
        have hp_eq := hcongr hown'.1 hidx heq_idx
        have hlt : i.val - 1 + 1 < (plan.paths[I.ownerPathIdx ha plan (i.val - 1)]'hown'.1).2.1 := by
          rw [hp_eq]; have := hown.2; omega
        rw [dite_eq_left hlt]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; have := hown.2; omega))
    · rw [dite_eq_right hi]; unfold row3SourceInv; dsimp only; rw [dite_eq_right hi]

theorem row3Source_inv_right (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (s : Sum (Fin I.G) (Fin I.P)) :
    I.row3Source ha plan (I.row3SourceInv ha plan s) = s := by
  cases s with
  | inl g =>
    unfold row3SourceInv; dsimp only
    by_cases h : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + plan.paths.length
    · rw [dite_eq_left h]
      let idx := g.val - (I.G - I.M ha)
      have hidx : idx < plan.paths.length := by omega
      have hne := plan.nonempty_mem _ (List.getElem_mem hidx)
      have hi : plan.paths[idx].1 < I.Ppos ha := by omega
      unfold row3Source; dsimp only; rw [dite_eq_left hi]
      have hown := I.ownerPathIdx_spec ha plan plan.paths[idx].1 hi
      have heq_idx : I.ownerPathIdx ha plan plan.paths[idx].1 = idx :=
        I.ownerPathIdx_unique ha plan hown.1 hidx hown.2 ⟨Nat.le_refl _, hne.1⟩
      have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
          a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
      have hp_eq := hcongr hown.1 hidx heq_idx
      have hfst : plan.paths[idx].1 = (plan.paths[I.ownerPathIdx ha plan plan.paths[idx].1]'hown.1).1 := by
        rw [hp_eq]
      rw [ite_eq_left hfst]
      exact congrArg Sum.inl (Fin.ext (by dsimp only [idx] at heq_idx ⊢; omega))
    · rw [dite_eq_right h]; unfold row3Source; dsimp only; rw [dite_eq_right h]
  | inr i =>
    unfold row3SourceInv; dsimp only
    by_cases hi : i.val < I.Ppos ha
    · rw [dite_eq_left hi]
      have hown := I.ownerPathIdx_spec ha plan i.val hi
      have hidx := hown.1
      by_cases hlt : i.val + 1 < (plan.paths[I.ownerPathIdx ha plan i.val]'hidx).2.1
      · rw [dite_eq_left hlt]
        unfold row3Source; dsimp only
        have hne := plan.nonempty_mem _ (List.getElem_mem hidx)
        have hi' : i.val + 1 < I.Ppos ha := by omega
        rw [dite_eq_left hi']
        have hown' := I.ownerPathIdx_spec ha plan (i.val + 1) hi'
        have heq_idx : I.ownerPathIdx ha plan (i.val + 1) = I.ownerPathIdx ha plan i.val :=
          I.ownerPathIdx_unique ha plan hown'.1 hidx hown'.2 ⟨by have := hown.2; omega, hlt⟩
        have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
            a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
        have hp_eq := hcongr hown'.1 hidx heq_idx
        have hnot : ¬ (i.val + 1 = (plan.paths[I.ownerPathIdx ha plan (i.val + 1)]'hown'.1).1) := by
          rw [hp_eq]; have := hown.2; omega
        simp only [hnot, ↓reduceIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right hlt]
        unfold row3Source; dsimp only
        have hrange : I.G - I.M ha ≤ I.G - I.M ha + I.ownerPathIdx ha plan i.val ∧
            I.G - I.M ha + I.ownerPathIdx ha plan i.val < I.G - I.M ha + plan.paths.length := by omega
        rw [dite_eq_left hrange]
        have hsub : I.G - I.M ha + I.ownerPathIdx ha plan i.val - (I.G - I.M ha) = I.ownerPathIdx ha plan i.val := by omega
        have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
            a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
        have hp_eq := hcongr (by omega) hidx hsub
        exact congrArg Sum.inr (Fin.ext (by dsimp only; rw [hp_eq]; have := hown.2; omega))
    · rw [dite_eq_right hi]; unfold row3Source; dsimp only; rw [dite_eq_right hi]

theorem row3Val_eq_row2Val_source (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (s : Sum (Fin I.G) (Fin I.P)) :
    I.row3Val ha plan s = I.row2Val ha plan (I.row3Source ha plan s) := by
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have hclen : (I.ordFinalCols ha plan).length = (I.ordPos ha plan).length :=
    I.realizeOrdLoop_cols_len ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
      a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
  cases s with
  | inl g =>
    unfold row3Val row3Source; dsimp only
    by_cases h : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + plan.paths.length
    · rw [dite_eq_left h]
      dsimp only [row2Val]
      let idx := g.val - (I.G - I.M ha)
      have hidx : idx < plan.paths.length := by omega
      have hne := plan.nonempty_mem _ (List.getElem_mem hidx)
      have hi : plan.paths[idx].2.1 - 1 < I.Ppos ha := by omega
      have hPpos := I.Ppos_le_P ha
      let iLast : Fin I.P := ⟨plan.paths[idx].2.1 - 1, by omega⟩
      have hown := I.ownerPathIdx_spec ha plan iLast.val hi
      have heq_idx : I.ownerPathIdx ha plan iLast.val = idx :=
        I.ownerPathIdx_unique ha plan hown.1 hidx hown.2 ⟨by dsimp only [iLast]; omega, by dsimp only [iLast]; omega⟩
      have hp_eq := hcongr hown.1 hidx heq_idx
      unfold gEnd; rw [dite_eq_left h, dite_eq_left hidx]
      cases hsp : plan.paths[idx].2.2 with
      | true =>
        simp only [↓reduceIte]
        have hsp' : (plan.paths[I.ownerPathIdx ha plan iLast.val]'hown.1).2.2 = true := by rw [hp_eq]; exact hsp
        rcases I.pCol_spec_eq ha plan iLast hi hsp' with ⟨_, hcol, _, _⟩
        rw [hcol, heq_idx]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsp' : (plan.paths[I.ownerPathIdx ha plan iLast.val]'hown.1).2.2 = false := by rw [hp_eq]; exact hsp
        rcases I.pCol_ord_eq ha plan iLast hi hsp' with ⟨hj, hk, hgo, hcol, _⟩
        rw [hcol]
        have hmem_ord : idx ∈ I.ordPos ha plan := (I.mem_ordPos_iff ha plan idx).mpr ⟨hidx, hsp⟩
        have hj_idx : (I.ordPos ha plan).idxOf idx < (I.ordFinalCols ha plan).length := by
          rw [hclen]; exact idxOf_lt_of_mem hmem_ord
        rw [dite_eq_left hj_idx]
        have hlen_c : ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf idx]'hj_idx).length =
            plan.paths[idx].2.1 - plan.paths[idx].1 := by
          have hpj := (hordSpec.2.2.2.2.1 _ (idxOf_lt_of_mem hmem_ord)).1
          have hgo' : (I.ordPos ha plan)[(I.ordPos ha plan).idxOf idx]'(idxOf_lt_of_mem hmem_ord) = idx :=
            getElem_idxOf_of_mem hmem_ord
          have hpeq := hcongr (((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem (idxOf_lt_of_mem hmem_ord))).1) hidx hgo'
          rw [hpeq] at hpj; exact hpj
        rw [dite_eq_left (by omega : 0 < ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf idx]'hj_idx).length)]
        have hget_elem : ∀ {l1 l2 : List Nat} (hl : l1 = l2) {k1 k2 : Nat} (hk1 : k1 < l1.length) (hk2 : k2 < l2.length),
            k1 = k2 → l1[k1]'hk1 = l2[k2]'hk2 := by intro l1 l2 hl; subst hl; intro k1 k2 _ _ hk; subst hk; rfl
        have hl_eq : (I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf idx]'hj_idx =
            (I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan iLast.val)]'(by rw [hclen]; exact hj) := by
          congr 1; exact congrArg (fun x => (I.ordPos ha plan).idxOf x) heq_idx.symm
        exact hget_elem hl_eq _ hk (by dsimp only [iLast]; rw [hlen_c, hp_eq]; omega)
    · rw [dite_eq_right h]; unfold gEnd row2Val; dsimp only; rw [dite_eq_right h]
  | inr i =>
    unfold row3Val row3Source; dsimp only
    by_cases hi : i.val < I.Ppos ha
    · rw [dite_eq_left hi]
      have hown := I.ownerPathIdx_spec ha plan i.val hi
      cases hsp : (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).2.2 with
      | true =>
        rcases I.pCol_spec_eq ha plan i hi hsp with ⟨_, _, hpred, hfst⟩
        rw [ite_eq_left hfst]; exact hpred
      | false =>
        rcases I.pCol_ord_eq ha plan i hi hsp with ⟨hj, hk, _, _, hpred⟩
        by_cases hfst : i.val = (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1
        · rw [ite_eq_left hfst]
          rw [hpred, dite_eq_left (by omega : i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1 = 0)]; rfl
        · rw [ite_eq_right hfst]
          have hk0 : i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1 ≠ 0 := by have := hown.2; omega
          rw [hpred, dite_eq_right hk0]
          have hi' : i.val - 1 < I.Ppos ha := by omega
          have hown' := I.ownerPathIdx_spec ha plan (i.val - 1) hi'
          have heq_idx : I.ownerPathIdx ha plan (i.val - 1) = I.ownerPathIdx ha plan i.val :=
            I.ownerPathIdx_unique ha plan hown'.1 hown.1 hown'.2 ⟨by have := hown.2; omega, by have := hown.2; omega⟩
          have hp_eq := hcongr hown'.1 hown.1 heq_idx
          have hsp' : (plan.paths[I.ownerPathIdx ha plan (i.val - 1)]'hown'.1).2.2 = false := by rw [hp_eq]; exact hsp
          rcases I.pCol_ord_eq ha plan ⟨i.val - 1, by omega⟩ hi' hsp' with ⟨hj', hk', _, hcol', _⟩
          dsimp only [row2Val]; rw [hcol']
          have hget_elem : ∀ {l1 l2 : List Nat} (hl : l1 = l2) {k1 k2 : Nat} (hk1 : k1 < l1.length) (hk2 : k2 < l2.length),
              k1 = k2 → l1[k1]'hk1 = l2[k2]'hk2 := by intro l1 l2 hl; subst hl; intro k1 k2 _ _ hk; subst hk; rfl
          have hl_eq : (I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'(by rw [hclen]; exact hj) =
              (I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan (i.val - 1))]'(by rw [hclen]; exact hj') := by
            congr 1; exact congrArg (fun x => (I.ordPos ha plan).idxOf x) heq_idx.symm
          exact hget_elem hl_eq (by omega) hk' (by dsimp only; rw [hp_eq]; have := hown.2; omega)
    · rw [dite_eq_right hi]; exact (I.pCol_zero_eq ha plan i (by omega)).2

theorem row3Val_inj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {s1 s2 : Sum (Fin I.G) (Fin I.P)} (heq : I.row3Val ha plan s1 = I.row3Val ha plan s2) :
    s1 = s2 := by
  rw [I.row3Val_eq_row2Val_source ha plan s1, I.row3Val_eq_row2Val_source ha plan s2] at heq
  have hs := I.row2Val_inj ha plan heq
  rw [← I.row3Source_inv_left ha plan s1, ← I.row3Source_inv_left ha plan s2, hs]

/-! ### Part 2: Injectivity, disjointness, bounds, and `allKeys` -/

theorem gEnd_inj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {g1 g2 : Fin I.G} (h : I.gEnd ha plan g1 = I.gEnd ha plan g2) : g1 = g2 := by
  have := I.row3Val_inj ha plan (s1 := Sum.inl g1) (s2 := Sum.inl g2) h
  cases this; rfl

theorem pPred_inj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    {i1 i2 : Fin I.P} (h : I.pPred ha plan i1 = I.pPred ha plan i2) : i1 = i2 := by
  have := I.row3Val_inj ha plan (s1 := Sum.inr i1) (s2 := Sum.inr i2) h
  cases this; rfl

theorem gEnd_ne_pPred (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (g : Fin I.G) (i : Fin I.P) : I.gEnd ha plan g ≠ I.pPred ha plan i := by
  intro h
  have := I.row3Val_inj ha plan (s1 := Sum.inl g) (s2 := Sum.inr i) h
  cases this

theorem row2Val_bounds_and_disj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (s : Sum (Fin I.G) (Fin I.P)) :
    (1 ≤ I.row2Val ha plan s ∧ I.row2Val ha plan s ≤ I.D) ∧
    (∀ k : Fin I.g, I.row2Val ha plan s ≠ I.outerInitOff ha k) ∧
    (∀ j : Fin I.H, I.row2Val ha plan s ≠ I.crossX ha j) := by
  cases s with
  | inl g =>
    have hbd := I.guardSrc_bounds ha plan g
    have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
    dsimp only [row2Val]
    exact ⟨⟨hbd.1, by omega⟩, fun k => I.guardSrc_ne_outer ha plan g k, fun j => I.guardSrc_ne_cross ha plan g j⟩
  | inr i =>
    have hbd := I.pCol_bounds ha plan i
    have hne := I.pCol_ne_initBase ha plan i
    dsimp only [row2Val]
    exact ⟨⟨by omega, hbd.2⟩, fun k => hne.1 (I.outerInitRank ha k) (I.outerInitRank_lt ha k), hne.2⟩

theorem row3Val_bounds_and_disj (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (s : Sum (Fin I.G) (Fin I.P)) :
    (1 ≤ I.row3Val ha plan s ∧ I.row3Val ha plan s ≤ I.D) ∧
    (∀ k : Fin I.g, I.row3Val ha plan s ≠ I.outerInitOff ha k) ∧
    (∀ j : Fin I.H, I.row3Val ha plan s ≠ I.crossX ha j) := by
  rw [I.row3Val_eq_row2Val_source ha plan s]
  exact I.row2Val_bounds_and_disj ha plan (I.row3Source ha plan s)

theorem gEnd_urgent (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (g : Fin I.G) (hg : g.val < I.u) :
    I.guardSrc ha plan g = g.val + 1 ∧ I.gEnd ha plan g = g.val + 1 := by
  have huM := I.u_le_G_sub_M ha
  have hnot : ¬ (I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + plan.paths.length) := by omega
  have hsrc : I.guardSrc ha plan g = g.val + 1 := by
    unfold guardSrc guardReRank
    have hnot2 : ¬ (I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + min I.P (I.M ha)) := by omega
    simp only [hnot2, ↓reduceIte]
    exact I.guardInitOff_eq_of_lt_u ha g hg
  exact ⟨hsrc, by unfold gEnd; rw [dite_eq_right hnot]; exact hsrc⟩

theorem guardSrc_gt_u_of_ge (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (g : Fin I.G) (hg : I.u ≤ g.val) : I.u < I.guardSrc ha plan g := by
  have hrank : I.u ≤ I.guardReRank ha plan g := by
    have huM := I.u_le_G_sub_M ha
    unfold guardReRank guardInitRank U
    split
    · omega
    · split
      · omega
      · split
        · omega
        · omega
  have hbd := (I.skipCross_bounds ha (I.guardReRank ha plan g)).1
  unfold guardSrc; omega

theorem gEnd_gt_u_of_ge (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (g : Fin I.G) (hg : I.u ≤ g.val) : I.u < I.gEnd ha plan g := by
  rw [show I.gEnd ha plan g = I.row3Val ha plan (Sum.inl g) from rfl,
      I.row3Val_eq_row2Val_source ha plan (Sum.inl g)]
  unfold row3Source; dsimp only
  by_cases h : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + plan.paths.length
  · rw [dite_eq_left h]; dsimp only [row2Val]
    have huG : I.u ≤ I.G := by have := I.u_le_G_sub_M ha; omega
    exact Nat.lt_of_le_of_lt (by omega) (I.pCol_bounds ha plan _).1
  · rw [dite_eq_right h]; dsimp only [row2Val]
    exact I.guardSrc_gt_u_of_ge ha plan g hg

theorem pPred_gt_u (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (i : Fin I.P) :
    I.u < I.pPred ha plan i := by
  rw [show I.pPred ha plan i = I.row3Val ha plan (Sum.inr i) from rfl,
      I.row3Val_eq_row2Val_source ha plan (Sum.inr i)]
  unfold row3Source; dsimp only
  by_cases hi : i.val < I.Ppos ha
  · rw [dite_eq_left hi]
    split
    · dsimp only [row2Val]
      have huM := I.u_le_G_sub_M ha
      exact I.guardSrc_gt_u_of_ge ha plan _ (by dsimp only; omega)
    · dsimp only [row2Val]
      have huG : I.u ≤ I.G := by have := I.u_le_G_sub_M ha; omega
      exact Nat.lt_of_le_of_lt (by omega) (I.pCol_bounds ha plan _).1
  · rw [dite_eq_right hi]; dsimp only [row2Val]
    have hbd := (I.pCol_bounds ha plan i).1
    have huG : I.u ≤ I.G := by have := I.u_le_G_sub_M ha; omega
    omega

/-- Unsorted list of all `G + P` row-3 keys (`gEnd g` and `pPred i`). -/
def keyList (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  ((List.finRange I.G).map (I.gEnd ha plan)) ++ ((List.finRange I.P).map (I.pPred ha plan))

/-- Strictly increasing list of all `G + P` row-3 keys. -/
def allKeys (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  (rangeClosed 1 I.D).filter (fun x => (I.keyList ha plan).contains x)

theorem keyList_nodup_and_len (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.keyList ha plan).Nodup ∧ (I.keyList ha plan).length = I.G + I.P := by
  have hndG : ((List.finRange I.G).map (I.gEnd ha plan)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange I.G)).imp (fun hne heq => hne (I.gEnd_inj ha plan heq))
  have hndP : ((List.finRange I.P).map (I.pPred ha plan)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange I.P)).imp (fun hne heq => hne (I.pPred_inj ha plan heq))
  refine ⟨?_, ?_⟩
  · unfold keyList; rw [List.nodup_append]
    refine ⟨hndG, hndP, ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨g, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
    exact I.gEnd_ne_pPred ha plan g i heq
  · unfold keyList; simp

theorem allKeys_spec (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.allKeys ha plan).Pairwise (· < ·) ∧
    (I.allKeys ha plan).length = I.G + I.P ∧
    (∀ x, x ∈ I.allKeys ha plan ↔ (∃ g : Fin I.G, I.gEnd ha plan g = x) ∨ (∃ i : Fin I.P, I.pPred ha plan i = x)) ∧
    (∀ x, x ∈ I.allKeys ha plan ↔ (∃ g : Fin I.G, I.guardSrc ha plan g = x) ∨ (∃ i : Fin I.P, I.pCol ha plan i = x)) := by
  have hnd := I.keyList_nodup_and_len ha plan
  have hbd : ∀ x ∈ I.keyList ha plan, 1 ≤ x ∧ x ≤ I.D := by
    intro x hx
    unfold keyList at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_map.mp hx with ⟨g, _, rfl⟩
      exact (I.row3Val_bounds_and_disj ha plan (Sum.inl g)).1
    · rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (I.row3Val_bounds_and_disj ha plan (Sum.inr i)).1
  have hlen : (I.allKeys ha plan).length = I.G + I.P := by
    unfold allKeys; rw [filter_rangeClosed_contains_length hnd.1 hbd, hnd.2]
  have hmem3 : ∀ x, x ∈ I.allKeys ha plan ↔ (∃ g : Fin I.G, I.gEnd ha plan g = x) ∨ (∃ i : Fin I.P, I.pPred ha plan i = x) := by
    intro x; unfold allKeys
    rw [List.mem_filter, mem_rangeClosed, List.contains_iff_mem]
    constructor
    · intro ⟨_, hx⟩
      unfold keyList at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_map.mp hx with ⟨g, _, rfl⟩; exact Or.inl ⟨g, rfl⟩
      · rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact Or.inr ⟨i, rfl⟩
    · intro h
      have hkl : x ∈ I.keyList ha plan := by
        unfold keyList
        rcases h with ⟨g, rfl⟩ | ⟨i, rfl⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, List.mem_finRange g, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      exact ⟨hbd x hkl, hkl⟩
  have hmem2 : ∀ x, x ∈ I.allKeys ha plan ↔ (∃ g : Fin I.G, I.guardSrc ha plan g = x) ∨ (∃ i : Fin I.P, I.pCol ha plan i = x) := by
    intro x; rw [hmem3 x]
    constructor
    · rintro (⟨g, rfl⟩ | ⟨i, rfl⟩)
      · rw [show I.gEnd ha plan g = I.row3Val ha plan (Sum.inl g) from rfl, I.row3Val_eq_row2Val_source]
        cases h : I.row3Source ha plan (Sum.inl g) with
        | inl g' => exact Or.inl ⟨g', rfl⟩
        | inr i' => exact Or.inr ⟨i', rfl⟩
      · rw [show I.pPred ha plan i = I.row3Val ha plan (Sum.inr i) from rfl, I.row3Val_eq_row2Val_source]
        cases h : I.row3Source ha plan (Sum.inr i) with
        | inl g' => exact Or.inl ⟨g', rfl⟩
        | inr i' => exact Or.inr ⟨i', rfl⟩
    · rintro (⟨g, rfl⟩ | ⟨i, rfl⟩)
      · have heq : I.guardSrc ha plan g = I.row3Val ha plan (I.row3SourceInv ha plan (Sum.inl g)) := by
          rw [I.row3Val_eq_row2Val_source, I.row3Source_inv_right]; rfl
        rw [heq]
        cases I.row3SourceInv ha plan (Sum.inl g) with
        | inl g' => exact Or.inl ⟨g', rfl⟩
        | inr i' => exact Or.inr ⟨i', rfl⟩
      · have heq : I.pCol ha plan i = I.row3Val ha plan (I.row3SourceInv ha plan (Sum.inr i)) := by
          rw [I.row3Val_eq_row2Val_source, I.row3Source_inv_right]; rfl
        rw [heq]
        cases I.row3SourceInv ha plan (Sum.inr i) with
        | inl g' => exact Or.inl ⟨g', rfl⟩
        | inr i' => exact Or.inr ⟨i', rfl⟩
  exact ⟨filter_pairwise_lt (rangeClosed_pairwise_lt 1 I.D) _, hlen, hmem3, hmem2⟩

/-! ### Part 3: Guard wait, Eq. (8), and pair tail bound -/

theorem guard_wait_thm (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (g : Fin I.G) :
    I.guardSrc ha plan g ≤ I.gEnd ha plan g ∧
    I.gEnd ha plan g - I.guardSrc ha plan g ≤
      I.S ⟨g.val, by have := g.isLt; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha := by
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have hclen : (I.ordFinalCols ha plan).length = (I.ordPos ha plan).length :=
    I.realizeOrdLoop_cols_len ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  unfold gEnd
  by_cases h : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + plan.paths.length
  · rw [dite_eq_left h]
    let idx := g.val - (I.G - I.M ha)
    have hidx : idx < plan.paths.length := by omega
    rw [dite_eq_left hidx]
    have hsrc_le : I.guardSrc ha plan g ≤ I.G + I.g + I.H := (I.guardSrc_bounds ha plan g).2.1
    cases hsp : plan.paths[idx].2.2 with
    | true =>
      simp only [↓reduceIte]
      have hmem : idx ∈ I.specPos ha plan := (I.mem_specPos_iff ha plan idx).mpr ⟨hidx, hsp⟩
      have hl_lt : (I.specPos ha plan).idxOf idx < (I.specPos ha plan).length := idxOf_lt_of_mem hmem
      have hgt := I.specCol_gt_init ha ((I.specPos ha plan).idxOf idx)
      have hsb := I.specCol_bounds ha plan _ hl_lt
      have hgo : (I.specPos ha plan)[(I.specPos ha plan).idxOf idx]'hl_lt = idx := getElem_idxOf_of_mem hmem
      have hsrc_eq : I.guardSrc ha plan g = I.skipCross ha (I.U + (I.specPos ha plan).idxOf idx) := by
        unfold guardSrc guardReRank
        have hlen := plan.length_le
        have hrange : I.G - I.M ha ≤ g.val ∧ g.val < I.G - I.M ha + min I.P (I.M ha) := by omega
        rw [ite_eq_left hrange]
        unfold promSlot; rw [dite_eq_left hidx, ite_eq_left hsp]
      have hfin : (⟨I.G - I.M ha + (I.specPos ha plan)[(I.specPos ha plan).idxOf idx]'hl_lt,
            by have := ((I.mem_specPos_iff ha plan _).mp (List.getElem_mem hl_lt)).1; have := plan.length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ : Fin (I.a + I.C)) =
          ⟨g.val, by have := g.isLt; have := (I.count_identities ha).2.2.2.2.1; omega⟩ :=
        Fin.ext (by dsimp only; rw [hgo]; dsimp only [idx]; omega)
      have hwait := hsb.2.2.1
      rw [hfin] at hwait
      dsimp only [idx] at hsrc_eq hgt hwait
      rw [hsrc_eq] at hsrc_le ⊢
      exact ⟨by omega, hwait⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmem : idx ∈ I.ordPos ha plan := (I.mem_ordPos_iff ha plan idx).mpr ⟨hidx, hsp⟩
      have hj : (I.ordPos ha plan).idxOf idx < (I.ordPos ha plan).length := idxOf_lt_of_mem hmem
      have hgo : (I.ordPos ha plan)[(I.ordPos ha plan).idxOf idx]'hj = idx := getElem_idxOf_of_mem hmem
      rw [dite_eq_left (by rw [hclen]; exact hj)]
      have hpj := hordSpec.2.2.2.2.1 _ hj
      have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
          a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
      have hpeq := hcongr (((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1) hidx hgo
      have hne := plan.nonempty_mem _ (List.getElem_mem hidx)
      have hlen_c : ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf idx]'(by rw [hclen]; exact hj)).length =
          plan.paths[idx].2.1 - plan.paths[idx].1 := by
        have h1 := hpj.1; rw [hpeq] at h1; exact h1
      have hpos : 0 < ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf idx]'(by rw [hclen]; exact hj)).length := by omega
      rw [dite_eq_left hpos]
      have hmc := hpj.2.2.1 _ (List.getElem_mem (by omega :
        ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf idx]'(by rw [hclen]; exact hj)).length - 1 <
        ((I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf idx]'(by rw [hclen]; exact hj)).length))
      have hfb := I.forbList_props ha plan
      have hsrcL := I.guardSrc_le_prefixEndL ha plan g
      have hfin : (⟨I.G - I.M ha + (I.ordPos ha plan)[(I.ordPos ha plan).idxOf idx]'hj,
            by have := ((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1; have := plan.length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ : Fin (I.a + I.C)) =
          ⟨g.val, by have := g.isLt; have := (I.count_identities ha).2.2.2.2.1; omega⟩ :=
        Fin.ext (by dsimp only; rw [hgo]; dsimp only [idx]; omega)
      rw [hfin] at hmc
      unfold ordFinalCols at hmc ⊢
      dsimp only [idx] at hmc hfb ⊢
      exact ⟨by omega, by omega⟩
  · rw [dite_eq_right h]
    exact ⟨Nat.le_refl _, by omega⟩

theorem pair_eq8_thm (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (i : Fin I.P) :
    I.pPred ha plan i + I.A ha i ≤ I.pCol ha plan i := by
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  by_cases hi : i.val < I.Ppos ha
  · have hown := I.ownerPathIdx_spec ha plan i.val hi
    cases hsp : (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).2.2 with
    | true =>
      rcases I.pCol_spec_eq ha plan i hi hsp with ⟨hl, hcol, hpred, hfst⟩
      rw [hcol, hpred]
      have hsrc : I.guardSrc ha plan ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, by have := hown.1; have := plan.length_le; have := I.M_le_G ha; omega⟩ =
          I.skipCross ha (I.U + (I.specPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)) := by
        unfold guardSrc guardReRank
        have hM := I.M_le_G ha
        have hlen := plan.length_le
        have hidx := hown.1
        have hrange : I.G - I.M ha ≤ I.G - I.M ha + I.ownerPathIdx ha plan i.val ∧
            I.G - I.M ha + I.ownerPathIdx ha plan i.val < I.G - I.M ha + min I.P (I.M ha) := by omega
        rw [ite_eq_left hrange, Nat.add_sub_cancel_left]
        unfold promSlot; rw [dite_eq_left hidx, ite_eq_left hsp]
      rw [hsrc]
      have hsk := (I.skipCross_bounds ha (I.U + (I.specPos ha plan).idxOf (I.ownerPathIdx ha plan i.val))).2
      have hpm := I.pair_margin ha i
      unfold specCol; omega
    | false =>
      rcases I.pCol_ord_eq ha plan i hi hsp with ⟨hj, hk, hgo, hcol, hpred⟩
      rw [hcol, hpred]
      have hpj := hordSpec.2.2.2.2.1 _ hj
      have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
          a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
      have hpeq := hcongr (((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1) hown.1 hgo
      have hk_lt : i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1 <
          (plan.paths[(I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj]'(((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1)).2.1 -
          (plan.paths[(I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj]'(((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1)).1 := by
        rw [hpeq]; have := hown.2; omega
      have hstep := hpj.2.2.2 (i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1) hk_lt hk
      have hfin : (⟨(plan.paths[(I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj]'(((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1)).1 +
          (i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1), by have := plan.nonempty_mem _ (List.getElem_mem (((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1)); have := I.Ppos_le_P ha; omega⟩ : Fin I.P) = i :=
        Fin.ext (by dsimp only; rw [hpeq]; have := hown.2; omega)
      rw [hfin] at hstep
      by_cases hk0 : i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1 = 0
      · simp only [hk0, ↓reduceDIte] at hstep ⊢
        have hsrc_le : I.guardSrc ha plan ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, by have := hown.1; have := plan.length_le; have := I.M_le_G ha; omega⟩ ≤ I.ordT ha plan := by
          have h1 := I.guardSrc_le_prefixEndL ha plan ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, by have := hown.1; have := plan.length_le; have := I.M_le_G ha; omega⟩
          have h2 := (I.forbList_props ha plan).2.2.2.1
          omega
        unfold ordFinalCols; omega
      · simp only [hk0, ↓reduceDIte] at hstep ⊢; exact hstep
  · have hge : I.Ppos ha ≤ i.val := by omega
    rw [(I.pCol_zero_eq ha plan i hge).2, (I.A_B_zero_of_ge_Ppos ha i hge).1, Nat.add_zero]
    exact Nat.le_refl _

theorem pair_tail_bound_thm (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (i : Fin I.P) :
    I.q + I.H + countLe (I.allKeys ha plan) (I.pPred ha plan i) + I.B ha i ≤ I.pCol ha plan i := by
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  have hak := I.allKeys_spec ha plan
  have hB_le_A : I.B ha i ≤ I.A ha i := I.B_le_A ha i
  have hpCol_gt_src : ∀ (g' : Fin I.G) (i' : Fin I.P), I.guardSrc ha plan g' < I.pCol ha plan i' := fun g' i' => by
    have h1 := (I.guardSrc_bounds ha plan g').2.1
    have h2 := (I.pCol_bounds ha plan i').1
    omega
  by_cases hi : i.val < I.Ppos ha
  · have hown := I.ownerPathIdx_spec ha plan i.val hi
    cases hsp : (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).2.2 with
    | true =>
      rcases I.pCol_spec_eq ha plan i hi hsp with ⟨hl, hcol, hpred, _⟩
      rw [hcol, hpred]
      let l := (I.specPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)
      have hg_lt : I.G - I.M ha + I.ownerPathIdx ha plan i.val < I.G := by
        have := hown.1; have := plan.length_le; have := I.M_le_G ha; omega
      have hsrc : I.guardSrc ha plan ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, hg_lt⟩ = I.skipCross ha (I.U + l) := by
        unfold guardSrc guardReRank
        have hM := I.M_le_G ha; have hlen := plan.length_le; have hidx := hown.1
        have hrange : I.G - I.M ha ≤ I.G - I.M ha + I.ownerPathIdx ha plan i.val ∧
            I.G - I.M ha + I.ownerPathIdx ha plan i.val < I.G - I.M ha + min I.P (I.M ha) := by omega
        rw [ite_eq_left hrange, Nat.add_sub_cancel_left]
        unfold promSlot; rw [dite_eq_left hidx, ite_eq_left hsp]
      rw [hsrc]
      have hcnt_le : countLe (I.allKeys ha plan) (I.skipCross ha (I.U + l)) ≤ I.U + l + 1 := by
        unfold countLe; rw [List.countP_eq_length_filter]
        have hnd : ((I.allKeys ha plan).filter (fun w => decide (w ≤ I.skipCross ha (I.U + l)))).Nodup :=
          (hak.1.filter _).imp (fun h => Nat.ne_of_lt h)
        have hsub : ∀ x ∈ (I.allKeys ha plan).filter (fun w => decide (w ≤ I.skipCross ha (I.U + l))),
            x ∈ (List.range (I.U + l + 1)).map (I.skipCross ha) := by
          intro x hx
          rw [List.mem_filter, decide_eq_true_iff] at hx
          rcases (hak.2.2.2 x).mp hx.1 with ⟨g', rfl⟩ | ⟨i', rfl⟩
          · have hlt : I.guardReRank ha plan g' ≤ I.U + l := by
              by_cases hgt : I.U + l < I.guardReRank ha plan g'
              · have := I.skipCross_strict ha hgt; unfold guardSrc at hx; omega
              · omega
            exact List.mem_map.mpr ⟨I.guardReRank ha plan g', List.mem_range.mpr (by omega), rfl⟩
          · exfalso
            have h1 := hpCol_gt_src ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, hg_lt⟩ i'
            rw [hsrc] at h1; omega
        have hle := nodup_subset_len_le hnd hsub
        rw [List.length_map, List.length_range] at hle; exact hle
      have hpm := I.pair_margin ha i
      unfold specCol; omega
    | false =>
      rcases I.pCol_ord_eq ha plan i hi hsp with ⟨hj, hk, hgo, hcol, hpred⟩
      have heq8 := I.pair_eq8_thm ha plan i
      have hfb := I.forbList_props ha plan
      have hg_lt : I.G - I.M ha + I.ownerPathIdx ha plan i.val < I.G := by
        have := hown.1; have := plan.length_le; have := I.M_le_G ha; omega
      by_cases hk0 : i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1 = 0
      · rw [hpred, dite_eq_left hk0]
        have hsrc_le : I.guardSrc ha plan ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, hg_lt⟩ ≤ I.prefixEndL ha plan :=
          I.guardSrc_le_prefixEndL ha plan ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, hg_lt⟩
        have hcnt_le : countLe (I.allKeys ha plan) (I.guardSrc ha plan ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, hg_lt⟩) ≤
            countLe ((rangeClosed 1 I.D).filter (I.initUsed ha plan)) (I.ordT ha plan) := by
          unfold countLe; rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
          have hnd : ((I.allKeys ha plan).filter (fun w => decide (w ≤ I.guardSrc ha plan ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, hg_lt⟩))).Nodup :=
            (hak.1.filter _).imp (fun h => Nat.ne_of_lt h)
          have hsub : ∀ x ∈ (I.allKeys ha plan).filter (fun w => decide (w ≤ I.guardSrc ha plan ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, hg_lt⟩)),
              x ∈ ((rangeClosed 1 I.D).filter (I.initUsed ha plan)).filter (fun w => decide (w ≤ I.ordT ha plan)) := by
            intro x hx
            rw [List.mem_filter, decide_eq_true_iff] at hx
            rcases (hak.2.2.2 x).mp hx.1 with ⟨g', rfl⟩ | ⟨i', rfl⟩
            · rw [List.mem_filter, List.mem_filter, mem_rangeClosed, decide_eq_true_iff]
              have hbd := (I.row2Val_bounds_and_disj ha plan (Sum.inl g')).1
              have hmem_i : I.guardSrc ha plan g' ∈ I.initUsedList ha plan :=
                List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨I.guardReRank ha plan g', List.mem_range.mpr (I.guardReRank_lt ha plan g'), rfl⟩))
              exact ⟨⟨hbd, List.contains_iff_mem.mpr hmem_i⟩, by omega⟩
            · exfalso; have := hpCol_gt_src ⟨I.G - I.M ha + I.ownerPathIdx ha plan i.val, hg_lt⟩ i'; omega
          exact nodup_subset_len_le hnd hsub
        have hpj := hordSpec.2.2.2.2.1 _ hj
        have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
            a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
        have hpeq := hcongr (((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1) hown.1 hgo
        have hk_lt : i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1 <
            (plan.paths[(I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj]'(((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1)).2.1 -
            (plan.paths[(I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj]'(((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1)).1 := by
          rw [hpeq]; have := hown.2; omega
        have hstep := hpj.2.2.2 (i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1) hk_lt hk
        have hfin : (⟨(plan.paths[(I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj]'(((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1)).1 +
            (i.val - (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).1), by have := plan.nonempty_mem _ (List.getElem_mem (((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1)); have := I.Ppos_le_P ha; omega⟩ : Fin I.P) = i :=
          Fin.ext (by dsimp only; rw [hpeq]; have := hown.2; omega)
        rw [hfin] at hstep; rw [dite_eq_left hk0] at hstep
        unfold ordFinalCols at hcol; rw [hcol]; omega
      · have hpred_gt_T : I.ordT ha plan < I.pPred ha plan i := by
          rw [hpred, dite_eq_right hk0]
          exact ((hordSpec.2.2.2.2.1 _ hj).2.2.1 _ (List.getElem_mem (l := (I.ordFinalCols ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'(by unfold ordFinalCols; rw [I.realizeOrdLoop_cols_len ha plan _ (Nat.le_refl _)]; exact hj)) (by omega))).2.1
        have hcnt_add : countLe (I.allKeys ha plan) (I.pPred ha plan i) + (I.q + I.H) ≤ I.pPred ha plan i := by
          unfold countLe; rw [List.countP_eq_length_filter]
          have hndA : ((I.allKeys ha plan).filter (fun w => decide (w ≤ I.pPred ha plan i))).Nodup :=
            (hak.1.filter _).imp (fun h => Nat.ne_of_lt h)
          have hndB : (I.forbList ha plan).Nodup := hfb.1.imp (fun h => Nat.ne_of_lt h)
          have hsubA : ∀ x ∈ (I.allKeys ha plan).filter (fun w => decide (w ≤ I.pPred ha plan i)),
              1 ≤ x ∧ x ≤ I.pPred ha plan i := by
            intro x hx; rw [List.mem_filter, decide_eq_true_iff] at hx
            exact ⟨(mem_rangeClosed.mp (List.mem_filter.mp hx.1).1).1, hx.2⟩
          have hsubB : ∀ x ∈ I.forbList ha plan, 1 ≤ x ∧ x ≤ I.pPred ha plan i := by
            intro x hx; have hf := hfb.2.1 x hx; omega
          have hdisj : ∀ x ∈ (I.allKeys ha plan).filter (fun w => decide (w ≤ I.pPred ha plan i)),
              x ∉ I.forbList ha plan := by
            intro x hx hxf
            have hf := hfb.2.1 x hxf
            have hmem_k := (List.mem_filter.mp hx).1
            rcases (hak.2.2.2 x).mp hmem_k with ⟨g', rfl⟩ | ⟨i', rfl⟩
            · have hmi : I.guardSrc ha plan g' ∈ I.initUsedList ha plan :=
                List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨I.guardReRank ha plan g', List.mem_range.mpr (I.guardReRank_lt ha plan g'), rfl⟩))
              have ht := List.contains_iff_mem.mpr hmi
              have hf2 := hf.2.2.2; unfold initUsed at hf2; rw [ht] at hf2; cases hf2
            · by_cases hi' : i'.val < I.Ppos ha
              · have hown' := I.ownerPathIdx_spec ha plan i'.val hi'
                cases hsp' : (plan.paths[I.ownerPathIdx ha plan i'.val]'hown'.1).2.2 with
                | true =>
                  rcases I.pCol_spec_eq ha plan i' hi' hsp' with ⟨hl', hcol', _, _⟩
                  have hmi : I.pCol ha plan i' ∈ I.initUsedList ha plan := by
                    rw [hcol']; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hl', rfl⟩)
                  have ht := List.contains_iff_mem.mpr hmi
                  have hf2 := hf.2.2.2; unfold initUsed at hf2; rw [ht] at hf2; cases hf2
                | false =>
                  rcases I.pCol_ord_eq ha plan i' hi' hsp' with ⟨hj', hk', _, hcol', _⟩
                  have hgt := ((hordSpec.2.2.2.2.1 _ hj').2.2.1 _ (List.getElem_mem hk')).2.1
                  rw [← hcol'] at hgt; omega
              · have hgt := (I.zeroCols_spec ha plan (i'.val - I.Ppos ha) (by rw [I.zeroCols_length ha plan]; omega)).1
                rw [← (I.pCol_zero_eq ha plan i' (by omega)).1] at hgt
                have hR2a : I.R ≤ 2 * I.a := by have := (I.count_identities ha).2.2.2.2.2.2.2.1; omega
                have hqH := (I.q_add_H_bounds ha (by have := i.isLt; omega)).1
                have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
                have hr_le : I.a ≤ I.r := by have := I.dOff_add_a; omega
                have hDr := I.hDr
                omega
          have hsum := disjoint_nodup_len_sum_le hndA hndB hdisj hsubA hsubB
          rw [I.forbList_length ha plan] at hsum; omega
        omega
  · have hge : I.Ppos ha ≤ i.val := by omega
    rw [(I.pCol_zero_eq ha plan i hge).2, (I.A_B_zero_of_ge_Ppos ha i hge).2, Nat.add_zero]
    have hcnt_le : countLe (I.allKeys ha plan) (I.pCol ha plan i) ≤ I.G + I.P := by
      unfold countLe; rw [← hak.2.1]; exact List.countP_le_length
    have hgt := (I.zeroCols_spec ha plan (i.val - I.Ppos ha) (by rw [I.zeroCols_length ha plan]; omega)).1
    rw [← (I.pCol_zero_eq ha plan i hge).1] at hgt
    have hqH := (I.q_add_H_bounds ha (by have := i.isLt; omega)).1
    have hR2a : I.R ≤ 2 * I.a := by have := (I.count_identities ha).2.2.2.2.2.2.2.1; omega
    have hr_le : I.a ≤ I.r := by have := I.dOff_add_a; omega
    have hDr := I.hDr
    unfold R at hR2a hgt; omega

/-! ### Part 4: Complementary column lists `compX` and `compY` -/

/-- List of all `P` realized pair columns. -/
def pColList (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  (List.finRange I.P).map (I.pCol ha plan)

/-- Row-1 used columns (`1 .. G + g + H` and `pCol`). -/
def row1Used (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  rangeClosed 1 (I.G + I.g + I.H) ++ I.pColList ha plan

/-- Complementary row-1 columns (`D - R` elements, strictly increasing). -/
def compX (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  (rangeClosed 1 I.D).filter (fun x => !(I.row1Used ha plan).contains x)

/-- Base row-2/3 used columns (`skipCross 0 .. G + g - 1` and `crossX`). -/
def base23List (I : MixedInput) (ha : I.a < 2 * I.t) : List Nat :=
  ((List.range (I.G + I.g)).map (I.skipCross ha)) ++ ((List.finRange I.H).map (I.crossX ha))

/-- Row-2/3 used columns (`base23List ++ pColList`). -/
def row23Used (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  I.base23List ha ++ I.pColList ha plan

/-- Complementary row-2/3 columns (`D - R` elements, strictly increasing). -/
def compY (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) : List Nat :=
  (rangeClosed 1 I.D).filter (fun x => !(I.row23Used ha plan).contains x)

theorem row1Used_props (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.row1Used ha plan).Nodup ∧
    (I.row1Used ha plan).length = I.R ∧
    (∀ x ∈ I.row1Used ha plan, 1 ≤ x ∧ x ≤ I.D) := by
  have hndP : (I.pColList ha plan).Nodup := by
    unfold pColList; rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange I.P)).imp (fun hne heq => hne (I.pCol_inj ha plan heq))
  have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
  have hGgH := I.G_add_g_add_H_le_two_a ha
  refine ⟨?_, ?_, ?_⟩
  · unfold row1Used; rw [List.nodup_append]
    refine ⟨(rangeClosed_pairwise_lt 1 (I.G + I.g + I.H)).imp (fun h => Nat.ne_of_lt h), hndP, ?_⟩
    intro x hx y hy heq
    rw [mem_rangeClosed] at hx
    unfold pColList at hy; rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
    have := (I.pCol_bounds ha plan i).1; omega
  · unfold row1Used pColList R; rw [List.length_append, rangeClosed_length, List.length_map, List.length_finRange]; omega
  · intro x hx; unfold row1Used at hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [mem_rangeClosed] at hx; omega
    · unfold pColList at hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      have := I.pCol_bounds ha plan i; omega

theorem row23Used_props (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.row23Used ha plan).Nodup ∧
    (I.row23Used ha plan).length = I.R ∧
    (∀ x ∈ I.row23Used ha plan, 1 ≤ x ∧ x ≤ I.D) := by
  have hndS : ((List.range (I.G + I.g)).map (I.skipCross ha)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp (fun hne heq => hne (I.skipCross_injective ha heq))
  have hndC : ((List.finRange I.H).map (I.crossX ha)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange I.H)).imp (fun {i j} hne heq => hne (by
      by_cases hlt : i.val < j.val
      · have := I.crossX_strict ha i j hlt; omega
      · by_cases hgt : j.val < i.val
        · have := I.crossX_strict ha j i hgt; omega
        · exact Fin.ext (by omega)))
  have hndB : (I.base23List ha).Nodup := by
    unfold base23List; rw [List.nodup_append]
    refine ⟨hndS, hndC, ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
    exact I.skipCross_ne_crossX ha r j heq
  have hndP : (I.pColList ha plan).Nodup := by
    unfold pColList; rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange I.P)).imp (fun hne heq => hne (I.pCol_inj ha plan heq))
  have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
  have hGgH := I.G_add_g_add_H_le_two_a ha
  refine ⟨?_, ?_, ?_⟩
  · unfold row23Used; rw [List.nodup_append]
    refine ⟨hndB, hndP, ?_⟩
    intro x hx y hy heq
    unfold pColList at hy; rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
    have hne := I.pCol_ne_initBase ha plan i
    unfold base23List at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact hne.1 r (List.mem_range.mp hr) heq.symm
    · rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact hne.2 j heq.symm
  · unfold row23Used base23List pColList R; simp; omega
  · intro x hx; unfold row23Used base23List pColList at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        rw [List.mem_range] at hr
        have := I.skipCross_bounds ha r; omega
      · rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        have hcb := (I.crossX_bounds ha j).2
        have hpos : 1 ≤ I.crossX ha j := by unfold crossX; omega
        omega
    · rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      have := I.pCol_bounds ha plan i; omega

theorem compX_spec (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.compX ha plan).Pairwise (· < ·) ∧
    (I.compX ha plan).length = I.D - I.R ∧
    (∀ x ∈ I.compX ha plan, I.G + I.g + I.H < x ∧ x ≤ I.D ∧ ∀ i : Fin I.P, x ≠ I.pCol ha plan i) := by
  have hr1 := I.row1Used_props ha plan
  have hcomp := length_filter_complement (rangeClosed 1 I.D) (fun x => (I.row1Used ha plan).contains x)
  have hrc : (rangeClosed 1 I.D).length = I.D := by rw [rangeClosed_length]; omega
  have hf := filter_rangeClosed_contains_length hr1.1 hr1.2.2
  refine ⟨filter_pairwise_lt (rangeClosed_pairwise_lt 1 I.D) _, by unfold compX; omega, ?_⟩
  intro x hx
  unfold compX at hx; rw [List.mem_filter, mem_rangeClosed] at hx
  have hnot : x ∉ I.row1Used ha plan := by
    intro hm; have ht := List.contains_iff_mem.mpr hm
    have hf2 := hx.2; rw [ht] at hf2; cases hf2
  refine ⟨?_, hx.1.2, ?_⟩
  · by_cases hle : x ≤ I.G + I.g + I.H
    · exfalso; exact hnot (List.mem_append_left _ (mem_rangeClosed.mpr ⟨hx.1.1, hle⟩))
    · omega
  · intro i heq; subst heq
    exact hnot (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

theorem compY_spec (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) :
    (I.compY ha plan).Pairwise (· < ·) ∧
    (I.compY ha plan).length = I.D - I.R ∧
    (∀ y ∈ I.compY ha plan,
      1 ≤ y ∧ y ≤ I.D ∧
      (∀ g : Fin I.G, y ≠ I.guardSrc ha plan g) ∧
      (∀ k : Fin I.g, y ≠ I.outerInitOff ha k) ∧
      (∀ j : Fin I.H, y ≠ I.crossX ha j) ∧
      (∀ i : Fin I.P, y ≠ I.pCol ha plan i) ∧
      (∀ g : Fin I.G, y ≠ I.gEnd ha plan g) ∧
      (∀ i : Fin I.P, y ≠ I.pPred ha plan i)) := by
  have hr23 := I.row23Used_props ha plan
  have hcomp := length_filter_complement (rangeClosed 1 I.D) (fun x => (I.row23Used ha plan).contains x)
  have hrc : (rangeClosed 1 I.D).length = I.D := by rw [rangeClosed_length]; omega
  have hf := filter_rangeClosed_contains_length hr23.1 hr23.2.2
  have hak := I.allKeys_spec ha plan
  refine ⟨filter_pairwise_lt (rangeClosed_pairwise_lt 1 I.D) _, by unfold compY; omega, ?_⟩
  intro y hy
  unfold compY at hy; rw [List.mem_filter, mem_rangeClosed] at hy
  have hnot : y ∉ I.row23Used ha plan := by
    intro hm; have ht := List.contains_iff_mem.mpr hm
    have hf2 := hy.2; rw [ht] at hf2; cases hf2
  have hng : ∀ g : Fin I.G, y ≠ I.guardSrc ha plan g := fun g heq => hnot (by
    rw [heq]; exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨I.guardReRank ha plan g, List.mem_range.mpr (I.guardReRank_lt ha plan g), rfl⟩)))
  have hno : ∀ k : Fin I.g, y ≠ I.outerInitOff ha k := fun k heq => hnot (by
    rw [heq]; exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨I.outerInitRank ha k, List.mem_range.mpr (I.outerInitRank_lt ha k), rfl⟩)))
  have hnc : ∀ j : Fin I.H, y ≠ I.crossX ha j := fun j heq => hnot (by
    rw [heq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
  have hnp : ∀ i : Fin I.P, y ≠ I.pCol ha plan i := fun i heq => hnot (by
    rw [heq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  have hnot_k : y ∉ I.allKeys ha plan := by
    intro hmk
    rcases (hak.2.2.2 y).mp hmk with ⟨g, hg⟩ | ⟨i, hi⟩
    · exact hng g hg.symm
    · exact hnp i hi.symm
  exact ⟨hy.1.1, hy.1.2, hng, hno, hnc, hnp,
    fun g heq => hnot_k ((hak.2.2.1 y).mpr (Or.inl ⟨g, heq.symm⟩)),
    fun i heq => hnot_k ((hak.2.2.1 y).mpr (Or.inr ⟨i, heq.symm⟩))⟩

private theorem comp_used_countLe_le (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (y : Nat) :
    countLe ((rangeClosed 1 I.D).filter (fun x => (I.row23Used ha plan).contains x)) y ≤
    countLe ((rangeClosed 1 I.D).filter (fun x => (I.row1Used ha plan).contains x)) y := by
  by_cases hle : y ≤ I.G + I.g + I.H
  · have h1 : countLe ((rangeClosed 1 I.D).filter (fun x => (I.row23Used ha plan).contains x)) y ≤ y :=
      countLe_le_self (filter_pairwise_lt (rangeClosed_pairwise_lt 1 I.D) _)
        (fun x hx' => (mem_rangeClosed.mp (List.mem_filter.mp hx').1).1) y
    have h2 : y ≤ countLe ((rangeClosed 1 I.D).filter (fun x => (I.row1Used ha plan).contains x)) y := by
      unfold countLe; rw [List.countP_eq_length_filter]
      have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
      have hGgH := I.G_add_g_add_H_le_two_a ha
      have hsub : ∀ x ∈ rangeClosed 1 y,
          x ∈ ((rangeClosed 1 I.D).filter (fun w => (I.row1Used ha plan).contains w)).filter (fun w => decide (w ≤ y)) := by
        intro x hx'; rw [mem_rangeClosed] at hx'
        rw [List.mem_filter, List.mem_filter, mem_rangeClosed, List.contains_iff_mem, decide_eq_true_iff]
        exact ⟨⟨⟨hx'.1, by omega⟩, List.mem_append_left _ (mem_rangeClosed.mpr ⟨hx'.1, by omega⟩)⟩, hx'.2⟩
      have hle' := nodup_subset_len_le ((rangeClosed_pairwise_lt 1 y).imp (fun h => Nat.ne_of_lt h)) hsub
      rw [rangeClosed_length] at hle'; omega
    exact Nat.le_trans h1 h2
  · unfold countLe; rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    let L23 := ((rangeClosed 1 I.D).filter (fun w => (I.row23Used ha plan).contains w)).filter (fun w => decide (w ≤ y))
    let L1 := ((rangeClosed 1 I.D).filter (fun w => (I.row1Used ha plan).contains w)).filter (fun w => decide (w ≤ y))
    let Psub := (I.pColList ha plan).filter (fun w => decide (w ≤ y))
    have hL23_le : L23.length ≤ (I.base23List ha).length + Psub.length := by
      have hnd : L23.Nodup :=
        (((rangeClosed_pairwise_lt 1 I.D).filter _).filter _).imp (fun h => Nat.ne_of_lt h)
      have hsub : ∀ x ∈ L23, x ∈ I.base23List ha ++ Psub := by
        intro x hx'; dsimp only [L23] at hx'
        rw [List.mem_filter, List.mem_filter, List.contains_iff_mem] at hx'
        unfold row23Used at hx'
        rcases List.mem_append.mp hx'.1.2 with hb | hp
        · exact List.mem_append_left _ hb
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hp, hx'.2⟩)
      have hle' := nodup_subset_len_le hnd hsub
      rwa [List.length_append] at hle'
    have hL1_ge : (I.G + I.g + I.H) + Psub.length ≤ L1.length := by
      have hnd1 : (rangeClosed 1 (I.G + I.g + I.H)).Nodup :=
        (rangeClosed_pairwise_lt 1 (I.G + I.g + I.H)).imp (fun h => Nat.ne_of_lt h)
      have hndP : Psub.Nodup := by
        have hr1 := (I.row1Used_props ha plan).1
        unfold row1Used at hr1
        exact ((List.nodup_append.mp hr1).2.1).filter _
      have h4a : 4 * I.a < I.D := by have := I.dOff_add_a; have := I.hDr; have := I.a_pos; omega
      have hGgH := I.G_add_g_add_H_le_two_a ha
      have hsub1 : ∀ x ∈ rangeClosed 1 (I.G + I.g + I.H), x ∈ L1 := by
        intro x hx'; rw [mem_rangeClosed] at hx'
        dsimp only [L1]; rw [List.mem_filter, List.mem_filter, mem_rangeClosed, List.contains_iff_mem, decide_eq_true_iff]
        exact ⟨⟨⟨hx'.1, by omega⟩, List.mem_append_left _ (mem_rangeClosed.mpr hx')⟩, by omega⟩
      have hsubP : ∀ x ∈ Psub, x ∈ L1 := by
        intro x hx'; dsimp only [Psub] at hx'; rw [List.mem_filter] at hx'
        unfold pColList at hx'; rcases List.mem_map.mp hx'.1 with ⟨i, _, rfl⟩
        have hbd := I.pCol_bounds ha plan i
        dsimp only [L1]; rw [List.mem_filter, List.mem_filter, mem_rangeClosed, List.contains_iff_mem]
        exact ⟨⟨⟨by omega, hbd.2⟩, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩, hx'.2⟩
      have hdisj : ∀ x ∈ rangeClosed 1 (I.G + I.g + I.H), x ∉ Psub := by
        intro x hx' hxp; rw [mem_rangeClosed] at hx'
        dsimp only [Psub] at hxp; rw [List.mem_filter] at hxp
        unfold pColList at hxp; rcases List.mem_map.mp hxp.1 with ⟨i, _, rfl⟩
        have := (I.pCol_bounds ha plan i).1; omega
      have hnd_app : (rangeClosed 1 (I.G + I.g + I.H) ++ Psub).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd1, hndP, fun x hx' y' hy' heq => hdisj x hx' (heq ▸ hy')⟩
      have hsub_app : ∀ x ∈ rangeClosed 1 (I.G + I.g + I.H) ++ Psub, x ∈ L1 := by
        intro x hx'
        rcases List.mem_append.mp hx' with h1 | h2
        · exact hsub1 x h1
        · exact hsubP x h2
      have hsum := nodup_subset_len_le hnd_app hsub_app
      rw [List.length_append, rangeClosed_length] at hsum
      have hsub0 : I.G + I.g + I.H + 1 - 1 = I.G + I.g + I.H := Nat.add_sub_cancel _ 1
      rwa [hsub0] at hsum
    have hblen : (I.base23List ha).length = I.G + I.g + I.H := by unfold base23List; simp
    rw [hblen] at hL23_le
    exact Nat.le_trans hL23_le hL1_ge

theorem comp_dom_thm (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha)
    (c : Fin (I.D - I.R)) :
    (I.compY ha plan)[c.val]'(by rw [(I.compY_spec ha plan).2.1]; exact c.isLt) ≤
    (I.compX ha plan)[c.val]'(by rw [(I.compX_spec ha plan).2.1]; exact c.isLt) := by
  have hx := I.compX_spec ha plan
  have hy := I.compY_spec ha plan
  have hdom : ∀ y : Nat, countLe (I.compX ha plan) y ≤ countLe (I.compY ha plan) y := by
    intro y
    have hcx := countLe_filter_complement (fun x => (I.row1Used ha plan).contains x) I.D y
    have hcy := countLe_filter_complement (fun x => (I.row23Used ha plan).contains x) I.D y
    have hused := I.comp_used_countLe_le ha plan y
    have heq : countLe (I.compX ha plan) y +
        countLe ((rangeClosed 1 I.D).filter (fun x => (I.row1Used ha plan).contains x)) y =
        countLe (I.compY ha plan) y +
        countLe ((rangeClosed 1 I.D).filter (fun x => (I.row23Used ha plan).contains x)) y :=
      hcx.trans hcy.symm
    exact Nat.le_of_add_le_add_right (by
      have hle := Nat.add_le_add_left hused (countLe (I.compX ha plan) y)
      rwa [heq] at hle)
  exact rank_dom_of_countLe hx.1 hy.1 hdom (by rw [hx.2.1]; exact c.isLt) (by rw [hy.2.1]; exact c.isLt)

theorem pCol_add_B_le_D (I : MixedInput) (ha : I.a < 2 * I.t) (plan : I.PathPlan ha) (i : Fin I.P) :
    I.pCol ha plan i + I.B ha i ≤ I.D := by
  have hordSpec := I.realizeOrdLoop_spec ha plan (I.ordPos ha plan).length (Nat.le_refl _)
  by_cases hi : i.val < I.Ppos ha
  · have hown := I.ownerPathIdx_spec ha plan i.val hi
    cases hsp : (plan.paths[I.ownerPathIdx ha plan i.val]'hown.1).2.2 with
    | true =>
      rcases I.pCol_spec_eq ha plan i hi hsp with ⟨hl, hcol, _, hfst⟩
      rw [hcol]
      have hsb := (I.specCol_bounds ha plan _ hl).2.1
      have hmem : I.ownerPathIdx ha plan i.val ∈ I.specPos ha plan :=
        (I.mem_specPos_iff ha plan _).mpr ⟨hown.1, hsp⟩
      have hgo := getElem_idxOf_of_mem hmem
      have hcongr : ∀ {a b : Nat} (ha' : a < plan.paths.length) (hb' : b < plan.paths.length),
          a = b → plan.paths[a]'ha' = plan.paths[b]'hb' := by intro a b _ _ he; subst he; rfl
      have hpeq := hcongr (((I.mem_specPos_iff ha plan _).mp (List.getElem_mem hl)).1) hown.1 hgo
      have hfin : (⟨(plan.paths[(I.specPos ha plan)[(I.specPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hl]'(((I.mem_specPos_iff ha plan _).mp (List.getElem_mem hl)).1)).1,
            by have := plan.nonempty_mem _ (List.getElem_mem (((I.mem_specPos_iff ha plan _).mp (List.getElem_mem hl)).1)); have := I.Ppos_le_P ha; omega⟩ : Fin I.P) = i :=
        Fin.ext (by dsimp only; rw [hpeq]; exact hfst.symm)
      rwa [hfin] at hsb
    | false =>
      rcases I.pCol_ord_eq ha plan i hi hsp with ⟨hj, hk, _, hcol, _⟩
      have hmc := ((hordSpec.2.2.2.2.1 _ hj).2.2.1 _ (List.getElem_mem hk)).2.2
      unfold ordFinalCols at hcol hmc; rw [hcol]
      have hS_le : I.S ⟨I.G - I.M ha + (I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj,
            by have := ((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1; have := plan.length_le; have := I.M_le_G ha; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha ≤
          I.S ⟨I.G + 2 * i.val + 1, by have := i.isLt; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha := by
        unfold S s; dsimp only
        have hidx_lt := ((I.mem_ordPos_iff ha plan _).mp (List.getElem_mem hj)).1
        have hlen := plan.length_le
        have hM := I.M_le_G ha
        have hd := I.hd_sorted ⟨I.dOff + (I.G - I.M ha + (I.ordPos ha plan)[(I.ordPos ha plan).idxOf (I.ownerPathIdx ha plan i.val)]'hj), by have := I.dOff_add_a; have := I.C_le_t ha; have := I.t_le_n; have := (I.count_identities ha).2.2.2.2.1; omega⟩
          ⟨I.dOff + (I.G + 2 * i.val + 1), by have := I.dOff_add_a; have := I.C_le_t ha; have := I.t_le_n; have := i.isLt; have := (I.count_identities ha).2.2.2.2.1; omega⟩
          (by dsimp only; omega)
        omega
      have hS_le_D : I.S ⟨I.G + 2 * i.val + 1, by have := i.isLt; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha ≤ I.D :=
        Nat.min_le_left _ _
      unfold B; omega
  · have hge : I.Ppos ha ≤ i.val := by omega
    rw [(I.A_B_zero_of_ge_Ppos ha i hge).2, Nat.add_zero]
    exact (I.pCol_bounds ha plan i).2

/-! ### Part 5: Packaged `RealizedPaths` structure for Section 7 (`Tail.lean`) -/

/-- Complete output of Section 6 path realization, consumed directly by Section 7 (`Tail.lean`). -/
structure RealizedPaths (I : MixedInput) (ha : I.a < 2 * I.t) where
  guardSrc : Fin I.G → Nat
  guardEnd : Fin I.G → Nat
  pairCol : Fin I.P → Nat
  pairPred : Fin I.P → Nat
  allKeys : List Nat
  compX : List Nat
  compY : List Nat
  guardSrc_bounds : ∀ g, 1 ≤ guardSrc g ∧ guardSrc g ≤ I.D
  guardSrc_le_two_a : ∀ g, guardSrc g ≤ 2 * I.a
  guardSrc_inj : ∀ g1 g2, guardSrc g1 = guardSrc g2 → g1 = g2
  guardSrc_ne_outer : ∀ g (k : Fin I.g), guardSrc g ≠ I.outerInitOff ha k
  guardSrc_ne_cross : ∀ g (j : Fin I.H), guardSrc g ≠ I.crossX ha j
  guardEnd_bounds : ∀ g, 1 ≤ guardEnd g ∧ guardEnd g ≤ I.D
  guardEnd_inj : ∀ g1 g2, guardEnd g1 = guardEnd g2 → g1 = g2
  guardEnd_ne_outer : ∀ g (k : Fin I.g), guardEnd g ≠ I.outerInitOff ha k
  guardEnd_ne_cross : ∀ g (j : Fin I.H), guardEnd g ≠ I.crossX ha j
  guardEnd_urgent : ∀ g : Fin I.G, g.val < I.u → guardSrc g = g.val + 1 ∧ guardEnd g = g.val + 1
  guardEnd_gt_u : ∀ g : Fin I.G, I.u ≤ g.val → I.u < guardEnd g
  guard_wait : ∀ g : Fin I.G, guardSrc g ≤ guardEnd g ∧
    guardEnd g - guardSrc g ≤ I.S ⟨g.val, by have := g.isLt; have := (I.count_identities ha).2.2.2.2.1; omega⟩ ha
  pairCol_bounds : ∀ i, I.G + I.g + I.H < pairCol i ∧ pairCol i ≤ I.D
  pairCol_add_B_le_D : ∀ i, pairCol i + I.B ha i ≤ I.D
  pairCol_inj : ∀ i1 i2, pairCol i1 = pairCol i2 → i1 = i2
  pairCol_ne_guardSrc : ∀ i g, pairCol i ≠ guardSrc g
  pairCol_ne_outer : ∀ i (k : Fin I.g), pairCol i ≠ I.outerInitOff ha k
  pairCol_ne_cross : ∀ i (j : Fin I.H), pairCol i ≠ I.crossX ha j
  pairPred_bounds : ∀ i, 1 ≤ pairPred i ∧ pairPred i ≤ I.D
  pairPred_inj : ∀ i1 i2, pairPred i1 = pairPred i2 → i1 = i2
  pairPred_ne_guardEnd : ∀ i g, pairPred i ≠ guardEnd g
  pairPred_ne_outer : ∀ i (k : Fin I.g), pairPred i ≠ I.outerInitOff ha k
  pairPred_ne_cross : ∀ i (j : Fin I.H), pairPred i ≠ I.crossX ha j
  pairPred_gt_u : ∀ i, I.u < pairPred i
  pair_eq8 : ∀ i, pairPred i + I.A ha i ≤ pairCol i
  pair_tail_bound : ∀ i, I.q + I.H + countLe allKeys (pairPred i) + I.B ha i ≤ pairCol i
  allKeys_pairwise_lt : allKeys.Pairwise (· < ·)
  allKeys_length : allKeys.length = I.G + I.P
  mem_allKeys_iff : ∀ x, x ∈ allKeys ↔ (∃ g, guardEnd g = x) ∨ (∃ i, pairPred i = x)
  compX_pairwise_lt : compX.Pairwise (· < ·)
  compX_length : compX.length = I.D - I.R
  compX_mem : ∀ x ∈ compX, I.G + I.g + I.H < x ∧ x ≤ I.D ∧ ∀ i, x ≠ pairCol i
  compY_pairwise_lt : compY.Pairwise (· < ·)
  compY_length : compY.length = I.D - I.R
  compY_mem : ∀ y ∈ compY, 1 ≤ y ∧ y ≤ I.D ∧
    (∀ g, y ≠ guardSrc g) ∧ (∀ k : Fin I.g, y ≠ I.outerInitOff ha k) ∧
    (∀ j : Fin I.H, y ≠ I.crossX ha j) ∧ (∀ i, y ≠ pairCol i) ∧
    (∀ g, y ≠ guardEnd g) ∧ (∀ i, y ≠ pairPred i)
  comp_dom : ∀ c : Fin (I.D - I.R),
    compY[c.val]'(by rw [compY_length]; exact c.isLt) ≤
    compX[c.val]'(by rw [compX_length]; exact c.isLt)

/-- Constructs the complete `RealizedPaths` package from `I.buildPathPlan ha`. -/
def buildRealizedPaths (I : MixedInput) (ha : I.a < 2 * I.t) : I.RealizedPaths ha :=
  let plan := I.buildPathPlan ha
  { guardSrc := I.guardSrc ha plan
    guardEnd := I.gEnd ha plan
    pairCol := I.pCol ha plan
    pairPred := I.pPred ha plan
    allKeys := I.allKeys ha plan
    compX := I.compX ha plan
    compY := I.compY ha plan
    guardSrc_bounds := fun g => (I.row2Val_bounds_and_disj ha plan (Sum.inl g)).1
    guardSrc_le_two_a := fun g => (I.guardSrc_bounds ha plan g).2.2
    guardSrc_inj := fun _ _ h => I.guardSrc_inj ha plan h
    guardSrc_ne_outer := fun g k => I.guardSrc_ne_outer ha plan g k
    guardSrc_ne_cross := fun g j => I.guardSrc_ne_cross ha plan g j
    guardEnd_bounds := fun g => (I.row3Val_bounds_and_disj ha plan (Sum.inl g)).1
    guardEnd_inj := fun _ _ h => I.gEnd_inj ha plan h
    guardEnd_ne_outer := fun g k => (I.row3Val_bounds_and_disj ha plan (Sum.inl g)).2.1 k
    guardEnd_ne_cross := fun g j => (I.row3Val_bounds_and_disj ha plan (Sum.inl g)).2.2 j
    guardEnd_urgent := fun g hg => I.gEnd_urgent ha plan g hg
    guardEnd_gt_u := fun g hg => I.gEnd_gt_u_of_ge ha plan g hg
    guard_wait := fun g => I.guard_wait_thm ha plan g
    pairCol_bounds := fun i => I.pCol_bounds ha plan i
    pairCol_add_B_le_D := fun i => I.pCol_add_B_le_D ha plan i
    pairCol_inj := fun _ _ h => I.pCol_inj ha plan h
    pairCol_ne_guardSrc := fun i g => (I.pCol_ne_initBase ha plan i).1 (I.guardReRank ha plan g) (I.guardReRank_lt ha plan g)
    pairCol_ne_outer := fun i k => (I.pCol_ne_initBase ha plan i).1 (I.outerInitRank ha k) (I.outerInitRank_lt ha k)
    pairCol_ne_cross := fun i j => (I.pCol_ne_initBase ha plan i).2 j
    pairPred_bounds := fun i => (I.row3Val_bounds_and_disj ha plan (Sum.inr i)).1
    pairPred_inj := fun _ _ h => I.pPred_inj ha plan h
    pairPred_ne_guardEnd := fun i g h => I.gEnd_ne_pPred ha plan g i h.symm
    pairPred_ne_outer := fun i k => (I.row3Val_bounds_and_disj ha plan (Sum.inr i)).2.1 k
    pairPred_ne_cross := fun i j => (I.row3Val_bounds_and_disj ha plan (Sum.inr i)).2.2 j
    pairPred_gt_u := fun i => I.pPred_gt_u ha plan i
    pair_eq8 := fun i => I.pair_eq8_thm ha plan i
    pair_tail_bound := fun i => I.pair_tail_bound_thm ha plan i
    allKeys_pairwise_lt := (I.allKeys_spec ha plan).1
    allKeys_length := (I.allKeys_spec ha plan).2.1
    mem_allKeys_iff := (I.allKeys_spec ha plan).2.2.1
    compX_pairwise_lt := (I.compX_spec ha plan).1
    compX_length := (I.compX_spec ha plan).2.1
    compX_mem := (I.compX_spec ha plan).2.2
    compY_pairwise_lt := (I.compY_spec ha plan).1
    compY_length := (I.compY_spec ha plan).2.1
    compY_mem := (I.compY_spec ha plan).2.2
    comp_dom := fun c => I.comp_dom_thm ha plan c }

end MixedInput

end Pinwheel.ThreeVisits.MixedPaths
