import Pinwheel.Basic
import Pinwheel.Schedule
import Pinwheel.TwoVisits.Calendar

namespace Pinwheel.ThreeVisits

/-! ## Shared helpers for compact mixed schedules and terminal-date moves -/

/-- Insert `v` into a list in nondecreasing order. -/
def insertSorted (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertSorted v xs

theorem insertSorted_length (v : Nat) (l : List Nat) :
    (insertSorted v l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold insertSorted
    split
    · rfl
    · simp only [List.length_cons, ih]

theorem insertSorted_mem {v x : Nat} {l : List Nat} :
    x ∈ insertSorted v l ↔ x = v ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

/-- Replace the last element of a nonempty visit list with an earlier date `v` and re-sort. -/
def moveLastEarlier (vs : List Nat) (v : Nat) : List Nat :=
  insertSorted v vs.dropLast

theorem moveLastEarlier_length {vs : List Nat} (hne : vs ≠ []) (v : Nat) :
    (moveLastEarlier vs v).length = vs.length := by
  unfold moveLastEarlier
  rw [insertSorted_length, List.length_dropLast]
  have hpos : 0 < vs.length := List.length_pos_iff.mpr hne
  omega

theorem moveLastEarlier_mem {vs : List Nat} {v x : Nat} :
    x ∈ moveLastEarlier vs v ↔ x = v ∨ x ∈ vs.dropLast :=
  insertSorted_mem

/-- Moving a terminal (last) visit earlier into a vacant positive date `v` preserves validity! -/
theorem validVisits_moveLastEarlier {prev d v : Nat} {vs : List Nat}
    (hne : vs ≠ []) (hvalid : ValidVisitsFrom prev d vs)
    (hprev : prev < v) (hnot : v ∉ vs) (hlt : v < vs.getLast hne) :
    ValidVisitsFrom prev d (moveLastEarlier vs v) := by
  induction vs generalizing prev with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      -- `vs = [a]`: `dropLast = []`, result is `[v]`, and `prev < v < a ≤ prev + d`.
      rcases hvalid with ⟨_, hle, _⟩
      simp only [List.getLast_singleton] at hlt
      simp only [moveLastEarlier, List.dropLast_singleton, insertSorted, ValidVisitsFrom]
      exact ⟨hprev, by omega, trivial⟩
    | cons b bs =>
      -- `vs = a :: b :: bs`: `dropLast = a :: (b :: bs).dropLast`.
      rcases hvalid with ⟨hlt_a, hle_a, hvalid_tail⟩
      have hne_tail : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hlast : (a :: b :: bs).getLast hne = (b :: bs).getLast hne_tail :=
        List.getLast_cons hne_tail
      rw [hlast] at hlt
      have hnot_a : v ≠ a := fun h => hnot (by simp [h])
      have hnot_tail : v ∉ b :: bs := fun h => hnot (by simp [h])
      simp only [moveLastEarlier, List.dropLast_cons_of_ne_nil hne_tail, insertSorted]
      by_cases hva : v ≤ a
      · -- `prev < v < a`: inserting `v` before `a` splits the wait `[prev, a]` and drops the last element.
        simp only [hva, ↓reduceIte, ValidVisitsFrom]
        refine ⟨hprev, by omega, by omega, by omega, ?_⟩
        -- `(b :: bs).dropLast` is a prefix of `b :: bs`, hence valid from `a`.
        have hdrop_eq : (b :: bs).dropLast = (b :: bs).take ((b :: bs).length - 1) := by
          rw [List.dropLast_eq_take]
        rw [hdrop_eq]
        exact validVisitsFrom_take _ hvalid_tail
      · -- `a < v`: keep `a` and recursively move the last of `b :: bs` to `v`.
        simp only [hva, ↓reduceIte, ValidVisitsFrom]
        exact ⟨hlt_a, hle_a, ih hne_tail hvalid_tail (by omega) hnot_tail hlt⟩

/-- In a compact schedule filling `[1, totalQuota q]`, every day `t ∈ [1, totalQuota q]`
is visited by a unique task. -/
theorem compact_used_all {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (hcomp : S.IsCompact)
    {t : Nat} (ht1 : 1 ≤ t) (ht2 : t ≤ Pinwheel.TwoVisits.totalQuota q) :
    S.UsedDay t := by
  -- The `totalQuota q` visits are all distinct and lie in `[1, totalQuota q]`,
  -- so they must cover every day in `[1, totalQuota q]`.
  apply Classical.byContradiction
  intro hnot
  -- Otherwise all `totalQuota q` visits lie in `[1, totalQuota q] \ {t}`, which has size `totalQuota q - 1`.
  let allVisits : List Nat := (List.finRange ds.length).flatMap S.visits
  have hlen_all : allVisits.length = Pinwheel.TwoVisits.totalQuota q := by
    unfold allVisits Pinwheel.TwoVisits.totalQuota
    have : ∀ (l : List (Fin ds.length)),
        (l.flatMap S.visits).length = (l.map q).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
                   S.length_eq x, ih]
    exact this (List.finRange ds.length)
  have hnodup_all : allVisits.Nodup := by
    unfold allVisits
    have hfin : (List.finRange ds.length).Nodup := List.nodup_finRange ds.length
    have : ∀ (l : List (Fin ds.length)), l.Nodup → (l.flatMap S.visits).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons i is ih =>
        intro hl
        rw [List.nodup_cons] at hl
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨validVisits_nodup (S.valid i), ih hl.2, ?_⟩
        intro a ha b hb heq
        subst heq
        rw [List.mem_flatMap] at hb
        rcases hb with ⟨j, hj, hbj⟩
        have hij := S.disjoint i j a ha hbj
        exact hl.1 (hij ▸ hj)
    exact this _ hfin
  -- Map each `x ∈ allVisits` to `if x < t then x else x - 1`, which is `Nodup` in `[1, totalQuota q - 1]`.
  let shifted := allVisits.map (fun x => if x < t then x else x - 1)
  have hnot_in : t ∉ allVisits := by
    intro hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨i, _, hi⟩
    exact hnot ⟨i, hi⟩
  have hbounds : ∀ x ∈ allVisits, 1 ≤ x ∧ x ≤ Pinwheel.TwoVisits.totalQuota q ∧ x ≠ t := by
    intro x hx
    have hx_ne : x ≠ t := fun h => hnot_in (h ▸ hx)
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨i, _, hi⟩
    exact ⟨validVisits_pos (S.valid i) x hi,
           Pinwheel.TwoVisits.compact_visit_le_totalQuota S hcomp i x hi, hx_ne⟩
  have hsh_nodup : shifted.Nodup := by
    dsimp only [shifted]
    have : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x ≠ t) →
        (l.map (fun x => if x < t then x else x - 1)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a as ih =>
        intro hl hne
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl.2 (fun x hx => hne x (by simp [hx]))⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨b, hb, hba⟩
        have ha_ne := hne a (by simp)
        have hb_ne := hne b (by simp [hb])
        have heq : b = a := by split at hba <;> split at hba <;> omega
        exact hl.1 (heq ▸ hb)
    exact this allVisits hnodup_all (fun x hx => (hbounds x hx).2.2)
  have hsh_bounds : ∀ y ∈ shifted, 1 ≤ y ∧ y ≤ Pinwheel.TwoVisits.totalQuota q - 1 := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hb := hbounds x hx
    split <;> omega
  -- `Nodup` list in `[1, N]` has length `≤ N`.
  have hlen_le : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ y ∈ l, 1 ≤ y ∧ y ≤ N) → l.length ≤ N := by
    intro N
    induction N with
    | zero =>
      intro l _ hb
      cases l with
      | nil => exact Nat.le_refl 0
      | cons a _ => have := hb a (by simp); omega
    | succ N ih =>
      intro l hl hb
      by_cases hmem : N + 1 ∈ l
      · let l' := l.filter (fun y => decide (y ≠ N + 1))
        have hl'_len : l'.length + 1 = l.length := by
          clear ih hb
          dsimp only [l']
          induction l with
          | nil => cases hmem
          | cons a as ihs =>
            rw [List.nodup_cons] at hl
            simp only [List.mem_cons] at hmem
            simp only [List.filter_cons]
            rcases hmem with rfl | hmem
            · have hkeep : as.filter (fun y => decide (y ≠ N + 1)) = as := by
                rw [List.filter_eq_self]
                intro y hy; rw [decide_eq_true_iff]; intro heq; exact hl.1 (heq ▸ hy)
              have hdec : decide (N + 1 ≠ N + 1) = false := by simp
              rw [hdec, hkeep]; simp
            · have hne : a ≠ N + 1 := fun h => hl.1 (h ▸ hmem)
              rw [decide_eq_true hne]; simp only [↓reduceIte, List.length_cons]
              have := ihs hl.2 hmem; omega
        have hl'_le := ih l' (hl.filter _) (fun y hy => by
          rw [List.mem_filter, decide_eq_true_iff] at hy
          have := hb y hy.1; omega)
        omega
      · exact Nat.le_trans (ih l hl (fun y hy => by
          have := hb y hy; have : y ≠ N + 1 := fun h => hmem (h ▸ hy); omega)) (Nat.le_succ N)
  have hle := hlen_le (Pinwheel.TwoVisits.totalQuota q - 1) shifted hsh_nodup hsh_bounds
  rw [List.length_map, hlen_all] at hle
  omega

/-- The owner of day `t` in a compact schedule (valid for `1 ≤ t ≤ totalQuota q`). -/
noncomputable def compactOwner {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (hcomp : S.IsCompact)
    {t : Nat} (ht1 : 1 ≤ t) (ht2 : t ≤ Pinwheel.TwoVisits.totalQuota q) : Fin ds.length :=
  (compact_used_all S hcomp ht1 ht2).choose

theorem compactOwner_mem {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (hcomp : S.IsCompact)
    {t : Nat} (ht1 : 1 ≤ t) (ht2 : t ≤ Pinwheel.TwoVisits.totalQuota q) :
    t ∈ S.visits (compactOwner S hcomp ht1 ht2) :=
  (compact_used_all S hcomp ht1 ht2).choose_spec

theorem compactOwner_unique {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (hcomp : S.IsCompact)
    {t : Nat} (ht1 : 1 ≤ t) (ht2 : t ≤ Pinwheel.TwoVisits.totalQuota q)
    {i : Fin ds.length} (hi : t ∈ S.visits i) :
    i = compactOwner S hcomp ht1 ht2 :=
  S.disjoint i (compactOwner S hcomp ht1 ht2) t hi (compactOwner_mem S hcomp ht1 ht2)

/-- A day `t` in a schedule is terminal if it is the last visit of its owning task. -/
def IsTerminal {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (t : Nat) : Prop :=
  ∃ i, (S.visits i).getLast? = some t

theorem getLast?_eq_some_iff_last {vs : List Nat} {t : Nat} :
    vs.getLast? = some t ↔ ∃ hne : vs ≠ [], vs.getLast hne = t := by
  cases vs with
  | nil => simp
  | cons a as =>
    constructor
    · intro h
      refine ⟨List.cons_ne_nil a as, ?_⟩
      rw [← Option.some_inj, ← List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]
      exact h
    · rintro ⟨hne, rfl⟩
      exact List.getLast?_eq_some_getLast hne

/-- If `t` is the last visit of task `i`, then every visit of `i` is `≤ t`. -/
theorem le_of_mem_of_getLast? {d t : Nat} {vs : List Nat}
    (hvalid : ValidVisits d vs) (hlast : vs.getLast? = some t) :
    ∀ u ∈ vs, u ≤ t := by
  have hpw := validVisitsFrom_pairwise_lt hvalid
  rcases getLast?_eq_some_iff_last.mp hlast with ⟨hne, rfl⟩
  intro u hu
  rcases List.getElem_of_mem hu with ⟨k, hk, rfl⟩
  have hpos : 0 < vs.length := List.length_pos_iff.mpr hne
  have hgetLast : vs.getLast hne = vs[vs.length - 1]'(by omega) := List.getLast_eq_getElem hne
  rw [hgetLast]
  by_cases hkeq : k = vs.length - 1
  · simp [hkeq]
  · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hpw k (vs.length - 1) hk (by omega) (by omega))

/-- In a compact schedule, the last day `totalQuota q` (when `≥ 1`) is always terminal. -/
theorem last_day_isTerminal {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (hcomp : S.IsCompact)
    (hpos : 1 ≤ Pinwheel.TwoVisits.totalQuota q) :
    IsTerminal S (Pinwheel.TwoVisits.totalQuota q) := by
  let M := Pinwheel.TwoVisits.totalQuota q
  let i := compactOwner S hcomp hpos (Nat.le_refl M)
  have hmem : M ∈ S.visits i := compactOwner_mem S hcomp hpos (Nat.le_refl M)
  have hne : S.visits i ≠ [] := List.ne_nil_of_mem hmem
  refine ⟨i, ?_⟩
  rw [getLast?_eq_some_iff_last]
  refine ⟨hne, ?_⟩
  have hle1 : (S.visits i).getLast hne ≤ M :=
    Pinwheel.TwoVisits.compact_visit_le_totalQuota S hcomp i _ (List.getLast_mem hne)
  have hle2 : M ≤ (S.visits i).getLast hne :=
    le_of_mem_of_getLast? (S.valid i) (List.getLast?_eq_some_getLast hne) M hmem
  omega

/-- Find the earliest terminal day strictly after `K` in `[K + 1, M]`. -/
theorem exists_earliest_terminal {ds : List Nat} {q : Fin ds.length → Nat}
    (S : MixedSchedule ds q) (hcomp : S.IsCompact)
    {K : Nat} (hK : K < Pinwheel.TwoVisits.totalQuota q) :
    ∃ h, K < h ∧ h ≤ Pinwheel.TwoVisits.totalQuota q ∧
      IsTerminal S h ∧ ∀ u, K < u → u < h → ¬ IsTerminal S u := by
  let M := Pinwheel.TwoVisits.totalQuota q
  have hM : IsTerminal S M := last_day_isTerminal S hcomp (by omega)
  suffices ∀ (d : Nat) (h : Nat), h - K ≤ d → K < h → h ≤ M → IsTerminal S h →
      ∃ h₀, K < h₀ ∧ h₀ ≤ M ∧ IsTerminal S h₀ ∧ ∀ u, K < u → u < h₀ → ¬ IsTerminal S u from
    this (M - K) M (Nat.le_refl _) hK (Nat.le_refl M) hM
  intro d
  induction d with
  | zero => intro h hd hKh; omega
  | succ d ih =>
    intro h hd hKh hhM hterm
    by_cases hmin : ∀ u, K < u → u < h → ¬ IsTerminal S u
    · exact ⟨h, hKh, hhM, hterm, hmin⟩
    · have hex : ∃ u, K < u ∧ u < h ∧ IsTerminal S u := by
        apply Classical.byContradiction
        intro hno
        apply hmin
        intro u hu1 hu2 hu3
        exact hno ⟨u, hu1, hu2, hu3⟩
      rcases hex with ⟨u, hu1, hu2, hu3⟩
      exact ih u (by omega) hu1 (by omega) hu3

/-- Pigeonhole on `Nat` values in `[lo, hi]`: if `f : Fin m → Nat` maps into `[lo, hi]`
and `hi + 1 - lo < m`, then two distinct indices have the same value. -/
theorem pigeonhole_range {m lo hi : Nat} (f : Fin m → Nat)
    (hbounds : ∀ i, lo ≤ f i ∧ f i ≤ hi) (hlt : hi + 1 - lo < m) :
    ∃ i j : Fin m, i.val < j.val ∧ f i = f j := by
  apply Classical.byContradiction
  intro hno
  have hinj : ∀ i j : Fin m, f i = f j → i = j := by
    intro i j hij
    by_cases h1 : i.val < j.val
    · exact absurd ⟨i, j, h1, hij⟩ hno
    · by_cases h2 : j.val < i.val
      · exact absurd ⟨j, i, h2, hij.symm⟩ hno
      · exact Fin.ext (by omega)
  let vals := (List.finRange m).map (fun i => f i - lo + 1)
  have hnodup : vals.Nodup := by
    have hfin := List.nodup_finRange m
    have : ∀ (l : List (Fin m)), l.Nodup → (l.map (fun i => f i - lo + 1)).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hl
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨b, hb, hba⟩
        have ha := hbounds a
        have hb' := hbounds b
        have heq : f b = f a := by omega
        exact hl.1 (hinj b a heq ▸ hb)
    exact this _ hfin
  have hvb : ∀ y ∈ vals, 1 ≤ y ∧ y ≤ hi + 1 - lo := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨i, _, rfl⟩
    have := hbounds i
    omega
  -- `Nodup` list in `[1, N]` has length `≤ N`.
  have hlen_le : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ y ∈ l, 1 ≤ y ∧ y ≤ N) → l.length ≤ N := by
    intro N
    induction N with
    | zero =>
      intro l _ hb
      cases l with
      | nil => exact Nat.le_refl 0
      | cons a _ => have := hb a (by simp); omega
    | succ N ih =>
      intro l hl hb
      by_cases hmem : N + 1 ∈ l
      · let l' := l.filter (fun y => decide (y ≠ N + 1))
        have hl'_len : l'.length + 1 = l.length := by
          clear ih hb
          dsimp only [l']
          induction l with
          | nil => cases hmem
          | cons a as ihs =>
            rw [List.nodup_cons] at hl
            simp only [List.mem_cons] at hmem
            simp only [List.filter_cons]
            rcases hmem with rfl | hmem
            · have hkeep : as.filter (fun y => decide (y ≠ N + 1)) = as := by
                rw [List.filter_eq_self]
                intro y hy; rw [decide_eq_true_iff]; intro heq; exact hl.1 (heq ▸ hy)
              have hdec : decide (N + 1 ≠ N + 1) = false := by simp
              rw [hdec, hkeep]; simp
            · have hne : a ≠ N + 1 := fun h => hl.1 (h ▸ hmem)
              rw [decide_eq_true hne]; simp only [↓reduceIte, List.length_cons]
              have := ihs hl.2 hmem; omega
        have hl'_le := ih l' (hl.filter _) (fun y hy => by
          rw [List.mem_filter, decide_eq_true_iff] at hy
          have := hb y hy.1; omega)
        omega
      · exact Nat.le_trans (ih l hl (fun y hy => by
          have := hb y hy; have : y ≠ N + 1 := fun h => hmem (h ▸ hy); omega)) (Nat.le_succ N)
  have hle := hlen_le (hi + 1 - lo) vals hnodup hvb
  simp only [vals, List.length_map, List.length_finRange] at hle
  omega

end Pinwheel.ThreeVisits
