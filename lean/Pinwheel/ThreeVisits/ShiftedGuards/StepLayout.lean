import Pinwheel.ThreeVisits.ShiftedGuards.CrossingsPos
import Pinwheel.ThreeVisits.ShiftedGuards.OrdSteps

namespace Pinwheel.ThreeVisits.ShiftedGuards

open Pinwheel.ThreeVisits.OuterPressure
open Pinwheel.ThreeVisits.MixedPaths

/-!
# Frozen interface between step/guard layout (`Steps.lean`) and calendar assembly (`Common.lean`, `Tail.lean`)

`StepLayout I` captures the row-1/2/3 step columns, noncrossing prefix `Z`, guard firsts,
initial/final keys, pair steps/keys, noncrossing long firsts, and key-rank bounds
(`shifted_guards.md`, Sections 7–8), allowing `Steps.lean`, `Common.lean`, and `Tail.lean`
to be proved in parallel.
-/

/-- The `H` crossing columns `[crossX 1, ..., crossX H]`. -/
def ReducedInput.crossCols (I : ReducedInput) : List Nat :=
  (List.range I.H).map (fun j => I.crossX (j + 1))

theorem ReducedInput.crossCols_length (I : ReducedInput) : I.crossCols.length = I.H := by
  simp [crossCols]

theorem ReducedInput.crossCols_pairwise_lt (I : ReducedInput) : I.crossCols.Pairwise (· < ·) := by
  unfold crossCols
  rw [List.pairwise_map]
  have hr : (List.range I.H).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    exact hij
  exact hr.imp (fun h => I.crossX_strict_mono (by omega))

theorem ReducedInput.crossCols_nodup (I : ReducedInput) : I.crossCols.Nodup :=
  pairwise_lt_nodup I.crossCols_pairwise_lt

theorem ReducedInput.mem_crossCols_iff (I : ReducedInput) (x : Nat) :
    x ∈ I.crossCols ↔ ∃ j : Fin I.H, x = I.crossX (j.val + 1) := by
  unfold crossCols
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩

/-- Complete row-1/2/3 step and guard layout for `ReducedInput` (`a < 2t`). -/
structure StepLayout (I : ReducedInput) where
  /-- The `P` step columns (one per pair). -/
  stepCols : List Nat
  /-- First `G + g` columns outside `crossCols ++ stepCols`. -/
  Z : List Nat
  /-- Row-2 offset of guard `k : Fin G` (day `D + guardFirst k`). -/
  guardFirst : Fin I.G → Nat
  /-- Initial row-3 key of guard `k : Fin G` (in `Z`). -/
  guardInitKey : Fin I.G → Nat
  /-- Final row-3 offset of guard `k : Fin G` (day `2D + guardFinalKey k`). -/
  guardFinalKey : Fin I.G → Nat
  /-- Step column `p` of pair `i : Fin P` (row-1 for first member, row-2 for second member). -/
  pairStep : Fin I.P → Nat
  /-- Inherited key `y` of pair `i : Fin P` (row-3 for first member, tail key for second member). -/
  pairKey : Fin I.P → Nat
  /-- Row-3 offset of noncrossing long task `i : Fin g` (in `Z`). -/
  longFirst : Fin I.g → Nat

  -- Step column properties
  stepCols_eq : stepCols = (List.finRange I.P).map pairStep
  stepCols_nodup : stepCols.Nodup
  stepCols_bounds : ∀ x ∈ stepCols, 1 ≤ x ∧ x ≤ I.D
  stepCols_disj_cross : ∀ x ∈ stepCols, x ∉ I.crossCols
  stepCols_gt_3wg : ∀ x ∈ stepCols, 3 * I.w + I.g < x

  -- `Z` properties
  Z_eq : Z = (freeRange I.D (I.crossCols ++ stepCols)).take (I.G + I.g)
  Z_length : Z.length = I.G + I.g
  Z_le_R : ∀ x ∈ Z, x ≤ I.R

  -- Row-2 guard firsts & row-3 guard wait
  guardFirst_inj : ∀ k₁ k₂, guardFirst k₁ = guardFirst k₂ → k₁ = k₂
  guardFirst_mem_Z : ∀ k, guardFirst k ∈ Z
  guardFirst_valid : ∀ k : Fin I.G, 1 ≤ guardFirst k ∧ I.D + guardFirst k ≤ I.dAt k.val
  guardRow3_valid : ∀ k : Fin I.G, guardFinalKey k ≤ guardFirst k + I.sAt k.val

  -- Row-3 partition of `Z` and key bijection
  guardInitKey_inj : ∀ k₁ k₂, guardInitKey k₁ = guardInitKey k₂ → k₁ = k₂
  longFirst_inj : ∀ i₁ i₂, longFirst i₁ = longFirst i₂ → i₁ = i₂
  guardInitKey_mem_Z : ∀ k, guardInitKey k ∈ Z
  longFirst_mem_Z : ∀ i, longFirst i ∈ Z
  guardInitKey_disj_longFirst : ∀ k i, guardInitKey k ≠ longFirst i
  finalKeys_perm :
    ((List.finRange I.G).map guardFinalKey ++ (List.finRange I.P).map pairKey).Perm
    ((List.finRange I.G).map guardInitKey ++ stepCols)

  -- Pair eq. (11) and noncrossing long first-wait
  pair_eq11 : ∀ i : Fin I.P,
    pairKey i + I.pairA i.val ≤ pairStep i ∧ pairStep i + I.pairB i.val ≤ I.D
  longFirst_valid : ∀ i : Fin I.g,
    2 * I.D + longFirst i ≤ I.dAt (I.A + i.val)

  -- Key-rank bounds for tail assignment
  urgent_finalKey : ∀ k : Fin I.G, k.val < I.u → guardFinalKey k = k.val + 1
  guard_tail_bound : ∀ k : Fin I.G, I.u ≤ k.val →
    I.q + I.H +
      OuterPressure.countLe
        ((List.finRange I.G).map guardFinalKey ++ (List.finRange I.P).map pairKey)
        (guardFinalKey k) ≤
    I.sAt k.val + guardFinalKey k
  pair_tail_bound : ∀ i : Fin I.P,
    I.q + I.H +
      OuterPressure.countLe
        ((List.finRange I.G).map guardFinalKey ++ (List.finRange I.P).map pairKey)
        (pairKey i) + I.pairB i.val ≤
    pairStep i

namespace StepLayout

/-- Combined list of all `m = G + P` final keys (guard final keys ++ pair inherited keys). -/
def allKeys {I : ReducedInput} (S : StepLayout I) : List Nat :=
  (List.finRange I.G).map S.guardFinalKey ++ (List.finRange I.P).map S.pairKey

/-- Combined list of all `G` row-2 guard firsts. -/
def guardFirstList {I : ReducedInput} (S : StepLayout I) : List Nat :=
  (List.finRange I.G).map S.guardFirst

/-- Columns outside `stepCols` in `{1..D}` (the non-step columns `x_j`). -/
def nonStep {I : ReducedInput} (S : StepLayout I) : List Nat :=
  freeRange I.D S.stepCols

/-- Complementary columns in `{1..D}` outside `Z ++ crossCols ++ stepCols`. -/
def compCols {I : ReducedInput} (S : StepLayout I) : List Nat :=
  freeRange I.D (S.Z ++ I.crossCols ++ S.stepCols)

/-- The `g` positions of `Z` not used as row-2 guard firsts. -/
def unassignedZ {I : ReducedInput} (S : StepLayout I) : List Nat :=
  S.Z.filter (fun x => !S.guardFirstList.contains x)

theorem Z_pairwise_lt {I : ReducedInput} (S : StepLayout I) : S.Z.Pairwise (· < ·) := by
  rw [S.Z_eq]
  exact (freeRange_pairwise_lt I.D (I.crossCols ++ S.stepCols)).take

theorem Z_nodup {I : ReducedInput} (S : StepLayout I) : S.Z.Nodup :=
  pairwise_lt_nodup S.Z_pairwise_lt

theorem Z_mem_freeRange {I : ReducedInput} (S : StepLayout I) {x : Nat} (hx : x ∈ S.Z) :
    x ∈ freeRange I.D (I.crossCols ++ S.stepCols) := by
  rw [S.Z_eq] at hx
  exact List.mem_of_mem_take hx

theorem Z_bounds {I : ReducedInput} (S : StepLayout I) {x : Nat} (hx : x ∈ S.Z) :
    1 ≤ x ∧ x ≤ I.D := by
  have h := (freeRange_mem_iff I.D (I.crossCols ++ S.stepCols) x).mp (S.Z_mem_freeRange hx)
  exact ⟨h.1, h.2.1⟩

theorem Z_disj_cross {I : ReducedInput} (S : StepLayout I) {x : Nat} (hx : x ∈ S.Z) :
    x ∉ I.crossCols := by
  have h := (freeRange_mem_iff I.D (I.crossCols ++ S.stepCols) x).mp (S.Z_mem_freeRange hx)
  exact fun hc => h.2.2 (List.mem_append_left _ hc)

theorem Z_disj_step {I : ReducedInput} (S : StepLayout I) {x : Nat} (hx : x ∈ S.Z) :
    x ∉ S.stepCols := by
  have h := (freeRange_mem_iff I.D (I.crossCols ++ S.stepCols) x).mp (S.Z_mem_freeRange hx)
  exact fun hs => h.2.2 (List.mem_append_right _ hs)

end StepLayout

end Pinwheel.ThreeVisits.ShiftedGuards
