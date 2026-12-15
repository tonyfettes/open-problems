/-
Copyright (c) 2026. All rights reserved.
Core definitions for finite and perpetual pinwheel scheduling.
-/

namespace Pinwheel

/-- Every deadline in an instance is a positive integer. -/
def AllPos (ds : List Nat) : Prop :=
  ∀ d ∈ ds, 0 < d

/-- Deadlines are listed in nondecreasing order. -/
def Sorted (ds : List Nat) : Prop :=
  ds.Pairwise (· ≤ ·)

/-- The sharp four-task boundary `b_k = 2k - (k mod 2)`. -/
def boundary (k : Nat) : Nat :=
  2 * k - k % 2

theorem allPos_nil : AllPos [] := by
  intro d hd
  cases hd

theorem allPos_cons {d : Nat} {ds : List Nat} :
    AllPos (d :: ds) ↔ 0 < d ∧ AllPos ds := by
  constructor
  · intro h
    exact ⟨h d (by simp), fun x hx => h x (by simp [hx])⟩
  · rintro ⟨hd, hds⟩ x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hd
    · exact hds x hx

theorem allPos_append {ds₁ ds₂ : List Nat} :
    AllPos (ds₁ ++ ds₂) ↔ AllPos ds₁ ∧ AllPos ds₂ := by
  constructor
  · intro h
    exact ⟨fun d hd => h d (List.mem_append_left _ hd),
           fun d hd => h d (List.mem_append_right _ hd)⟩
  · rintro ⟨h₁, h₂⟩ d hd
    rcases List.mem_append.mp hd with h | h
    · exact h₁ d h
    · exact h₂ d h

theorem allPos_perm {ds₁ ds₂ : List Nat} (hp : ds₁.Perm ds₂) :
    AllPos ds₁ ↔ AllPos ds₂ := by
  constructor <;> intro h d hd
  · exact h d (hp.mem_iff.mpr hd)
  · exact h d (hp.mem_iff.mp hd)

theorem allPos_getElem {ds : List Nat} (h : AllPos ds) (i : Fin ds.length) :
    0 < ds[i] :=
  h ds[i] (List.getElem_mem i.isLt)

theorem boundary_even (m : Nat) : boundary (2 * m) = 4 * m := by
  unfold boundary
  omega

theorem boundary_odd (m : Nat) : boundary (2 * m + 1) = 4 * m + 1 := by
  unfold boundary
  omega

theorem boundary_pos {k : Nat} (hk : 0 < k) : 0 < boundary k := by
  unfold boundary
  omega

theorem boundary_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) : boundary k₁ ≤ boundary k₂ := by
  unfold boundary
  omega

end Pinwheel
