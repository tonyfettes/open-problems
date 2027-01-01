import Pinwheel.KVisits.Scale

namespace Pinwheel.KVisits

/-- A periodic reservation word. Zero is a free slot, i+1 reserves task i. -/
structure Pattern where
  first : Nat
  rest : List Nat

namespace Pattern

def period (p : Pattern) := p.rest.length + 1

def slot (p : Pattern) (t : Nat) : Nat :=
  (p.first :: p.rest)[t % p.period]'(Nat.mod_lt t (Nat.succ_pos _))

def hits (p : Pattern) (i s : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => (if p.slot s = i then 1 else 0) + p.hits i (s+1) d

private def minimum (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => min (f (n+1)) (minimum f n)

private theorem minimum_spec {f : Nat → Nat} {n b : Nat} :
    b ≤ minimum f n ↔ ∀ j ≤ n, b ≤ f j := by
  induction n with
  | zero => simp [minimum]
  | succ n ih =>
    rw [minimum, Nat.le_min, ih]
    constructor
    · rintro ⟨h, g⟩ j hj
      by_cases eq : j = n+1
      · exact eq.symm ▸ h
      · exact g j (by omega)
    · exact fun h => ⟨h _ (by omega), fun j hj => h j (by omega)⟩

def guaranteed (p : Pattern) (i d : Nat) :=
  minimum (fun s => p.hits i s d) p.rest.length

def free (p : Pattern) (d : Nat) := p.guaranteed 0 d

variable (p : Pattern)

theorem hits_add (i s a b : Nat) :
    p.hits i s (a+b) = p.hits i s a + p.hits i (s+a) b := by
  induction a generalizing s with
  | zero => simp [hits]
  | succ a ih =>
    rw [Nat.succ_add, hits, hits, ih, Nat.add_right_comm s 1 a, ← Nat.add_assoc s a 1, Nat.add_assoc, Nat.add_assoc]

private theorem phase (i d s t : Nat) (eq : s % p.period = t % p.period) :
    p.hits i s d = p.hits i t d := by
  induction d generalizing s t with
  | zero => rfl
  | succ d ih =>
    have h : p.slot s = p.slot t := by unfold slot; simp only [eq]; rfl
    rw [hits, hits, h, ih (s+1) (t+1) (by rw [Nat.add_mod s, Nat.add_mod t, eq])]

theorem lower (i d s : Nat) : p.guaranteed i d ≤ p.hits i s d := by
  rw [p.phase i d s (s % p.period) (Nat.mod_mod _ _).symm]
  exact minimum_spec.mp (Nat.le_refl (p.guaranteed i d)) _
    (Nat.le_of_lt_succ (Nat.mod_lt s (Nat.succ_pos _)))

theorem free_add (a b : Nat) : p.free a + p.free b ≤ p.free (a+b) := by
  apply minimum_spec.mpr
  intro s _
  rw [hits_add]
  exact Nat.add_le_add (p.lower 0 a s) (p.lower 0 b (s+a))

theorem free_mono {a b : Nat} (h : a ≤ b) : p.free a ≤ p.free b := by
  have := p.free_add a (b-a)
  rw [Nat.add_sub_of_le h] at this
  omega

/-- Checking one period and one consecutive block of widths suffices. -/
theorem all_widths {lo a b : Nat}
    (per : p.period * b ≤ p.free p.period * a)
    (base : ∀ j : Fin p.period, (lo+j.val) * b ≤ p.free (lo+j.val) * a)
    (d : Nat) (h : lo ≤ d) : d * b ≤ p.free d * a := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hsmall : d < lo + p.period
    · have t := base ⟨d-lo, by omega⟩
      simpa only [Nat.add_sub_of_le h] using t
    · have hp : 0 < p.period := Nat.succ_pos _
      have h' := Nat.add_le_add (ih (d-p.period) (by omega) (by omega)) per
      have step := Nat.mul_le_mul_right a (p.free_add (d-p.period) p.period)
      rw [Nat.add_mul, Nat.sub_add_cancel (by omega)] at step
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)] at h'
      exact Nat.le_trans h' step

/-- Locate a prescribed occurrence, with its rank counted from day zero. -/
theorem locate (i s d r : Nat) (hr : r < p.hits i s d) :
    ∃ t, s ≤ t ∧ t < s+d ∧ p.slot t = i ∧
      p.hits i 0 t = p.hits i 0 s + r := by
  induction d generalizing s r with
  | zero => simp [hits] at hr
  | succ d ih =>
    rw [hits] at hr
    have eq := p.hits_add i 0 s 1
    rw [Nat.zero_add, show p.hits i s 1 = (if p.slot s = i then 1 else 0) from rfl] at eq
    by_cases hit : p.slot s = i
    · simp only [hit, ↓reduceIte] at hr eq
      cases r with
      | zero => exact ⟨s, by omega, by omega, hit, rfl⟩
      | succ r =>
        obtain ⟨t, l, u, v, w⟩ := ih (s+1) r (by omega)
        exact ⟨t, by omega, by omega, v, by omega⟩
    · simp only [hit, ↓reduceIte] at hr eq
      obtain ⟨t, l, u, v, w⟩ := ih (s+1) r (by omega)
      exact ⟨t, by omega, by omega, v, by omega⟩

/-- Lift a schedule in free-slot time to actual calendar days. -/
theorem lift {xs ys : List Nat}
    (core : ∀ i : Fin xs.length, 0 < p.guaranteed (i.val+1) xs[i])
    (tail : PerpetualFeasible (ys.map p.free)) :
    PerpetualFeasible (xs ++ ys) := by
  obtain ⟨Y⟩ := tail
  let embed (j : Fin (ys.map p.free).length) : Fin (xs ++ ys).length :=
    ⟨xs.length + j.val, by have := j.isLt; simp at this ⊢; omega⟩
  let cal : Calendar (xs ++ ys).length := fun t =>
    if p.slot t = 0 then (Y.cal (p.hits 0 0 t)).map embed
    else if h : p.slot t - 1 < (xs ++ ys).length then some ⟨_, h⟩ else none
  refine ⟨⟨cal, ?_⟩⟩
  intro i s
  change ∃ t, s ≤ t ∧ t < s + (xs ++ ys)[i.val] ∧ cal t = some i
  by_cases hi : i.val < xs.length
  · rw [List.getElem_append_left hi]
    obtain ⟨t,l,u,h,_⟩ := p.locate (i.val+1) s xs[i.val] 0
      (Nat.lt_of_lt_of_le (core ⟨i.val, hi⟩) (p.lower _ _ _))
    refine ⟨t,l,u,?_⟩
    simp [cal, h]; omega
  · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
    let j : Fin (ys.map p.free).length :=
      ⟨i.val - xs.length, by have := i.isLt; simp at this ⊢; omega⟩
    obtain ⟨v, l, u, eq⟩ := Y.window j (p.hits 0 0 s)
    change v < p.hits 0 0 s + (ys.map p.free)[j.val] at u
    rw [List.getElem_map] at u
    have low : p.free ys[j.val] ≤ p.hits 0 s ys[j.val] := p.lower _ _ _
    obtain ⟨t,lt,ut,hit,rank⟩ := p.locate 0 s ys[j.val] (v - p.hits 0 0 s) (by omega)
    have e : embed j = i := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
    rw [Nat.add_sub_of_le l] at rank
    exact ⟨t, lt, ut, by simp [cal, hit, rank, eq, e]⟩

end Pattern
end Pinwheel.KVisits
