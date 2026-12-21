import Cut.ReverseMatching

/-!
One exterior grid in half units. Rank errors are allowed at every
cutoff. In an interval of μ/4 consecutive depths we ask only for
one free entry per depth on average.
-/

namespace Cut.Reverse

open ScaleHigh List

def InStrip (lo hi e : ℤ) (xs : List Slot) : Prop :=
  ∀ x ∈ xs, lo < x.depth ∧ x.depth < hi ∧ x.depth % 2 = e

def Dense (lo hi : ℤ) (μ : ℕ) (xs : List Slot) : Prop :=
  ∀ t : ℤ, lo < t → t + 2*(↑(μ/4) : ℤ) < hi →
    rank xs t + μ/4 ≤ rank xs (t + 2*(↑(μ/4) : ℤ))

structure Strip (lo hi e : ℤ) (μ : ℕ) (xs ys : List Slot) : Prop where
  inputs : InStrip lo hi e xs
  outputs : InStrip lo hi e ys
  clean : xs.Nodup
  unique : ys.Nodup
  equal : xs.length = ys.length
  close : ∀ t, rank xs t ≤ rank ys t + μ/100 ∧ rank ys t ≤ rank xs t + μ/100
  left : Dense lo hi μ xs
  right : Dense lo hi μ ys

variable {xs ys : List Slot} {lo hi e : ℤ} {μ W : ℕ}

theorem strip_gap (a : InStrip lo hi e xs) (b : InStrip lo hi e ys)
    (close : ∀ t, rank xs t ≤ rank ys t + μ/100) (dense : Dense lo hi μ ys) :
    Gap xs ys (μ/10) (2*μ) := by
  intro x hx y hy d
  have := a _ hx
  have := b _ hy
  have := dense x.depth (by omega) (by omega)
  have := rank_mono (m := x.depth + 2*(↑(μ/4) : ℤ)) (t := y.depth-1) (by omega) ys
  have := close x.depth
  omega

private def signed (x : Slot) := if x.high then x.depth else -x.depth

theorem strip_size (low : 0 ≤ lo) (a : InStrip lo (4*W) e xs) (nx : xs.Nodup) :
    xs.length ≤ 8*W := by
  have nd : (xs.map signed).Nodup := by
    apply nx.map_on
    rintro ⟨s,i⟩ h₁ ⟨t,j⟩ h₂ h
    have u := a _ h₁
    have v := a _ h₂
    cases s <;> cases t <;> simp [signed] at h u v ⊢ <;> omega
  have sub : xs.map signed ⊆ (Finset.Icc (1-4*(W : ℤ)) (4*W)).toList := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
    have := a _ hx
    rw [Finset.mem_toList,Finset.mem_Icc]
    unfold signed
    split <;> omega
  have := (subperm_of_subset nd sub).length_le
  rw [length_map,Finset.length_toList,Int.card_Icc] at this
  omega

/-- An upper bound for the number of blocks when both sides
end below half-unit depth 4W. -/
def budget (W μ : ℕ) := 8*W / (μ/10) + 1

theorem budget_bound (large : 20 ≤ μ) : budget W μ * μ ≤ 160*W + μ := by
  have le : μ ≤ 20 * (μ/10) := by omega
  have e := Nat.mul_le_mul_left (8*W / (μ/10)) le
  rw [Nat.mul_left_comm] at e
  have := Nat.div_mul_le_self (8*W) (μ/10)
  rw [budget,Nat.succ_mul]
  omega

theorem Strip.reverse (s : Strip lo (4*W) e μ xs ys) (low : 0 ≤ lo) (large : 20 ≤ μ) :
    ∃ rs, Matching xs ys rs (2*μ) (budget W μ) := by
  apply blocks (b := μ/10) s.clean s.equal
  · exact strip_gap s.inputs s.outputs (fun t => (s.close t).1) s.right
  · exact strip_gap s.outputs s.inputs (fun t => (s.close t).2) s.left
  exact (strip_size low s.inputs s.clean).trans
    (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)).le

#print axioms Strip.reverse
#print axioms budget_bound

end Cut.Reverse
