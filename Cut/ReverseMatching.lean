import Cut.ReverseRanks

/-!
Partition both ranked lists into the same blocks. A certificate
records the two permutations and the cost per donor on each side.
-/

namespace Cut.Reverse

open ScaleHigh List

structure Matching (xs ys : List Slot) (rs : List Link) (m : ℤ) (r : ℕ) : Prop where
  inputs : (rs.map Link.input).Perm xs
  outputs : (rs.map Link.output).Perm ys
  range : ∀ l ∈ rs, -m ≤ l.donor.depth ∧ l.donor.depth ≤ m
  bound : ∀ w s, sideCost rs w s ≤ r

variable {xs ys us vs : List Slot} {m : ℤ} {b r : ℕ} {rs : List Link} {l : Link}

theorem Matching.input (h : Matching xs ys rs m r) (hl : l ∈ rs) : l.input ∈ xs :=
  h.inputs.subset (mem_map_of_mem hl)

theorem Matching.output (h : Matching xs ys rs m r) (hl : l ∈ rs) : l.output ∈ ys :=
  h.outputs.subset (mem_map_of_mem hl)

theorem Matching.cost_le (h : Matching xs ys rs m r) (w : Slot) : cost rs w ≤ 2*r := by
  rw [cost_split]
  have := h.bound w true
  have := h.bound w false
  omega

theorem Matching.perm (h : Matching xs ys rs m r) (i : xs.Perm us) (j : ys.Perm vs) :
    Matching us vs rs m r := ⟨h.inputs.trans i,h.outputs.trans j,h.range,h.bound⟩

private theorem ranked (nx : xs.Nodup) (sx : Ascending xs) (sy : Ascending ys)
    (len : xs.length = ys.length) (gap : Gap xs ys b m) (gap' : Gap ys xs b m)
    (fit : xs.length ≤ r*b) : ∃ rs, Matching xs ys rs m r := by
  induction r generalizing xs ys with
  | zero =>
    have ex : xs = [] := eq_nil_of_length_eq_zero (by simpa using fit)
    have ey : ys = [] := eq_nil_of_length_eq_zero (by rw [← len,ex]; rfl)
    rw [ex,ey]
    exact ⟨[],Perm.refl [],Perm.refl [],by simp,by simp [sideCost]⟩
  | succ r ih =>
    rw [Nat.succ_mul] at fit
    obtain ⟨a,px,py,ord⟩ := block (xs := xs.take b) (ys := ys.take b)
      nx.take sx.take sy.take (by simp [len])
    obtain ⟨c,h⟩ := ih nx.drop sx.drop sy.drop (by simp [len])
      (gap.next sx) (gap'.next sy) (by rw [length_drop]; omega)
    refine ⟨a ++ c,?_,?_,?_,?_⟩
    · rw [map_append,px]
      exact (h.inputs.append_left _).trans (Perm.of_eq (take_append_drop ..))
    · rw [map_append,py]
      exact ((reverse_perm _).append h.outputs).trans (Perm.of_eq (take_append_drop ..))
    · intro l hl
      rcases mem_append.mp hl with ha | hc
      · have hx : l.input ∈ xs.take b := by rw [← px]; exact mem_map_of_mem ha
        have hy : l.output ∈ ys.take b :=
          (reverse_perm _).subset (py ▸ (show l.output ∈ a.map Link.output from mem_map_of_mem ha))
        have := gap.close sy hx hy
        have := gap'.close sx hy hx
        simp only [Link.donor]
        split <;> omega
      exact h.range l hc
    · intro w s
      have := ord.bound w s
      have := h.bound w s
      simp only [sideCost,filter_append,length_append] at *
      omega

theorem blocks (nx : xs.Nodup) (len : xs.length = ys.length)
    (gap : Gap xs ys b m) (gap' : Gap ys xs b m)
    (fit : xs.length ≤ r*b) : ∃ rs, Matching xs ys rs m r := by
  obtain ⟨us,i,sx⟩ := order_exists xs
  obtain ⟨vs,j,sy⟩ := order_exists ys
  obtain ⟨rs,h⟩ := ranked (i.symm.nodup nx) sx sy
    (by rw [i.length_eq,j.length_eq,len]) (gap.perm i j) (gap'.perm j i)
    (r := r) (by rw [i.length_eq]; exact fit)
  exact ⟨rs,h.perm i j⟩

/-- A single short interval, possibly with arbitrary holes. -/
theorem interval {z : ℤ} (nx : xs.Nodup) (len : xs.length = ys.length)
    (hx : ∀ x ∈ xs, z ≤ x.depth ∧ x.depth ≤ z+m)
    (hy : ∀ y ∈ ys, z ≤ y.depth ∧ y.depth ≤ z+m) :
    ∃ rs, Matching xs ys rs m 1 := by
  apply blocks (b := xs.length) nx len _ _ (by simp)
  · intro x ex y ey lt
    have := hx x ex
    have := hy y ey
    omega
  · intro y ey x ex lt
    have := hx x ex
    have := hy y ey
    omega

#print axioms blocks
#print axioms interval

end Cut.Reverse
