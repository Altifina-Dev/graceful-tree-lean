import Cut.SlicePath
import Cut.BoundaryClosed

/-!
Numerical ranges of the closed forest. A long edge has a low
endpoint in the root color class, so its high endpoint is either
the end of the path or in the narrow window.
-/

namespace Cut.Slice
open G57 ScaleHigh

variable {V : Type*} {R : Rooting V} {w x : V} {A H : Finset V} {χ : V → Bool}
  {S : ℤ} {final : Bool} {f : V → Slot} {v u : V}

theorem Placed.outer_even (p : Placed S R w x A χ final H f) (a : Large S)
    (hv : v ∈ H) : Outer S (f v) ∧ (f v).depth%2 = 0 := by
  by_cases r : v = R.root
  · rw [r,p.start.2]
    exact ⟨.inl (by simp [ScaleHigh.path]),rfl⟩
  by_cases y : v = w
  · rw [y,p.top.2]
    exact ⟨.inl (by simp [ScaleHigh.path]),rfl⟩
  by_cases z : v = x
  · rw [z,p.endpt.2]
    exact ⟨.inl (by simp [ScaleHigh.path]),rfl⟩
  rcases p.zone _ hv r y z with extra|⟨_,⟨d,h,i,e⟩|⟨_,s|⟨j,h,e⟩⟩⟩
  · exact ⟨extra.outer,by have := extra.2.1; omega⟩
  · rw [e]
    exact ⟨.inr (.inr (.inl (Heavy.slot_band a h i))),reference_even ..⟩
  · exact ⟨.inr (.inl s),(s.ok a).even⟩
  · rw [e]
    exact ⟨.inr (.inr (.inl (a.donor _ h))),reference_even ..⟩

private theorem low_depth {z : Slot} (a : Large S) (h : Outer S z) (low : z.high = false) :
    1000*z.depth ≤ 310*T S := by
  rcases h with path'|s|b|⟨e,_⟩
  · have := a.big
    simp only [ScaleHigh.path,zero,List.mem_cons,List.not_mem_nil,or_false] at path'
    rcases path' with rfl|rfl|rfl <;> simp [T] <;> omega
  · exact (s.ok a).low low
  · have := a.big
    unfold Band at b
    unfold T
    omega
  · simp [e] at low

private theorem long_range (p : Placed S R w x A χ final H f) (z : Path R w x χ)
    (a : Large S) (hv : v ∈ H) (hu : u ∈ H) (adj : R.graph.Adj v u)
    (low : (f v).high = false) : (f v).depth+(f u).depth ≤ 3*T S := by
  have main : χ v = χ R.root := by
    by_contra e
    have := (p.other z.color hv e).1.1
    simp [low] at this
  have near := (p.other z.color hu (fun e => different z.proper adj (main.trans e.symm))).1.2
  have bound := low_depth a (p.outer_even a hv).1 low
  have := a.big
  unfold T at *
  omega

def InRange (S : ℤ) (y : Slot) : Prop :=
  y.depth%2 = 0 ∧ 0 ≤ y.depth ∧ y.depth ≤ (if y.high then 3*T S else 2*ScaleHigh.R S)

theorem Placed.cost_range (p : Placed S R w x A χ final H f)
    (z : Path R w x χ) (a : Large S) (hv : v ∈ arcs R H) :
    InRange S (edgeCost R f v) := by
  obtain ⟨m,ne,n⟩ := mem_arcs.mp hv
  obtain ⟨b,e⟩ := p.outer_even a m
  obtain ⟨c,g⟩ := p.outer_even a n
  have := b.fit a
  have := c.fit a
  have adj := R.adj_parent ne
  simp only [InRange,edgeCost,cost]
  split
  · simp only [abs_eq_max_neg,Bool.false_eq_true,↓reduceIte]
    omega
  · simp only [↓reduceIte]
    cases lo : (f v).high
    · have := long_range p z a m n adj lo
      omega
    · have low : (f (R.parent v)).high = false := by
        cases y : (f (R.parent v)).high
        · rfl
        · grind
      have := long_range p z a n m adj.symm low
      omega

theorem root_zero (R : Rooting V) (f : V → Slot) :
    edgeCost R f R.root = zero := by
  simp [edgeCost,R.fixed,cost,zero]

theorem Placed.no_zero (p : Placed S R w x A χ final H f) (hv : v ∈ arcs R H) :
    edgeCost R f v ≠ zero := by
  obtain ⟨m,ne,n⟩ := mem_arcs.mp hv
  intro hit
  simp only [edgeCost,cost,zero] at hit
  split at hit
  · rename_i side
    have dep := congrArg Slot.depth hit
    simp only [abs_eq_zero,sub_eq_zero] at dep
    have eq : f v = f (R.parent v) := by
      generalize f v = s at *
      generalize f (R.parent v) = t at *
      cases s
      cases t
      simp only [Slot.mk.injEq] at *
      exact ⟨side,dep⟩
    exact (R.adj_parent ne).ne (p.labels m n eq)
  · simp at hit

#print axioms Placed.cost_range
#print axioms Placed.no_zero

end Cut.Slice
