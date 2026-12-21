import Cut.SlotRanges
import Cut.SliceBatch

/-! Compare a prescribed label and its possible new edge against all
labels and edges of the closed forest preceding the slot assignment. -/

namespace Cut.Slice
open G57 ScaleHigh Finset
open scoped Classical

variable {V : Type*} {R : Rooting V} {w x : V} {A H : Finset V} {χ : V → Bool}
    {S : ℤ} {f : V → Slot} {r z : Slot}

private theorem fixed.no_other (a : Large S) (h : fixed S r) (m : Narrow S r) :
    False := by
  have pos := h.positive a
  have b := h.tiny a
  have q := m.1.2
  have := a.big
  unfold Tiny at b
  unfold T at q b
  omega

private theorem fixed.no_main (a : Large S) (h : fixed S r)
    (m : Prior S r ∨ Extra S true r) : False := by
  have := a.big
  rcases m with i | i
  · exact h.no_prior a i rfl (by rw [sub_self,abs_zero]; omega) rfl
  have b := h.tiny a
  have q := i.2.2
  simp only [↓reduceIte] at q
  unfold Tiny at b
  unfold T at q b
  omega

private theorem fixed.no_cost (a : Large S) (h : fixed S r) (n : Narrow S z)
    {q y : Slot} (m : Prior S q ∨ Extra S true q) (e : Narrow S y) :
    cost r z ≠ cost q y := by
  rcases m with i | i
  · intro j
    obtain ⟨s,b,c⟩ := (h.tiny a).collision a (i.tiny a) n e j
    exact h.no_prior a i s b c
  exact h.no_extra a i n.1 e.1

namespace Placed
variable (p : Placed S R w x A χ false H f) (d : Path R w x χ)
include p d

theorem earlier {v : V} (hv : v ∈ H) (h : χ v = χ R.root) :
    Prior S (f v) ∨ Extra S true (f v) := by
  by_cases root : v = R.root
  · exact .inl (.inl (by rw [root,p.start.2]))
  by_cases last : v = x
  · exact .inl (.inr (.inl (by rw [last,p.endpt.2])))
  have notw : v ≠ w := by
    rintro rfl
    have := d.proper _ d.apart.1
    rw [d.first,h] at this
    cases e : χ R.root <;> simp [e] at this
  rcases p.zone _ hv root notw last with i | ⟨_,i⟩
  · rw [show main R χ v = true by simp [main,h]] at i
    exact .inr i
  · exact .inl (.inr (.inr (i.resolve_right (by simp))))

theorem fixed_fresh (a : Large S) (h : fixed S r) : r ∉ H.image f := by
  intro hit
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hit
  by_cases e : χ v = χ R.root
  · exact h.no_main a (p.earlier d hv e)
  exact h.no_other a (p.other d.color hv e)

theorem fixed_length (a : Large S) (h : fixed S r) (n : Narrow S z) :
    cost r z ∉ (arcs R H).image (edgeCost R f) := by
  intro hit
  obtain ⟨v,hv,e⟩ := mem_image.mp hit
  obtain ⟨m,ne,b⟩ := mem_arcs.mp hv
  have dif := different d.proper (R.adj_parent ne)
  unfold edgeCost at e
  by_cases i : χ v = χ R.root
  · have j : χ (R.parent v) ≠ χ R.root := fun g => dif (i.trans g.symm)
    exact h.no_cost a n (p.earlier d m i) (p.other d.color b j) e.symm
  have same : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
  rw [cost_comm] at e
  exact h.no_cost a n (p.earlier d b (same _ _ _ dif i)) (p.other d.color m i) e.symm

#print axioms fixed_fresh
#print axioms fixed_length

end Placed
end Cut.Slice
