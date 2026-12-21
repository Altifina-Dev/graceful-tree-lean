import Cut.ReverseLeaf
import Cut.ReverseDensity

/-!
The even grid costs one leaf per arrow. The odd grid uses triples,
all three leaves having the same parent. The two grids together
cost each donor at most eight leaves per pair of rank blocks.
-/

namespace Cut.Reverse

open ScaleHigh List

def shifts (e : ℤ) := if e = 0 then [0] else [-1,0,1]

variable {lo hi e : ℤ} {μ W : ℕ} {xs ys us vs : List Slot} {rs ts : List Link}

theorem InStrip.expanded (s : InStrip lo hi e xs) :
    xs.flatMap (spread 2 (shifts e)) = xs.flatMap Slot.expand := by
  apply flatMap_congr
  intro x hx
  have h := (s x hx).2.2
  simp only [spread,stretch,shifts,Slot.expand,pack,h]
  split <;> simp only [map_cons,map_nil,add_zero,sub_eq_add_neg]

theorem Strip.physical (s : Strip lo (4*W) e μ xs ys) (low : 0 ≤ lo) (large : 20 ≤ μ) :
    ∃ rs, Payments (xs.flatMap Slot.expand) (ys.flatMap Slot.expand)
      rs μ ((shifts e).length * budget W μ) := by
  obtain ⟨rs,h⟩ := s.reverse low large
  have p := h.spreadBy (c := 2) (by decide) (shifts e)
  rw [s.inputs.expanded,s.outputs.expanded,show (2 : ℤ)*(2*μ) = 4*μ by omega] at p
  refine ⟨_,p,?_⟩
  intro l hl
  obtain ⟨t,ht,mem⟩ := mem_flatMap.mp hl
  obtain ⟨z,_,rfl⟩ := mem_map.mp mem
  have := (s.inputs _ (h.input ht)).2.2
  have := (s.outputs _ (h.output ht)).2.2
  rw [Link.stretch_donor]
  simp only [stretch,Link.donor]
  split <;> omega

theorem Payments.append {m : ℤ} {r b : ℕ}
    (h : Payments xs ys rs m r) (g : Payments us vs ts m b) :
    Payments (xs ++ us) (ys ++ vs) (rs ++ ts) m (r+b) :=
  ⟨h.toMatching.append g.toMatching,forall_mem_append.mpr ⟨h.grid,g.grid⟩⟩

theorem separate (p : InStrip lo hi 0 xs) (q : InStrip lo hi 1 us)
    (nx : xs.Nodup) (nu : us.Nodup) : ((xs ++ us).flatMap Slot.expand).Nodup := by
  apply nodup_expand
  refine nodup_append.mpr ⟨nx,nu,?_⟩
  rintro x hx y hy rfl
  have := (p _ hx).2.2
  have := (q _ hy).2.2
  omega

theorem both (s : Strip lo (4*W) 0 μ xs ys) (t : Strip lo (4*W) 1 μ us vs)
    (low : 0 ≤ lo) (large : 20 ≤ μ) :
    ∃ rs, Payments ((xs ++ us).flatMap Slot.expand) ((ys ++ vs).flatMap Slot.expand)
      rs μ (4*budget W μ) ∧ (rs.map Link.input).Nodup ∧ (rs.map Link.output).Nodup ∧
      ∀ w, cost rs w ≤ 8*budget W μ := by
  obtain ⟨rs,h⟩ := s.physical low large
  obtain ⟨ts,g⟩ := t.physical low large
  have p := h.append g
  have eq : (shifts 0).length * budget W μ + (shifts 1).length * budget W μ =
      4*budget W μ := by rw [← Nat.add_mul]; rfl
  rw [← flatMap_append,← flatMap_append,eq] at p
  refine ⟨_,p,p.inputs.symm.nodup (separate s.inputs t.inputs s.clean t.clean),
    p.outputs.symm.nodup (separate s.outputs t.outputs s.unique t.unique),?_⟩
  intro w
  have := p.cost_le w
  omega

#print axioms both

end Cut.Reverse
