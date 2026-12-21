import Cut.DoubleMiddle
import Cut.DoubleAdjacent

/-!
The bare alternative has only the middle vertex and leaves at the
two parents. Every other eligible parent would have had a neighbor
away from the two ends.
-/

namespace Cut.Double

open G57 Finset List

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {a : V → Prop}
    {x y z e w u₀ v : V} {D P t : ℕ} {f : V → ℕ}

variable {A : Rooting V} {r : V → V} {g : V → ℕ}

namespace Middle

variable (h : Middle R a u₀ v w)
include h

theorem bare (eligible : Eligible R a u₀ v)
    (hu : ¬Branch R u₀ w) (hv : ¬Branch R v w) : Bare R a u₀ v := by
  obtain ⟨A,root,graph⟩ := Rooting.exists_graph R.isTree v
  have far (x : V) (xu : x ≠ u₀) (xv : x ≠ v) (xw : x ≠ w) :
      R.graph.Adj u₀ x ∨ R.graph.Adj v x := by
    induction x using WellFounded.induction (measure A.depth).wf with
    | h x ih =>
      have nx : x ≠ A.root := fun g => xv (g.trans root)
      have edge := A.adj_parent nx
      rw [graph] at edge
      by_cases up : A.parent x = u₀
      · exact .inl (up ▸ edge.symm)
      by_cases vp : A.parent x = v
      · exact .inr (vp ▸ edge.symm)
      have wp : A.parent x ≠ w := by
        intro eq
        rw [eq] at edge
        exact xv ((h.only _ edge.symm).resolve_left xu)
      rcases ih (A.parent x) (A.fall x nx) up vp wp with e|e
      · exact (hu ⟨_,x,e,wp,edge.symm,xu⟩).elim
      · exact (hv ⟨_,x,e,wp,edge.symm,xv⟩).elim
  have unique (x : V) (xu : x ≠ u₀) (xv : x ≠ v) (xw : x ≠ w)
      (z t : V) (xz : R.graph.Adj x z) (xt : R.graph.Adj x t) : z = t := by
    rcases far x xu xv xw with e|e
    · have eq (s : V) (hs : R.graph.Adj x s) : s = u₀ := by
        by_contra hn
        exact hu ⟨x,s,e,xw,hs,hn⟩
      exact (eq z xz).trans (eq t xt).symm
    · have eq (s : V) (hs : R.graph.Adj x s) : s = v := by
        by_contra hn
        exact hv ⟨x,s,e,xw,hs,hn⟩
      exact (eq z xz).trans (eq t xt).symm
  refine ⟨w,h.left,h.right,fun x xu xv xw => ⟨far x xu xv xw,unique x xu xv xw⟩,?_⟩
  intro x hx
  by_contra! e
  have xw : x ≠ w := fun eq => h.inactive (eq ▸ hx)
  obtain ⟨s,xs,su,sv⟩ := eligible _ hx e.1 e.2
  rcases far x e.1 e.2 xw with u|v
  · exact hu ⟨_,_,u,xw,xs,su⟩
  · exact hv ⟨_,_,v,xw,xs,sv⟩

end Middle

theorem core (one : Root.Principle.{u}) (R : Rooting V) (a : V → Prop)
    {x y : V} (ne : x ≠ y) (eligible : Eligible R a x y) (size : Root.Λ*Fintype.card V ≤ D)
    (large : 4*D < P) : Bare R a x y ∨ Restored R a x y D P ∨ Restored R a y x D P := by
  by_cases adj : R.graph.Adj x y
  · exact .inr (.inl (adjacent one size large adj))
  rcases select one size large ne eligible adj with good|⟨w,h⟩
  · exact .inr (.inl good)
  by_cases ux : Branch R x w
  · exact .inr (.inl (h.side one size large ux))
  by_cases vy : Branch R y w
  · exact .inr (.inr (h.symm.side one size large vy))
  exact .inl (h.bare eligible ux vy)

#check core
#print axioms core

end Cut.Double
