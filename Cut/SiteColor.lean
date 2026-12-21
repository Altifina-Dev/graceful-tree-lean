import Cut.SiteOrder

/-!
Coloring before the choice of a root is harmless. Every rooting
of the same tree respects the same bipartition. Retaining vertices
in the pruned tree preserves their colors as well.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical

variable {V : Type*}

noncomputable def paint (R : Rooting V) (x : V) : Bool :=
  if _h : x = R.root then true else !(paint R (R.parent x))
termination_by R.depth x
decreasing_by exact R.fall x _h

theorem painted (R : Rooting V) : Compress.Proper R (paint R) := by
  intro x hx
  conv_rhs => rw [paint,dif_neg hx,Bool.not_not]

def Across (T : SimpleGraph V) (χ : V → Bool) :=
  ∀ x y, T.Adj x y → χ y = !(χ x)

theorem bipartition {T : SimpleGraph V} (ht : T.IsTree) (a : V) :
    ∃ χ : V → Bool, Across T χ := by
  obtain ⟨R,_,rfl⟩ := Rooting.exists_graph ht a
  refine ⟨paint R,?_⟩
  intro x y he
  rcases R.adj_iff.mp he with ⟨h,e|e⟩
  · rw [← e]
    exact painted R x (R.ne_root h e)
  rw [← e,painted R y (R.ne_root h.symm e),Bool.not_not]

variable [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {U S : Finset V} {χ : V → Bool}

theorem Across.prune (hc : Across T χ) (b : Prune T R U) :
    Compress.Proper b.core (fun z => χ z.val) := by
  intro x hx
  exact hc x.val _ (b.toBased.adj (fun e => hx (Subtype.ext e)))

end Cut.Piles
