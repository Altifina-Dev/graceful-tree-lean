import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin

/-! The two formulations of Theorem 1.1 and the counting conventions of §1. -/

namespace G57

variable {V : Type*} [Fintype V] (T : SimpleGraph V)

/-- The edge of index j realizes color j + 1 in the difference coloring. -/
def Graceful : Prop :=
  ∃ (f : V ≃ Fin (Fintype.card V)) (d : T.edgeSet ≃ Fin (Fintype.card V - 1)),
    ∀ x y (hxy : T.Adj x y), (((f x).val : ℤ) - (f y).val).natAbs =
      (d ⟨s(x,y), T.mem_edgeSet.mpr hxy⟩).val + 1

/-- An injective embedding between sets of the same size, with a different
absolute difference on every distinct unordered edge. -/
def Rainbow : Prop :=
  ∃ f : V → Fin (Fintype.card V), Function.Injective f ∧
    ∀ x y u v, T.Adj x y → T.Adj u v →
      (((f x).val : ℤ) - (f y).val).natAbs = (((f u).val : ℤ) - (f v).val).natAbs →
      s(x,y) = s(u,v)

variable [DecidableRel T.Adj]

def leaves : ℕ := (Finset.univ.filter fun v => T.degree v = 1).card

def skeletonEdges : ℕ := (Finset.univ.filter fun v => T.degree v ≠ 2).card - 1

def pile (v : V) : Finset V :=
  Finset.univ.filter fun u => T.Adj v u ∧ T.degree u = 1

def parents : ℕ := (Finset.univ.filter fun v => 0 < (pile T v).card).card

/-- Use the exact integer test for a pile of size at most n^(9/10). -/
def smallLeaves : ℕ :=
  ∑ v, if (pile T v).card ^ 10 ≤ Fintype.card V ^ 9 then (pile T v).card else 0

/-- The order threshold must be uniform over all prescribed trees. -/
def LargeOrders : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ S : SimpleGraph (Fin n), S.IsTree → Rainbow S

end G57
