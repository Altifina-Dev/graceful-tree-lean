import Cut.MixSupplyDiagonal
import Cut.PileKeep
import Cut.SliceSplit
import Cut.Reduction

/-!
A sequence can have different underlying vertex types at different
indices. Retain the graph as well as a rooting at a nonleaf, so that
the leaf counts do not depend on a change of instances.
-/

namespace Cut.MixSupply
open G57 Piles Finset Filter
open scoped Classical

universe u

structure Tree where
  V : Type u
  [finite : Fintype V]
  G : SimpleGraph V
  [adj : DecidableRel G.Adj]
  R : Rooting V
  based : Based G R

attribute [instance] Tree.finite Tree.adj

namespace Tree
variable (T : Tree.{u})

def size := Fintype.card T.V

noncomputable def leaf := univ.filter (fun v => T.G.degree v = 1)

noncomputable def core := inner T.G

noncomputable def parents := T.leaf.image T.R.parent

noncomputable def mass (s : Finset T.V) := ∑ x ∈ s, T.G.degree x

theorem leaf_card : T.leaf.card = leaves T.G := rfl

theorem core_card : T.core.card = T.size - leaves T.G := inner_card T.G

theorem mem_leaf {x : T.V} : x ∈ T.leaf ↔ T.G.degree x = 1 := by simp [leaf]

theorem mem_core {x : T.V} : x ∈ T.core ↔ T.G.degree x ≠ 1 := inner_mem

theorem size_pos : 0 < T.size := by
  letI : Nonempty T.V := ⟨T.R.root⟩
  exact Fintype.card_pos

theorem edges : T.mass univ ≤ 2*T.size := by
  rw [mass,T.G.sum_degrees_eq_twice_card_edges]
  have := (T.based.graph ▸ T.R.isTree : T.G.IsTree).card_edgeFinset
  unfold size
  omega

theorem neighbors {x y : T.V} :
    T.G.Adj x y ↔ x ≠ y ∧ (T.R.parent x = y ∨ T.R.parent y = x) := by
  rw [← T.based.graph]
  exact T.R.adj_iff

theorem leaf_pile {x y : T.V} :
    y ∈ pile T.G x ↔ y ∈ T.leaf ∧ T.R.parent y = x := by
  rw [T.mem_leaf,T.based.in_pile]

theorem parent_core {x : T.V} : T.R.parent x ∈ T.core :=
  T.mem_core.mpr (T.based.parent_not_leaf x)

theorem parents_core : T.parents ⊆ T.core := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  exact T.parent_core

end Tree

abbrev Family := ℕ → Tree.{u}

def orders (T : Family.{u}) := fun i => (T i).size

abbrev Sets (T : Family.{u}) := ∀ i, Finset (T i).V

def counts {T : Family.{u}} (s : Sets T) := fun i => (s i).card

structure Mixed (T : Family.{u}) : Prop where
  grows : Grows (orders T)
  leaves : Linear (orders T) (fun i => (T i).leaf.card)
  inner : Linear (orders T) (fun i => (T i).core.card)

def Solved (T : Family.{u}) := ∀ᶠ i in U, Graceful (T i).G

#print axioms Tree.edges

end Cut.MixSupply
