import Cut.Families
import G57.SkeletonRoot

/-!
Removing a selection of leaves. The same rooted tree can be used
before and after removal, so that each deleted edge is indexed by
the one vertex removed with it.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {u v w : V} {R : Rooting V}

theorem unique_neighbor (one : T.degree v = 1) (a : T.Adj v u) (b : T.Adj v w) : u = w := by
  obtain ⟨x,hx⟩ := card_eq_one.mp ((T.card_neighborFinset_eq_degree v).trans one)
  have f := (T.mem_neighborFinset _ _).mpr a
  have g := (T.mem_neighborFinset _ _).mpr b
  rw [hx,mem_singleton] at f g
  exact f.trans g.symm

theorem mem_pile : u ∈ pile T v ↔ T.Adj v u ∧ T.degree u = 1 := by
  simp [pile]

theorem root_not_leaf (big : 2 ≤ (pile T u).card) : T.degree u ≠ 1 := by
  have h : pile T u ⊆ T.neighborFinset u := fun _ h =>
    (T.mem_neighborFinset _ _).mpr (mem_pile.mp h).1
  have := (card_le_card h).trans (T.card_neighborFinset_eq_degree _).le
  omega

structure Based (T : SimpleGraph V) [DecidableRel T.Adj] (R : Rooting V) : Prop where
  graph : R.graph = T
  root : T.degree R.root ≠ 1

namespace Based

variable (b : Based T R)
include b

theorem adj (h : v ≠ R.root) : T.Adj v (R.parent v) := by
  rw [← b.graph]
  exact R.adj_parent h

theorem parent_not_leaf (v : V) : T.degree (R.parent v) ≠ 1 := by
  intro leaf
  have diff : R.parent v ≠ R.root := fun he => b.root (he ▸ leaf)
  have ne : v ≠ R.root := fun he => diff ((congrArg R.parent he).trans R.fixed)
  have eq := unique_neighbor leaf (b.adj ne).symm (b.adj diff)
  have a := R.fall v ne
  have c := R.fall (R.parent v) diff
  rw [← eq] at c
  omega

theorem in_pile : u ∈ pile T v ↔ T.degree u = 1 ∧ R.parent u = v := by
  rw [mem_pile]
  have away (e : T.degree u = 1) : u ≠ R.root := fun h => b.root (h ▸ e)
  constructor
  · intro h
    exact ⟨h.2,unique_neighbor h.2 (b.adj (away h.2)) h.1.symm⟩
  rintro ⟨leaf,rfl⟩
  exact ⟨(b.adj (away leaf)).symm,leaf⟩

end Based

structure Prune (T : SimpleGraph V) [DecidableRel T.Adj] (R : Rooting V) (K : Finset V)
    : Prop extends Based T R where
  retain : ∀ v, T.degree v ≠ 1 → v ∈ K

namespace Prune
variable {K : Finset V} (b : Prune T R K)

def base : K := ⟨R.root,b.retain _ b.root⟩

def up (v : V) : K := ⟨R.parent v,b.retain _ (b.toBased.parent_not_leaf v)⟩

def core : Rooting K where
  root := b.base
  parent v := b.up v
  depth v := R.depth v
  fixed := Subtype.ext R.fixed
  fall v h := R.fall v.val (fun he => h (Subtype.ext he))

include b

theorem leaf {v : V} (h : v ∉ K) : T.degree v = 1 :=
  Classical.byContradiction (fun he => h (b.retain _ he))

theorem inside (x y : K) : b.core.graph.Adj x y ↔ T.Adj x y := by
  have same : T.Adj x.val y.val ↔ R.graph.Adj x.val y.val := by rw [b.graph]
  rw [same,Rooting.adj_iff,Rooting.adj_iff]
  simp only [core,up,ne_eq,Subtype.ext_iff]

end Prune
end Cut.Piles
