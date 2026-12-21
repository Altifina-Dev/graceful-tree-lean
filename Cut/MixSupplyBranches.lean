import Cut.MixSupplyComponents
import Cut.MixSupplyColors

/-!
Count the children of nonhub nonleaves. Every such vertex except
a component root contributes one child to this count, as does at
least one leaf for each distinct nonhub leaf parent. Only branch
vertices can have more than one child.
-/

namespace Cut.MixSupply
open G57 Slice Filter Finset
open scoped Classical

namespace Tree
variable (T : Tree)

noncomputable def branches (H : Finset T.V) :=
  (T.core \ H).filter (fun x => 3 ≤ T.G.degree x)

noncomputable def freeLeaves (H : Finset T.V) :=
  T.leaf.filter (fun x => T.R.parent x ∉ H)

theorem mem_branches {x : T.V} {H : Finset T.V} :
    x ∈ T.branches H ↔ x ∈ T.core ∧ x ∉ H ∧ 3 ≤ T.G.degree x := by
  rw [branches,mem_filter,mem_sdiff,and_assoc]

theorem free_parents (H : Finset T.V) :
    (T.parents \ H).card ≤ (T.freeLeaves H).card := by
  have sub : T.parents \ H ⊆ (T.freeLeaves H).image T.R.parent := by
    intro x hx
    obtain ⟨parent,off⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp parent
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,off⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le

theorem branch_mass {H : Finset T.V} (root : T.R.root ∈ H) :
    (T.freeLeaves H).card ≤ (T.roots H).card + T.mass (T.branches H) := by
  let s := T.core \ H
  let rest := s \ T.roots H
  let good := univ.filter (fun v => T.R.parent v ∈ s)
  have sub : T.freeLeaves H ∪ rest ⊆ good := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨T.parent_core,?_⟩⟩
    rcases mem_union.mp hx with e|e
    · exact (mem_filter.mp e).2
    obtain ⟨a,b⟩ := mem_sdiff.mp e
    exact fun h => b (mem_filter.mpr ⟨a,h⟩)
  have dis : Disjoint (T.freeLeaves H) rest := by
    refine disjoint_left.mpr ?_
    intro x hx hr
    exact T.mem_core.mp (mem_sdiff.mp (mem_sdiff.mp hr).1).1
      (T.mem_leaf.mp (mem_filter.mp hx).1)
  have lower := card_le_card sub
  rw [card_union_of_disjoint dis] at lower
  have cmp (x : T.V) (hx : x ∈ s) :
      (T.down univ x).card ≤ 1 + if 3 ≤ T.G.degree x then T.G.degree x else 0 := by
    have := T.degree_children (show x ≠ T.R.root from
      fun e => (mem_sdiff.mp hx).2 (e.symm ▸ root))
    split <;> omega
  have upper := sum_le_sum cmp
  unfold down at upper
  rw [sum_card_fiberwise_eq_card_filter univ s T.R.parent,sum_add_distrib,← sum_filter,
    sum_const,smul_eq_mul,mul_one] at upper
  change good.card ≤ s.card + T.mass (T.branches H) at upper
  have : s.card - (T.roots H).card ≤ rest.card := le_card_sdiff _ _
  omega

end Tree

structure Sparse (T : Family) (H : Sets T) : Prop extends Hubs T H where
  roots : Tiny (orders T) (fun i => ((T i).roots (H i)).card)
  parents : Linear (orders T) (fun i => ((T i).parents \ H i).card)

namespace Sparse
variable {T : Family} {H : Sets T} (h : Sparse T H)
include h

theorem leaf_mass : Linear (orders T) (fun i => ((T i).freeLeaves (H i)).card) :=
  h.parents.mono (Eventually.of_forall fun i => (T i).free_parents _)

theorem branches : Linear (orders T) (fun i => ((T i).branches (H i)).card) := by
  have mass := h.leaf_mass.keep h.roots (z := fun i => (T i).mass ((T i).branches (H i)))
    (Eventually.of_forall fun i => (T i).branch_mass (h.root i))
  refine (tiny_or_linear _ _).resolve_left (fun b => mass.not_tiny ?_)
  exact h.toHubs.off (fun i => (T i).branches (H i)) b
    (Eventually.of_forall (fun i => disjoint_left.mpr
      fun _ hx => ((T i).mem_branches.mp hx).2.1))

#print axioms branches

end Sparse
end Cut.MixSupply
