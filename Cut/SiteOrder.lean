import Cut.SiteChoice
import Cut.CompressInterface

/-!
For any set of parents, precisely its piles disappear.
The remaining order is therefore the number of nonleaves
plus the weight of the excluded parents.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V}

noncomputable def pileSize (T : SimpleGraph V) [DecidableRel T.Adj] (v : V) :=
  (pile T v).card

noncomputable def pruned (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) :=
  (S.biUnion (pile T))ᶜ

namespace Based
variable (b : Based T R)
include b

theorem pruned_mem (S : Finset V) (v : V) :
    v ∈ pruned T S ↔ ¬ (T.degree v = 1 ∧ R.parent v ∈ S) := by
  simp [pruned,b.in_pile,and_comm]

theorem prune (S : Finset V) : Prune T R (pruned T S) :=
  ⟨b,fun v hv => (b.pruned_mem S v).mpr fun h => hv h.1⟩

theorem site_demand (S : Finset V) (v : V) :
    demand T (pruned T S) v = if v ∈ S then pileSize T v else 0 := by
  by_cases hv : v ∈ S
  · have eq : pile T v \ pruned T S = pile T v := by
      ext z
      rw [mem_sdiff,b.pruned_mem,b.in_pile]
      exact ⟨fun h => h.1,fun h => ⟨h,not_not.mpr ⟨h.1,h.2.symm ▸ hv⟩⟩⟩
    rw [demand,eq,if_pos hv,pileSize]
  have sub : pile T v ⊆ pruned T S := by
    intro z hz
    obtain ⟨_,e⟩ := b.in_pile.mp hz
    exact (b.pruned_mem S z).mpr fun h => hv (e ▸ h.2)
  rw [demand,sdiff_eq_empty_iff_subset.mpr sub,card_empty,if_neg hv]

theorem pruned_order (S : Finset V) :
    (pruned T S).card + ∑ v ∈ S, pileSize T v = Fintype.card V := by
  have dis : (S : Set V).PairwiseDisjoint (pile T) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro v hi hj
    exact ne ((b.in_pile.mp hi).2.symm.trans (b.in_pile.mp hj).2)
  unfold pruned pileSize
  rw [← card_biUnion dis,card_compl_add_card]

theorem grow_order {B S : Finset V} (h : B ⊆ S) :
    (pruned T B).card = (pruned T S).card + ∑ v ∈ S \ B, pileSize T v := by
  have a := b.pruned_order S
  have c := b.pruned_order B
  rw [← sum_sdiff h] at a
  omega

theorem pruned_inner : pruned T (inner T) = inner T := by
  ext v
  rw [b.pruned_mem,inner_mem,inner_mem,and_iff_left (b.parent_not_leaf v)]

end Based

end Cut.Piles
