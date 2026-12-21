import Cut.Construction

/-!
A skeleton with two edges would be a three-vertex tree with no
degree-two vertex. Its degree sum would be at most three.
-/

namespace Cut.Join

open G57

theorem one_or_many {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) {m : ℕ} (e : Fin m ≃ S.chains.Chain)
    (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) : m = 1 ∨ 3 ≤ m := by
  classical
  have eq : m = skeletonEdges T := by
    simpa only [Fintype.card_fin,S.chain_count] using Fintype.card_congr e
  have pos := skeleton_pos ht hn
  by_contra! h
  have size : Fintype.card S.chains.Kept = 3 := by rw [S.order]; omega
  have le : ∑ v, S.tree.degree v ≤ ∑ _v : S.chains.Kept, 1 := by
    apply Finset.sum_le_sum
    intro v _
    have := S.tree.degree_lt_card_verts v
    have := S.no_degree_two v
    omega
  rw [S.tree.sum_degrees_eq_twice_card_edges,Finset.sum_const,Finset.card_univ,smul_eq_mul] at le
  have := S.isTree.card_edgeFinset
  omega

#print axioms one_or_many

end Cut.Join
