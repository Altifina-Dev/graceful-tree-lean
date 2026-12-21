import G57.Definitions

/-! Section 1. Counting vertices left after suppressing degree-two vertices. -/

namespace G57

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- Every retained vertex costs one unit above degree two, except that
a leaf contributes minus one. Vertices of degree four or more contribute
additional surplus, which can be discarded. -/
theorem skeleton_counts (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    leaves T ≤ (Finset.univ.filter fun v => T.degree v ≠ 2).card ∧
    (Finset.univ.filter fun v => T.degree v ≠ 2).card + 2 ≤ 2 * leaves T := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  constructor
  · apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, by rw [hv.2]; decide⟩
  · have hsum : (∑ v : V, (2 + if T.degree v ≠ 2 then 1 else 0)) ≤
        ∑ v : V, (T.degree v + (if T.degree v = 1 then 1 else 0) +
          (if T.degree v = 1 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro v _
      have hv := T.minDegree_le_degree v
      rw [ht.minDegree_eq_one_of_nontrivial] at hv
      split_ifs <;> omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id, T.sum_degrees_eq_twice_card_edges] at hsum
    have hc := ht.card_edgeFinset
    unfold leaves
    omega

theorem skeleton_bound (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    skeletonEdges T + 3 ≤ 2 * leaves T := by
  obtain ⟨hl, hu⟩ := skeleton_counts ht hn
  unfold skeletonEdges
  omega

theorem skeleton_pos (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    0 < skeletonEdges T := by
  obtain ⟨hl, hu⟩ := skeleton_counts ht hn
  unfold skeletonEdges
  omega

theorem leaves_ge_two (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    2 ≤ leaves T := by
  obtain ⟨hl, hu⟩ := skeleton_counts ht hn
  omega

end G57
