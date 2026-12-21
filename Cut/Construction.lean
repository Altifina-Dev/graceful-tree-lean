import Cut.Scale

/-! Reduction from the two opening lemmas after their geometric work. -/

namespace Cut
open G57

universe u

variable {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

theorem path_or_many (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    Alpha T ∨ 3 ≤ skeletonEdges T := by
  by_cases hl : leaves T = 2
  · exact Or.inl (alpha_two_leaves ht hn hl)
  right
  have h2 := leaves_ge_two ht hn
  by_contra hm
  obtain ⟨hl', _⟩ := skeleton_counts ht hn
  unfold skeletonEdges at hm
  have hc : leaves T = (Finset.univ.filter fun v => T.degree v ≠ 2).card := by omega
  have hs : (Finset.univ.filter fun v => T.degree v = 1) =
      (Finset.univ.filter fun v => T.degree v ≠ 2) := by
    apply Finset.eq_of_subset_of_card_le _ hc.ge
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [(Finset.mem_filter.mp hv).2]; decide⟩
  have hdeg (v : V) : T.degree v + (if T.degree v = 1 then 1 else 0) = 2 := by
    by_cases h : T.degree v = 2
    · simp [h]
    have h' : v ∈ Finset.univ.filter (fun v => T.degree v = 1) := by
      rw [hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    simp [(Finset.mem_filter.mp h').2]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hdeg v)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_boole, Nat.cast_id, T.sum_degrees_eq_twice_card_edges] at hsum
  have := ht.card_edgeFinset
  unfold leaves at hl
  omega

/-- This is the remaining existence statement on the long-chain side.
The data of the tree and the numbering are arbitrary. -/
def ChainConstruction : Prop :=
  ∃ B H : ℕ, 0 < B ∧ 3 ≤ H ∧
    ∀ {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
    ∀ (S : TreeSkeleton T) {m : ℕ} (e : Fin m ≃ S.chains.Chain),
      T.IsTree → 3 ≤ m → ∀ h, H ≤ h → Scale.Fits (10^7) B m (Fintype.card V - 1) h →
      ∃ k r : ℕ, k ≤ 20 * (h+B*m) ∧ r*h ≤ k ∧ (k ≤ 128*h → r = 0) ∧
        Indexed (S.lengths e) (S.shape e) (Fintype.card V) r

theorem long_of_indexed (h : ChainConstruction.{u}) : LongChains.{u} := by
  classical
  obtain ⟨B,H,hB,hH,construct⟩ := h
  have hh : 0 < H := by omega
  have hg : 0 < (10:ℕ)^7 := by decide
  refine ⟨10^7 * (H * (H+B)), 160 * 10^7 * B^2,
    Nat.mul_pos hg (Nat.mul_pos hh (by omega)),
    Nat.mul_pos (Nat.mul_pos (by decide) hg) (Nat.pow_pos hB), ?_⟩
  intro V _ T _ ht hn hN
  rcases path_or_many ht hn with ha | hm
  · exact ⟨0,(alpha_iff T).mp ha,by simp⟩
  obtain ⟨d,hd,hf⟩ := Scale.choose hg (skeleton_pos ht hn) hN
  obtain ⟨S⟩ := TreeSkeleton.exists_of_tree ht hn
  let e := (Fintype.equivFinOfCardEq S.chain_count).symm
  obtain ⟨k,r,hk,hr,hz,hi⟩ := construct T S e ht hm d hd hf
  exact ⟨r,(indexed_iff S e r).mpr hi,Scale.price hf (hH.trans hd) hk hr hz⟩

theorem reduction (chains : ChainConstruction.{u}) (piles : FewNonleaves.{u})
    (mixed : PositiveFractions.{u}) : Quantitative.{u} :=
  of_three_constructions (long_of_indexed chains) piles mixed

end Cut

#print axioms Cut.path_or_many
#print axioms Cut.long_of_indexed
#print axioms Cut.reduction
