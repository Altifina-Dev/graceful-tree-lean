import Cut.MixSupplyTree

/-!
A contradiction along every sequence of counterexamples suffices
for a single finite threshold at each positive pair of fractions.
-/

namespace Cut.MixSupply
open G57 Piles Finset Filter
open scoped Classical

universe u

theorem uniform (proof : ∀ T : Family.{u}, Mixed T → Solved T) :
    PositiveFractions.{u} := by
  intro d hd
  by_contra! h
  have bad (i : ℕ) :
      ∃ T : Tree.{u}, i ≤ T.size ∧ T.size ≤ d*T.leaf.card ∧
        T.size ≤ d*T.core.card ∧ ¬ Graceful T.G := by
    obtain ⟨V,finite,G,adj,tree,big,leaves,inner,ng⟩ := h (i+1)
    letI := finite
    letI := adj
    have eq := inner_card G
    have pos : 0 < (Piles.inner G).card := by
      by_contra! z
      rw [← eq,show (Piles.inner G).card = 0 by omega,mul_zero] at inner
      omega
    obtain ⟨r,hr⟩ := card_pos.mp pos
    obtain ⟨R,root,graph⟩ := Rooting.exists_graph tree r
    let T : Tree.{u} := ⟨V,G,R,graph,by rw [root]; exact inner_mem.mp hr⟩
    refine ⟨T,le_trans (Nat.le_succ _) big,leaves,?_,ng⟩
    rw [Tree.core_card]
    exact inner
  choose T size leaves inner ng using bad
  have a : Mixed T := by
    refine ⟨?_,⟨d,Eventually.of_forall leaves⟩,⟨d,Eventually.of_forall inner⟩⟩
    exact fun k => (eventually_ge k).mono (fun i hi => hi.trans (size i))
  obtain ⟨i,good⟩ := (proof T a).exists
  exact ng i good

#print axioms uniform

end Cut.MixSupply
