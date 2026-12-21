import Cut.WidthJoint
import Cut.IntervalFinal
import Cut.Subdivision

/-!
Large mean chain length. The two openings and the matching and
joining theorems are now available without assumptions on the
other two regimes. Integrality yields the square-root threshold
at every order.
-/

namespace Cut
open G57

universe u

theorem long_chains : LongChains.{u} :=
  Join.long_of_strips Fibers.interval_principle Join.Grid.Width.prescribe

theorem alpha_small_leaves : SmallLeaves.{u} := by
  obtain ⟨A,B,hA,_,run⟩ := long_chains.{u}
  refine ⟨2*A+4*B,by omega,?_⟩
  intro V _ G _ ht hn hf
  have two := leaves_ge_two ht hn
  have size := skeleton_bound ht hn
  have big : A*skeletonEdges G ≤ 2*A*leaves G^2 := by
    have le : leaves G ≤ leaves G^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h : skeletonEdges G ≤ 2*leaves G^2 := by omega
    linarith only [Nat.mul_le_mul_left A h]
  rw [add_mul] at hf
  obtain ⟨r,hr,cost⟩ := (run G ht hn (by omega)).mono (skeleton_to_leaves G ht hn B)
  have pay : 0 < 2*A*leaves G^2 :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hz : r = 0 := by
    by_contra hne
    have := Nat.le_mul_of_pos_left (Fintype.card V - 1) (show 0 < r by omega)
    omega
  exact (alpha_iff G).mpr (hz ▸ hr)

theorem alpha_subdivisions : LongSubdivisions.{u} :=
  subdivisions_iff.mp alpha_small_leaves

theorem reduction_after_chains
    (piles : FewNonleaves.{u}) (mixed : PositiveFractions.{u}) : Quantitative.{u} :=
  of_three_constructions long_chains piles mixed

#print axioms long_chains
#print axioms alpha_small_leaves
#print axioms alpha_subdivisions
#print axioms reduction_after_chains

end Cut
