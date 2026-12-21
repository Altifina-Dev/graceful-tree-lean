import Cut.SliceEnd
import Cut.CompressFinal
import Cut.SiteReduction
import Cut.LongChains

/-!
The small tree has enough sites for the initial placement.
After paying for the two ends of the interval, restore the
suppressed paths and distribute all remaining leaves.
-/

namespace Cut

universe u

theorem dispersed_piles : Piles.Dispersed.{u} := by
  refine Slice.place.dispersed ?_ Ends.baseK Ends.baseC
  intro V _
  exact Compress.compress

theorem few_nonleaves : FewNonleaves.{u} := Piles.few dispersed_piles

theorem reduction_after_few (mixed : PositiveFractions.{u}) : Quantitative.{u} :=
  reduction_after_chains few_nonleaves mixed

#print axioms dispersed_piles
#print axioms few_nonleaves
#print axioms reduction_after_few

end Cut
