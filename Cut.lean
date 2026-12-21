import Cut.CountRemainder
import Cut.CountCast
import Cut.FreePass
import Cut.WidePathBuild
import Cut.Graceful
import Cut.DictTerminal
import Cut.IntervalFinal
import Cut.JoinRunRanks
import Cut.LongChains
import Cut.Normal
import Cut.PickFinal
import Cut.PileConclusion
import Cut.PileFinal
import Cut.PrepareJoin
import Cut.RestoreGroups
import Cut.SpiderFamily
import Cut.SpreadWeights

/-!
# Two quantitative refinements of the Graceful Tree Conjecture

The main theorem is Cut.quantitative. Cut.cut_bounds supplies
an attaining labeling and cut as well as both uniform consequences
for sparse leaf counts. Cut.rainbow_spanning uses an arbitrary finite
vertex type, and Cut.rainbow uses the standard finite interval.

Cut.positive_fractions proves the mixed regime and Cut.mixed states
it for real densities. Cut.long_chains and Cut.few_nonleaves supply
the two other regimes. Cut.alpha_small_leaves and Cut.alpha_subdivisions
hold at every order. Cut.Spider.family includes the lower bound.

Cut.Count.balanced_chains is the refined Proposition 1.4.
FineLabel in Cut.FineGraphBase records the exceptional matching,
its lengths and the color counts on individual chains. Cut.Count.uniform
adds a count with fixed data. The exponent is given in logarithms.

For the counting results start at Cut.CountClass. The same_class
theorem identifies edge sets with automorphism classes. Example in
Cut.CountSequence packages an arbitrary finite tree of order N+1.
Family.size counts classes with the stated common data. See
Cut.Count.Sparse.graceful and Cut.Count.Sparse.common for the first
part of Theorem 1.3, and Cut.Count.subpolynomial for its second part.
Cut.Count.upper_budget and Cut.Count.Allows.lower give the two bounds
of Theorem 18.1. Cut.Count.Allows.agreement gives their common leading
term. Cut.Count.spiders distinguishes the two counts for D=f.

Some intermediate proofs differ from the paper. Cut.Many uses high
and low digits to supply many admissible matchings. Cut.CountBox
counts the displacement vectors by finite exponential sums. The
statements concern sufficiently large orders, subject to the specified
hypotheses. No universal finite cutoff is computed.

From the extracted archive use Lean 4.24.0 with Mathlib v4.24.0.
Run `lake update`, `lake exe cache get` and `lake build Cut`.
Alternatively, replay.py uses LEAN_BIN (the compiler directory),
MATHLIB_DIR (the Mathlib checkout with its dependencies already built)
and GRACEFUL_CUT_SCRATCH (a writable folder). It checks every local
module, starting in a fresh build directory.
-/

namespace Cut

universe u

theorem reduction_from_strips (intervals : Exchange.IntervalPrinciple)
    (openings : Join.Prescribe.{u}) (piles : FewNonleaves.{u})
    (mixed : PositiveFractions.{u}) : Quantitative.{u} :=
  of_three_constructions (Join.long_of_strips intervals openings) piles mixed

theorem reduction_after_matching (openings : Join.Prescribe.{u})
    (piles : FewNonleaves.{u}) (mixed : PositiveFractions.{u}) : Quantitative.{u} :=
  reduction_from_strips Fibers.interval_principle openings piles mixed

theorem reduction_after_piles (dispersed : Piles.Dispersed.{u})
    (mixed : PositiveFractions.{u}) : Quantitative.{u} :=
  reduction_after_chains (Piles.few dispersed) mixed

end Cut

#print Cut.CutBounds
#print G57.Graceful
#print G57.Rainbow
#print G57.LargeOrders
#print G57.skeletonEdges
#print Cut.Attains
#print Cut.Budget
#check Cut.quantitative
#check Cut.cut_bounds
#check Cut.rainbow_spanning
#check Cut.rainbow
#check Cut.positive_fractions
#check Cut.mixed
#print axioms Cut.quantitative
#print axioms Cut.cut_bounds
#print axioms Cut.rainbow_spanning
#print axioms Cut.rainbow
#print axioms Cut.positive_fractions
#print axioms Cut.mixed

#check Cut.dispersed_piles
#print axioms Cut.dispersed_piles
#check Cut.few_nonleaves
#print axioms Cut.few_nonleaves
#check Cut.reduction_after_few
#print axioms Cut.reduction_after_few
#check Cut.Root.labeling
#print axioms Cut.Root.labeling
#check Cut.Piles.one
#print axioms Cut.Piles.one
#check Cut.Piles.two
#print axioms Cut.Piles.two
#print Cut.Piles.Dispersed
#check Cut.Pick.Table.selection
#print axioms Cut.Pick.Table.selection
#check Cut.reduction_after_piles
#print axioms Cut.reduction_after_piles
#check Cut.long_chains
#print Cut.LongChains
#print Cut.SmallLeaves
#print Cut.LongSubdivisions
#print Cut.FewNonleaves
#print Cut.PositiveFractions
#print Cut.Quantitative
#print axioms Cut.Join.Grid.Width.prescribe
#print axioms Cut.long_chains
#print axioms Cut.alpha_small_leaves
#print axioms Cut.alpha_subdivisions
#check Cut.reduction_after_chains
#print axioms Cut.reduction_after_chains
#check Cut.Fibers.interval_principle
#print axioms Cut.Fibers.interval_principle
#check Cut.reduction_after_matching
#print axioms Cut.reduction_after_matching
#check Cut.reduction_from_strips
#print axioms Cut.reduction_from_strips
#print axioms Cut.reduction
#print axioms Cut.rainbow_large
#print axioms Cut.subdivisions_iff
#print axioms Cut.small_leaves
#print axioms Cut.sigma_le_iff
#print axioms Cut.indexed_iff
#print axioms Cut.Rotation.release
#print axioms Cut.Rotation.six_release
#print axioms Cut.Exchange.scheduled_of_intervals
#print axioms Cut.Join.scaled_assembly
#print axioms Cut.Opening.Initial.square_paths
#print axioms Cut.Hall.two_blocks
#print axioms Cut.Join.joining_of_intervals
#print axioms Cut.Opening.advance
#print axioms Cut.Opening.Partition.width_spans
#print axioms Cut.Hall.grid_leaves
#print axioms Cut.Spider.sigma_bound
#print axioms Cut.Spider.sigma_coefficient
#print axioms Cut.Spider.coefficient_limit
#print axioms Cut.Rotation.distinct_rotation
#print axioms Cut.Opening.Prepare.placed_cover
#print axioms Cut.Join.close_of_intervals
#print axioms Cut.Join.divide_at_scale
#print axioms Cut.Join.long_of_strips
#print axioms Cut.Restore.Signed.restore_and_fill
#print axioms Cut.Join.Grid.prefix_bound
#print axioms Cut.Join.Selection.prescribe
#print axioms Cut.Join.direct_fills
#print axioms Cut.Restore.Signed.from_groups
#print axioms Cut.Spider.Model.leaves
#print axioms Cut.Spider.uniform
#print axioms Cut.Spider.family
#print axioms Cut.Spread.correct
#print axioms Cut.Intervals.normalization
#print axioms Cut.Dict.Triangle.terminal
#print axioms Cut.Join.Grid.prepare_both
#print axioms Cut.Join.Grid.Run.Starts.assign

#print Cut.Count.FineLabel
#print Cut.Count.Sharp
#check Cut.Count.balanced_chains
#check Cut.Count.uniform
#check Cut.Count.upper_total
#check Cut.Count.upper_budget
#check Cut.Count.lower_fine_count
#check Cut.Count.Allows.lower
#check Cut.Count.Allows.agreement
#check Cut.Count.Sparse.graceful
#check Cut.Count.Sparse.common
#check Cut.Count.subpolynomial
#check Cut.Count.spiders
#print axioms Cut.Exchange.matchingCount_limit
#print axioms Cut.Count.balanced_chains
#print axioms Cut.Count.uniform
#print axioms Cut.Count.upper_total
#print axioms Cut.Count.upper_budget
#print axioms Cut.Count.lower_fine_count
#print axioms Cut.Count.Allows.lower
#print axioms Cut.Count.Allows.agreement
#print axioms Cut.Count.Sparse.graceful
#print axioms Cut.Count.Sparse.common
#print axioms Cut.Count.subpolynomial
#print axioms Cut.Count.spiders
