import Cut.MixWeightDemand
import Cut.MixWeightCounts

/-! Prefixes in decreasing order of length. At the top at most
R positions lack the interior lower bound. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def top (H r : ℤ) (f : ℤ → ℝ) :=
  ∑ i ∈ ranks r, f (H-1-i)

theorem Draw.error_nonneg (d : Draw) {ω : ℝ} (w : 0 ≤ ω) : 0 ≤ d.err ω := by
  have h := d.h
  have b : 0 ≤ d.p.beta d.H := by unfold Scheme.beta; positivity
  have r := span_pos d.r
  obtain ⟨a,c⟩ := Case.nonneg d.val.ok d.p.s
  have u : 0 ≤ d.p.T.I.charge := by unfold Deal.charge; positivity
  have v : 0 ≤ d.p.T.II.charge := by unfold Deal.charge; positivity
  unfold Draw.err Scheme.deviation Case.error
  positivity

theorem Draw.top_bounds (d : Draw) {ω : ℝ} (w : 0 ≤ ω)
    {f : ℤ → ℝ} (nn : ∀ j, 0 ≤ f j) (up : ∀ j, f j ≤ d.upper ω)
    (low : ∀ j, d.R < j → j+d.R < d.H → d.p.beta d.H - d.err ω ≤ f j)
    {r : ℤ} (pos : 0 ≤ r) (room : r+d.R < d.H) :
    (r : ℝ)*(d.p.beta d.H - d.err ω) - d.R*d.p.beta d.H ≤ top d.H r f ∧
      top d.H r f ≤ (r : ℝ)*d.upper ω := by
  have h := d.h
  have b : 0 ≤ d.p.beta d.H := by unfold Scheme.beta; positivity
  let B := d.p.beta d.H
  have step (i : ℤ) (hi : i ∈ ranks r) :
      B - d.err ω ≤ f (d.H-1-i) + (if i < d.R then B else 0) := by
    rw [mem_ranks] at hi
    split
    · exact (sub_le_self B (d.error_nonneg w)).trans (le_add_of_nonneg_left (nn _))
    rw [add_zero]
    exact low _ (by omega) (by omega)
  constructor
  · have t := sum_le_sum step
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,rank_card pos,← sum_filter] at t
    have sb : (ranks r).filter (fun i => i < d.R) ⊆ ranks d.R := by
      intro i hi
      obtain ⟨m,n⟩ := mem_filter.mp hi
      exact mem_ranks.mpr ⟨(mem_ranks.mp m).1,n⟩
    have u := sum_le_sum_of_subset_of_nonneg (f := fun _ => B) sb (fun _ _ _ => b)
    rw [sum_const (s := ranks d.R),nsmul_eq_mul,rank_card d.r] at u
    exact sub_le_iff_le_add.mpr (t.trans (add_le_add le_rfl u))
  have t := sum_le_sum (s := ranks r) (fun i _ => up (d.H-1-i))
  rw [sum_const,nsmul_eq_mul,rank_card pos] at t
  exact t

namespace Layout
variable {V J C : Type*} (L : Layout V J C) (d : Draw)
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem prefix_bounds {ω : ℝ} {s : Finset (Edge V)} {o : ℕ}
    (w : 0 ≤ ω) (a : L.Regular d ω s o) {r : ℤ} (pos : 0 ≤ r) (room : r+d.R < d.H) :
    (r : ℝ)*(d.p.beta d.H - d.err ω) - d.R*d.p.beta d.H ≤ top d.H r (L.demand d s) ∧
      top d.H r (L.demand d s) ≤ (r : ℝ)*d.upper ω := by
  obtain ⟨_,up,mid⟩ := L.point d w a
  refine d.top_bounds w ?_ up ?_ pos room
  · intro j
    exact sum_nonneg (fun e _ => atomAt_nonneg (L.place d) (fun z => e.read z) j)
  intro j hj hk
  linarith only [(abs_le.mp (mid j hj hk)).1]

#print axioms prefix_bounds
end Layout

end Cut.MixWeight
