import Cut.MixWeightEdgeMoves
import Cut.MixWeightRepairedTop
import Cut.MixWeightParent

/-! Nonsimultaneous bounds on repaired requests. Ordinary labels
exclude pending anchors. The full length sum includes any contact
that is to be bundled with an anchor. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem labels (j : ℤ) :
    ∑ x, prob P.repaired (P.labelEvent x j) ≤
      Fintype.card V/(P.d.H : ℝ) - labelLoss P.D j + Fintype.card V*P.increase := by
  have t := sum_le_sum (s := (univ : Finset V)) (fun x _ => P.label_pointwise x j)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at t
  have h := P.U.labels_le P.K P.regular j
  rw [labelLoad,Pick.Law.avg_sum] at h
  exact t.trans (add_le_add h le_rfl)

theorem lengths (j : ℤ) :
    ∑ g ∈ P.s, prob P.repaired (P.edgeEvent g j) ≤
      P.d.upper P.ω - stepLoss P.D (hit j) + P.s.card*(4*P.increase) := by
  have t := sum_le_sum (s := P.s) (fun _ hg => P.edge_pointwise hg j)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at t
  have h := P.U.lengths_le P.K P.nonneg P.regular P.shape j
  rw [lengthLoad,Pick.Law.avg_sum] at h
  exact t.trans (add_le_add h le_rfl)

theorem length_point {g : Edge V} (h : g ∈ P.s) (j : ℤ) :
    prob P.repaired (P.edgeEvent g j) ≤ 10/(P.d.H : ℝ) + 4*P.increase :=
  (P.edge_pointwise h j).trans (add_le_add
    ((P.U.ordinary_atoms P.K P.nonneg P.regular P.shape).2 _ h j) le_rfl)

omit [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] in
theorem budget_bound (k : ℕ) :
    P.budget k ≤ (2*k+6*P.d.R+54*P.fixed.bills.card+46)/(P.d.H : ℝ) := by
  have t : (P.forbidden.card : ℝ) ≤ P.fixed.bills.card + (1 : ℝ) := by
    exact_mod_cast card_insert_le 0 P.fixed.bills
  have h : 0 < (P.d.H : ℝ) := by exact_mod_cast P.d.h
  unfold budget priorBill cost
  push_cast
  field_simp
  linarith

#print axioms labels
#print axioms lengths
#print axioms length_point
#print axioms budget_bound
end Plan

end Cut.MixWeight
