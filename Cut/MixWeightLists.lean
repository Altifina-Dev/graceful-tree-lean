import Cut.MixWeightBundled

/-! The screened, unscaled lists. Grouping and compatibility tests
are subsequent operations. -/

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

theorem row_bills (zero : Bool) (b : zero = true → P.Bundled) (j : ℤ) :
    ∑ g ∈ P.s, P.weight (P.L.comp g.left) (P.billEvent zero g j) ≤
      P.d.upper P.ω - stepLoss P.D (hit j) - (if zero then P.D.mark j else 0) +
        P.s.card*(4*P.increase) := by
  cases zero with
  | false =>
    simp only [Bool.false_eq_true,if_false,sub_zero]
    apply le_trans _ (P.row_lengths j)
    exact sum_le_sum (fun _ _ => P.weight_mono _ (fun _ _ h => h.1))
  | true =>
    have t := sum_le_sum (s := P.s)
      (fun g hg => (P.weight_le (P.L.comp g.left) _).trans (P.billed_pointwise hg j))
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,P.original_sum (b rfl)] at t
    exact t.trans (add_le_add
      (sub_le_sub (P.U.lengths_le P.K P.nonneg P.regular P.shape j) le_rfl) le_rfl)

theorem row_vertex (i : C) (x : V) (j : ℤ) :
    P.weight i (P.vertexEvent x j) ≤
      (1+8*P.d.p.labelRate (P.L.role x))/P.d.H + P.increase :=
  (P.weight_le _ _).trans (P.vertex_point x j)

theorem row_edge (i : C) {g : Edge V} (h : g ∈ P.s) (j : ℤ) :
    P.weight i (P.edgeEvent g j) ≤ 10/(P.d.H : ℝ) + 4*P.increase :=
  (P.weight_le _ _).trans (P.length_point h j)

variable {c : ℝ} (rate : Rate P.d P.D (Fintype.card W) c)
include rate

theorem row_vertices (i : C) {x y : V} (n : x ≠ y) (j k : ℤ) :
    P.weight i (fun z => P.indexEvent x j z ∧ P.indexEvent y k z) ≤ P.jointCost c :=
  (P.weight_le _ _).trans (P.joint_vertices rate n j k)

theorem row_incidence (i : C) {x : V} {g : Edge V} (m : g ∈ P.s)
    (n : ∀ a, g ≠ .contact x a) (j k : ℤ) :
    P.weight i (fun z => P.vertexEvent x j z ∧ P.edgeEvent g k z) ≤ P.jointCost c :=
  (P.weight_le _ _).trans (P.joint_incidence rate m n j k)

theorem row_edges (i : C) {g f : Edge V} (a : g ∈ P.s) (m : f ∈ P.s)
    (n : g ≠ f) (j k : ℤ) :
    P.weight i (fun z => P.edgeEvent g j z ∧ P.edgeEvent f k z) ≤ P.jointCost c :=
  (P.weight_le _ _).trans (P.joint_edges rate a m n j k)

#print axioms row_bills
#print axioms row_vertices
#print axioms row_incidence
#print axioms row_edges
end Plan

end Cut.MixWeight
