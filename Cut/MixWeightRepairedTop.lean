import Cut.MixWeightLost

/-! Sum the one-edge loss bounds over all regular edges. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

open MixMenu (prob)

theorem high_test (H r x : ℤ) (F : Prop) :
    MixMenu.hit (F ∧ High H r x) =
      ∑ i ∈ ranks r, MixMenu.hit (F ∧ x = H-1-i) := by
  by_cases b : F
  · have one (i : ℤ) : MixMenu.hit (F ∧ x = H-1-i) =
        if i = H-1-x then (1 : ℝ) else 0 := by
      by_cases h : i = H-1-x
      · rw [if_pos h,MixMenu.hit_true ⟨b,by omega⟩]
      rw [if_neg h,MixMenu.hit_false (fun a => h (by omega))]
    simp only [one,sum_ite_eq',mem_ranks]
    by_cases h : High H r x
    · rw [MixMenu.hit_true ⟨b,h⟩,if_pos (by unfold High at h; omega)]
    rw [MixMenu.hit_false (fun a => h a.2),if_neg (by unfold High at h; omega)]
  simp [b]

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem old_top {g : Edge V} (h : g ∈ P.s) (r : ℤ) :
    prob P.finalState (P.oldHigh r g) =
      top P.d.H r (fun j =>
        (P.U.proposals P.K).avg (P.U.ordinaryEdge P.d.H (hit j) g)) := by
  simp only [prob,oldHigh,high_test]
  rw [Pick.Law.avg_sum]
  apply sum_congr rfl
  intro i _
  exact (P.raw_prob (P.oldEdge g (P.d.H-1-i))).trans
    (Pick.Law.avg_congr _ fun z _ => (P.ordinary_edge h _ z).symm)

theorem old_top_sum (r : ℤ) :
    (∑ g ∈ P.s, prob P.finalState (P.oldHigh r g)) =
      top P.d.H r (P.U.lengthLoad P.K P.s) := by
  rw [sum_congr rfl (fun g hg => P.old_top hg r)]
  simp only [top,lengthLoad,Pick.Law.avg_sum]
  rw [sum_comm]

theorem prefix_cost {r : ℤ} (pos : 0 ≤ r) (room : r+P.d.R < P.d.H)
    (hi : 4*(P.d.H-1) < 5*(P.d.H-r)) :
    (r : ℝ)*(P.d.p.beta P.d.H - P.d.err P.ω) - P.d.R*P.d.p.beta P.d.H -
      P.s.card*(2*P.lossCost r) ≤ ∑ g ∈ P.s, prob P.repaired (P.newHigh r g) := by
  have t := sum_le_sum (s := P.s) (fun _ hg => P.high_cost r hg)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,P.old_top_sum] at t
  exact sub_le_iff_le_add.mpr
    ((P.U.prefix_load P.K P.nonneg P.regular P.shape pos room hi).1.trans t)

#print axioms prefix_cost
end Plan

end Cut.MixWeight
