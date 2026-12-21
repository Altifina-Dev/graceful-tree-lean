import Cut.MixWeightRatios

/-! The budget for one changed vertex has different uses. The
full label bound gives a per-entry increase. The strip bound
gives a much smaller loss for each short prefix. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable {P : Plan V J C W path} {ε c : ℝ} {u k : ℕ}

namespace Precision
variable (h : P.Precision ε u)
include h

theorem budget (m : ℕ) :
    P.budget m * P.d.H ≤ 2*m + 60*(ε*u) := by
  have t := (le_div_iff₀ P.Hpos).mp (P.budget_bound m)
  linarith only [t,h.bills,h.radius]

theorem repair : P.repairCost ≤ 94*ε := by
  apply le_of_mul_le_mul_right _ P.Hpos
  unfold repairCost
  linarith only [h.budget P.fixed.labels.card,h.labels,h.cut]

theorem increase : P.increase * P.d.H ≤ 1128*ε := by
  have t : P.increase * P.d.H = 12*P.repairCost := by
    have := P.Hpos
    unfold Plan.increase cost
    field_simp
    ring
  linarith only [t,h.repair]

theorem single : P.singleCost * P.d.H ≤ 11 := by
  rw [singleCost,add_mul,div_mul_cancel₀ _ P.Hpos.ne']
  linarith only [h.increase,h.tiny,h.pos]

theorem strip_budget {j : ℕ} (a : u ≤ j) :
    P.budget (P.strip j).card * P.d.H ≤ 128*(ε*j) := by
  have t := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) h.pos.le
  linarith only [h.budget (P.strip j).card,h.strips _ a,t]

theorem lost {j : ℕ} (a : u ≤ j) :
    P.lossCost j * P.d.H ≤ 135*(ε*j) := by
  have t := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) h.pos.le
  rw [lossCost,add_mul,mul_assoc,div_mul_cancel₀ _ P.Hpos.ne']
  linarith only [h.strip_budget a,h.bills,h.radius,t,Nat.cast_nonneg (α := ℝ) P.fixed.bills.card]

theorem label_cap :
    Fintype.card V/(P.d.H : ℝ) + Fintype.card V*P.increase ≤ 1+10000*ε := by
  have a := (div_le_iff₀ P.Hpos).mpr h.vertices
  have t := mul_le_mul_of_nonneg_right h.order P.increase_nonneg
  linarith only [a,t,h.increase,h.pos]

theorem length_cap :
    P.d.upper P.ω + P.s.card*(4*P.increase) ≤ 1+10000*ε := by
  have t := mul_le_mul_of_nonneg_right h.count P.increase_nonneg
  linarith only [h.upper,t,h.increase,h.pos]

#print axioms length_cap
#print axioms lost
end Precision
end Plan

end Cut.MixWeight
