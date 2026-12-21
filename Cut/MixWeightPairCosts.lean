import Cut.MixWeightEntryCaps

/-! The inverse order factor for an internal screen or a pair
of numerical entries is independent of the particular readings.
The extra term uses only the largest ungrouped site. -/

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

theorem component_cost (k : ℕ) {η : ℝ} (large : 22*k ≤ η*P.d.H) :
    2*k*P.singleCost ≤ η := by
  apply le_of_mul_le_mul_right _ P.Hpos
  linarith only [mul_le_mul_of_nonneg_left h.single (Nat.cast_nonneg k),large]

theorem independent (c : ℝ) (k : ℕ) :
    P.independentCost c k * P.d.H ≤ 8*k*pairFactor c := by
  have t := add_le_add h.order h.count
  have q := mul_le_mul_of_nonneg_right t
    (mul_nonneg (by positivity : 0 ≤ 2*(k : ℝ)) (P.joint_nonneg c))
  apply le_trans (mul_le_mul_of_nonneg_right q P.Hpos.le)
  have := P.Hpos
  unfold jointCost pairFactor
  apply le_of_eq
  field_simp
  ring

theorem pair_cost (c : ℝ) (k n : ℕ) {η : ℝ}
    (large : 8*k*pairFactor c + 22*n ≤ η*P.d.H) :
    P.pairCost c k n ≤ η := by
  apply le_of_mul_le_mul_right _ P.Hpos
  unfold pairCost
  linarith only [h.independent c k,mul_le_mul_of_nonneg_left h.single (Nat.cast_nonneg n),large]

end Precision

namespace Accurate
variable (h : P.Accurate ε u k c)
include h

theorem screen_bound : P.screenLoss c k * P.d.H ≤ ε*u := by
  apply le_trans _ h.screen
  have := P.Hpos
  unfold screenLoss jointCost pairFactor
  apply le_of_eq
  field_simp

theorem screen_small : P.screenLoss c k ≤ ε :=
  le_of_mul_le_mul_right (h.screen_bound.trans h.toPrecision.cut) P.Hpos

theorem prefix_screen {j : ℕ} (a : u ≤ j) :
    P.screenLoss c k * P.d.H ≤ ε*j :=
  h.screen_bound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) h.pos.le)

omit h in
theorem screen_nonneg : 0 ≤ P.screenLoss c k := by
  have := P.joint_nonneg c
  have := P.Hpos
  unfold screenLoss
  positivity

#print axioms Precision.pair_cost
#print axioms screen_small
end Accurate
end Plan

end Cut.MixWeight
