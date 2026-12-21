import Cut.MixWeightRows

/-! Marginal estimates for the component lists after discarding
internal collisions. The component size bound is needed only for
the additive cost of that screen. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def Bounded (k : ℕ) :=
  ∀ i, (P.block i).card ≤ k ∧ (P.arcs i).card ≤ k

def screenLoss (c : ℝ) (k : ℕ) :=
  ((k : ℝ)^2 + (k : ℝ)^2) * (P.d.H*P.jointCost c)

theorem screen_bound {k : ℕ} (size : P.Bounded k) (c : ℝ) (i : C) :
    P.screenCost c i ≤ P.screenLoss c k := by
  have t := P.d.h
  have g := P.joint_nonneg c
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (size i).1) _)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (size i).2) _)

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem row_labels (j : ℤ) :
    ∑ x, P.weight (P.L.comp x) (P.labelEvent x j) ≤
      Fintype.card V/(P.d.H : ℝ) - labelLoss P.D j + Fintype.card V*P.increase := by
  apply le_trans _ (P.labels j)
  exact sum_le_sum fun _ _ => P.weight_le _ _

theorem row_lengths (j : ℤ) :
    ∑ g ∈ P.s, P.weight (P.L.comp g.left) (P.edgeEvent g j) ≤
      P.d.upper P.ω - stepLoss P.D (hit j) + P.s.card*(4*P.increase) := by
  apply le_trans _ (P.lengths j)
  exact sum_le_sum fun _ _ => P.weight_le _ _

theorem row_pending (j : ℤ) :
    ∑ w, P.weight (P.L.comp (P.first w)) (P.pendingEvent w j) ≤ P.D.mark j := by
  apply le_trans _ (P.pending_mark j)
  exact sum_le_sum fun _ _ => P.weight_le _ _

variable {c : ℝ} {k : ℕ} (b : Rate P.d P.D (Fintype.card W) c) (size : P.Bounded k)
include b size

theorem row_upper (i : C) (F : Result V W → Prop) :
    MixMenu.prob P.repaired F ≤ P.weight i F + P.screenLoss c k :=
  (P.weight_lower b i F).trans (add_le_add le_rfl (P.screen_bound size c i))

theorem row_parents (T : ℤ → Prop) (s : Finset ℤ)
    (incl : ∀ i ∈ P.fixed.labels, T i → i ∈ s) :
    honestMarks P.D T - Fintype.card W * (P.budget s.card + P.screenLoss c k) ≤
      ∑ w, P.weight (P.L.comp (P.first w)) (P.afterPending w T) := by
  have t := sum_le_sum (s := (univ : Finset W))
    (fun w _ => P.row_upper b size (P.L.comp (P.first w)) (P.afterPending w T))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at t
  rw [mul_add,← sub_sub]
  exact sub_le_iff_le_add.mpr ((P.pending_lower T s incl).trans t)

theorem row_high {r : ℤ} (pos : 0 ≤ r) (room : r+P.d.R < P.d.H)
    (hi : 4*(P.d.H-1) < 5*(P.d.H-r)) :
    (r : ℝ)*(P.d.p.beta P.d.H - P.d.err P.ω) - P.d.R*P.d.p.beta P.d.H -
      P.s.card*(2*P.lossCost r + P.screenLoss c k) ≤
        ∑ g ∈ P.s, P.weight (P.L.comp g.left) (P.newHigh r g) := by
  have t := sum_le_sum (s := P.s)
    (fun g _ => P.row_upper b size (P.L.comp g.left) (P.newHigh r g))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at t
  rw [mul_add (P.s.card : ℝ),← sub_sub]
  exact sub_le_iff_le_add.mpr ((P.prefix_cost pos room hi).trans t)

#print axioms row_high
#print axioms row_parents
end Plan

end Cut.MixWeight
