import Cut.MixWeightPairCosts

/-! Estimates for a prefix at least as large as u. No upper
bound on the component order enters the coefficient of ε. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable {P : Plan V J C W path} {ε c : ℝ} {u k : ℕ}

namespace Accurate
variable (h : P.Accurate ε u k c)
include h

theorem high_error {j : ℕ} (a : u ≤ j) :
    P.s.card*(2*P.lossCost j + P.screenLoss c k) ≤ 542*(ε*j) := by
  apply le_trans (mul_le_mul_of_nonneg_right h.toPrecision.count
    (add_nonneg (mul_nonneg (by norm_num) (P.loss_nonneg _)) screen_nonneg))
  linarith only [h.toPrecision.lost a,h.prefix_screen a]

theorem parent_error {j : ℕ} (a : u ≤ j) :
    Fintype.card W*(P.budget (P.strip j).card + P.screenLoss c k) ≤ 258*(ε*j) := by
  apply le_trans (mul_le_mul_of_nonneg_right h.toPrecision.windows
    (add_nonneg (P.budget_nonneg _) screen_nonneg))
  linarith only [h.toPrecision.strip_budget a,h.prefix_screen a]

theorem volume_error :
    Fintype.card W*(P.repairCost + P.screenLoss c k) ≤ 190*(ε*P.d.H) := by
  apply le_trans (mul_le_mul_of_nonneg_right h.toPrecision.windows
    (add_nonneg (P.budget_nonneg _) screen_nonneg))
  have repair := h.toPrecision.repair
  unfold repairCost at repair
  linarith only [mul_le_mul_of_nonneg_right repair P.Hpos.le,
    mul_le_mul_of_nonneg_right h.screen_small P.Hpos.le]

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem unit (i : C) :
    1-ε ≤ ∑ z ∈ P.rows i, P.repaired.mass z :=
  le_trans (sub_le_sub_left ((P.screen_bound h.size c i).trans h.screen_small) _)
    (P.weight_sum h.rate i).1

theorem volume :
    P.D.total - 190*(ε*P.d.H) ≤
      ∑ w, P.weight (P.L.comp (P.first w)) (fun z => z.pending w = true) := by
  have t := P.row_parents h.rate h.size (fun _ => True) P.fixed.labels (fun _ h _ => h)
  have e (w : W) : P.afterPending w (fun _ => True) = fun z => z.pending w = true := by
    funext z
    simp [afterPending]
  simp only [e,honestMarks,MixMenu.hit_true trivial] at t
  exact (sub_le_sub le_rfl h.volume_error).trans t

theorem parent {j : ℕ} (a : u ≤ j) :
    honestMarks P.D (fun x => path = false ∧ x < j) - 258*(ε*j) ≤
      ∑ w, P.weight (P.L.comp (P.first w))
        (P.afterPending w (fun x => path = false ∧ x < j)) := by
  apply le_trans (sub_le_sub le_rfl (h.parent_error a))
  exact P.row_parents h.rate h.size _ (P.strip j)
    (fun _ m e => mem_filter.mpr ⟨m,Or.inl e.2⟩)

theorem high {j : ℕ} (a : u ≤ j) (hi : 4*(P.d.H-1) < 5*(P.d.H-j)) :
    (j : ℝ) - 556*(ε*j) ≤ ∑ g ∈ P.s, P.weight (P.L.comp g.left) (P.newHigh j g) := by
  have room := P.fixed.short
  have := P.d.h
  apply le_trans _ (P.row_high h.rate h.size (by omega) (by omega) hi)
  have f := mul_le_mul_of_nonneg_left h.toPrecision.lower (Nat.cast_nonneg j)
  have t := mul_le_mul_of_nonneg_left h.toPrecision.beta.2
    (Int.cast_nonneg (R := ℝ) |>.mpr P.d.r)
  have r := h.radius.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) h.pos.le)
  rw [Int.cast_natCast]
  linarith only [h.high_error a,t,r,f]

#print axioms volume
#print axioms parent
#print axioms high
end Accurate
end Plan

end Cut.MixWeight
