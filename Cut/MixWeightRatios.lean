import Cut.MixWeightPrecision

/-! Cardinality bounds and a uniform error for the interval
average, using the exact number of regular edges. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


theorem Case.factor_nonneg {T : Case} (v : T.Valid) : 0 ≤ T.factor := by
  have := Case.positive v
  have := T.coeff.1
  have := T.coeff.2
  unfold factor Deal.charge
  positivity

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable {P : Plan V J C W path} {ε c : ℝ} {u k : ℕ}

theorem Hpos (P : Plan V J C W path) : 0 < (P.d.H : ℝ) := by exact_mod_cast P.d.h

theorem window_count (P : Plan V J C W path) : Fintype.card W ≤ Fintype.card V :=
  Fintype.card_le_of_injective P.first (fun _ _ h => (P.U.inj h).1)

theorem beta_card (P : Plan V J C W path) :
    P.d.p.beta P.d.H = P.s.card / (P.d.H : ℝ) := by
  have e : P.s.card = P.d.p.list.length := by
    simpa using (Layout.Regular.laws P.L P.regular).length_eq
  rw [Scheme.beta,e]

namespace Precision
variable (h : P.Precision ε u)
include h

theorem tiny' : ε ≤ 1 := by linarith only [h.tiny]

theorem cut : ε*u ≤ ε*P.d.H :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast h.room) h.pos.le

theorem order : (Fintype.card V : ℝ) ≤ 2*P.d.H :=
  h.vertices.trans (mul_le_mul_of_nonneg_right (by linarith only [h.tiny']) P.Hpos.le)

theorem windows : (Fintype.card W : ℝ) ≤ 2*P.d.H :=
  (Nat.cast_le.mpr P.window_count).trans h.order

theorem count : (P.s.card : ℝ) ≤ 2*P.d.H :=
  h.edges.2.trans (mul_le_mul_of_nonneg_right (by linarith only [h.tiny']) P.Hpos.le)

theorem beta : 1-ε ≤ P.d.p.beta P.d.H ∧ P.d.p.beta P.d.H ≤ 2 := by
  rw [P.beta_card]
  exact ⟨(le_div_iff₀ P.Hpos).mpr h.edges.1,(div_le_iff₀ P.Hpos).mpr h.count⟩

theorem dev : P.d.p.deviation P.d.H ≤ 2*P.d.p.T.factor :=
  (P.d.val.deviation P.d.h).trans
    (mul_le_mul_of_nonneg_right h.beta.2 (Case.factor_nonneg P.d.val.ok))

theorem offset : 5*P.d.p.beta P.d.H*P.ω ≤ 10*ε := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.beta.2] : 5*P.d.p.beta P.d.H ≤ 10) P.nonneg)
  exact mul_le_mul_of_nonneg_left h.small (by norm_num)

theorem upper : P.d.upper P.ω ≤ 1+12*ε := by
  have t : P.d.p.beta P.d.H ≤ 1+ε := by
    rw [P.beta_card]
    exact (div_le_iff₀ P.Hpos).mpr h.edges.2
  have v : (P.d.p.beta P.d.H + 4*P.d.p.deviation P.d.H)/span P.d.R ≤ ε :=
    (div_le_iff₀ (span_pos P.d.r)).mpr (by linarith only [h.beta.2,h.dev,h.resolution])
  unfold Draw.upper
  linarith only [t,v,h.offset]

theorem lower : 1-12*ε ≤ P.d.p.beta P.d.H - P.d.err P.ω := by
  have v : 2*P.d.p.deviation P.d.H/span P.d.R ≤ ε :=
    (div_le_iff₀ (span_pos P.d.r)).mpr (by
      linarith only [h.dev,h.resolution,Case.factor_nonneg P.d.val.ok])
  unfold Draw.err
  linarith only [h.beta.1,v,h.offset]

#print axioms upper
#print axioms lower
end Precision
end Plan

end Cut.MixWeight
