import Cut.MixWeightGroupCaps

/-! Sufficient constants for both types of window, independent
of the number of components. Use the same rate in the pair
and screen estimates. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


variable {d : Draw} {path : Bool} {D : Reserve path} {n : ℕ} {τ ω γ : ℝ}

def constant (τ ω : ℝ) := 2+3/τ+1/ω

theorem standard_rate (t : 0 < τ) (w : 0 < ω)
    (many : τ*d.H ≤ (n : ℝ)) (noise : ω*d.H ≤ (d.R : ℝ)) (marks : ∀ a, D.mark a ≤ 1) :
    Rate d D n (constant τ ω) := by
  have hp : 0 < (d.H : ℝ) := by exact_mod_cast d.h
  have np := (mul_pos t hp).trans_le many
  have e : 0 ≤ 3/τ := by positivity
  have f : 0 ≤ 1/ω := by positivity
  apply Rate.of_ratios (Nat.cast_pos.mp np) _ marks
  · have g := mul_le_mul_of_nonneg_left many e
    have m : 3/τ*(τ*d.H) = 3*d.H := by field_simp
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (by unfold constant; linarith : 3/τ ≤ constant τ ω) np.le)
    linarith only [g,m]
  · have g := mul_le_mul_of_nonneg_left noise f
    have m : 1/ω*(ω*d.H) = (d.H : ℝ) := by field_simp
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (by unfold constant; linarith : 1/ω ≤ constant τ ω) (span_pos d.r).le)
    unfold span
    linarith only [g,m,f]
  unfold constant
  linarith only [e,f]

def standard_correction (valid : D.Valid d.H (γ/((d.H : ℝ)-1)^(arity path-1)))
    (enough : 12 ≤ d.R) (short : d.R < d.H)
    (many : τ*d.H ≤ (n : ℝ)) (pos : 0 < τ) (g : 0 ≤ γ)
    (small : 30000*γ ≤ τ) : Correction d D n :=
  Correction.of_ratios valid enough short many pos g (by
    cases path <;> norm_num [arity] <;> linarith only [small,g])

#print axioms standard_rate
#print axioms standard_correction

end Cut.MixWeight
