import Cut.Coefficient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! The limiting constant in the uniform family of spider bounds. -/
namespace Cut.Spider
open Filter Topology Real

noncomputable def theta (m : ℕ) := angle (m+2) / 2

theorem theta_zero : Tendsto theta atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall ?_⟩
  · have h := (tendsto_add_atTop_iff_nat 2).mpr
      (tendsto_const_div_atTop_nhds_zero_nat (π/2))
    refine h.congr (fun m => ?_)
    exact div_right_comm π 2 (↑(m+2:ℕ))
  · intro m
    change 0 < angle (m+2) / 2
    unfold angle
    positivity

theorem coefficient_eq (m : ℕ) :
    coefficient m =
      π^2 * ((theta m)⁻¹ * sin (theta m))^2 *
        (1 - 2 / ((m+2 : ℕ):ℝ)) * (1 - 3 / ((m+2 : ℕ):ℝ)) /
        (2 * (gap (m+2) + 6)) := by
  unfold coefficient
  congr 1
  rw [gap_sin]
  unfold theta angle
  push_cast
  field_simp
  ring

theorem coefficient_limit : Tendsto coefficient atTop (𝓝 (π^2 / 12)) := by
  have hs : Tendsto (fun t : ℝ => t⁻¹ * sin t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hasDerivAt_sin 0).tendsto_slope_zero_right
  have hr := hs.comp theta_zero
  have ho : Tendsto (fun m : ℕ => gap (m+2)) atTop (𝓝 0) := by
    have hu := (continuous_sin.tendsto 0).comp
      (tendsto_nhds_of_tendsto_nhdsWithin theta_zero)
    simpa only [gap_sin,theta,Function.comp_def,sin_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero] using (hu.pow 2).const_mul 4
  have hx (x : ℝ) : Tendsto (fun m : ℕ => 1 - x / ((m+2 : ℕ):ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_add_atTop_iff_nat 2).mpr
      (tendsto_const_div_atTop_nhds_zero_nat x)).const_sub 1
  have hl := (((hr.pow 2).const_mul (π^2)).mul (hx 2)).mul (hx 3)
  have he := hl.div ((ho.add_const 6).const_mul 2) (by norm_num)
  simp_rw [funext coefficient_eq]
  norm_num [Function.comp_def] at he
  push_cast
  exact he

end Cut.Spider

#print axioms Cut.Spider.coefficient_limit
