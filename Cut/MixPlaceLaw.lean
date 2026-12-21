import Cut.MixPlaceModest

/-!
For the chosen probabilities a single signed array supplies
the exact marginals and the pointwise bound for every window.
-/

namespace Cut.MixPlace
open MixMark MixMenu MixWeight MixDiffuse
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} {c : Rates (width r)} {α τ : ℝ}

theorem Modest.measure (h : Modest c α τ) (p : Library path M K r) (step : 0 < τ) :
    ∃ z, (p.measure c z).Valid (M+1)
      ((τ/60000)/(((M+1:ℤ):ℝ)-1)^(arity path-1)) ∧ ∀ a, (p.measure c z).mark a ≤ 1 := by
  let v := (M:ℝ)^(arity path-1)
  have size := p.scale.size
  have sm := p.scale.small
  have hp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have vp : 0 < v := by unfold v; positivity
  let B := (τ/60000)/v/131072
  have bp : 0 ≤ B := by unfold B; positivity
  have cp := c.pos.trans_le c.order
  have sp := c.pos
  have left : 0 ≤ (c.θ+c.ψ)*((incidence r:ℝ)*12)*131072 := by positivity
  have m := mul_le_mul_of_nonneg_left (stretch path p.scale) left
  have t := mul_le_mul_of_nonneg_right h.budget (show 0 ≤ amount path K.toNat by
    unfold amount; positivity)
  have price : (c.θ+c.ψ)*((incidence r:ℝ)*12) ≤ B*amount path K.toNat := by
    apply le_of_mul_le_mul_right _ (show 0 < v*131072 by positivity)
    rw [show B*amount path K.toNat*(v*131072) = τ/60000*amount path K.toNat by
      unfold B; field_simp]
    unfold overhead at t
    change _ * v ≤ _ at m
    linarith only [m,t]
  obtain ⟨z,ok⟩ := p.weight c bp price
  refine ⟨z,?_,fun a => (p.anchor_freq c z a).trans_le (prob_bounds _ _).2⟩
  have e : 131072*B = (τ/60000)/(((M+1:ℤ):ℝ)-1)^(arity path-1) := by
    push_cast
    rw [add_sub_cancel_right]
    exact mul_div_cancel₀ _ (by norm_num : (131072:ℝ) ≠ 0)
  rw [← e]
  exact ok

#print axioms Modest.measure

end
end Cut.MixPlace
