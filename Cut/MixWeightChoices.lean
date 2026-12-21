import Cut.MixWeightSetup

/-! Numerical choices in order of dependence. The first
quantities require only the supply and degree bounds. The
offset fraction is chosen after the shortest tested prefix
is known to be at least one q-th of the tree. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


variable {H : ℤ} {q l d : ℕ} {α τ δ ε ω : ℝ}

theorem supply_slack (p : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ H : ℤ, ∀ l : ℕ, H ≤ (p : ℤ)*l → 2*α*H ≤ (l : ℝ) := by
  let a := 1/(2*((p : ℝ)+1))
  have g : 0 < 2*((p : ℝ)+1) := by positivity
  refine ⟨a,by unfold a; positivity,(div_le_iff₀ g).mpr (by
    linarith only [Nat.cast_nonneg (α := ℝ) p]),?_⟩
  intro H l t
  have v : (H : ℝ) ≤ p*(l : ℝ) := by exact_mod_cast t
  unfold a
  field_simp
  linarith only [v,Nat.cast_nonneg (α := ℝ) l]

theorem windows_rate (d : ℕ) (h : 0 < α) {η : ℝ} (p : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ η ∧ 384*d*τ ≤ α^2 := by
  let τ := min η (α^2/(384*d+1))
  have t : 0 < τ := by unfold τ; positivity
  have a := (le_div_iff₀ (by positivity : 0 < 384*(d : ℝ)+1)).mp
    (show τ ≤ α^2/(384*d+1) from min_le_right _ _)
  exact ⟨τ,t,min_le_left _ _,by linarith only [a,t]⟩

theorem precision_rate (h : 0 < α) (p : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ 30000*ε ≤ 1 ∧ 10000*ε ≤ α ∧ 180000*ε ≤ δ/2 := by
  let ε := min (1/30000 : ℝ) (min (α/10000) (δ/360000))
  have t : 0 < ε := by unfold ε; positivity
  have b : ε ≤ 1/30000 := min_le_left _ _
  have g : ε ≤ α/10000 := (min_le_right _ _).trans (min_le_left _ _)
  have e : ε ≤ δ/360000 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨ε,t,by linarith only [b],by linarith only [g],by linarith only [e]⟩

def frequency (ε : ℝ) (q : ℕ) := ε/(2*(q+1))

theorem frequency_bounds (p : 0 < ε) (q : ℕ) :
    0 < frequency ε q ∧ frequency ε q ≤ ε ∧ 2*frequency ε q*q ≤ ε := by
  have d : 0 < 2*((q : ℝ)+1) := by positivity
  unfold frequency
  refine ⟨by positivity, (div_le_iff₀ d).mpr ?_,?_⟩
  · linarith only [p,mul_nonneg p.le (Nat.cast_nonneg q)]
  field_simp
  linarith only [p]

#print axioms supply_slack
#print axioms windows_rate
#print axioms precision_rate
#print axioms frequency_bounds

end Cut.MixWeight
