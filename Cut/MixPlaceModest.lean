import Cut.MixMarkBurden
import Cut.MixMarkAccounts
import Cut.MixWeightSetup

/-!
Choose the two mark probabilities after fixing the exchange
and window fractions. Their bounds work for either arity and
do not involve the spacing or degree bounds of the opening.
-/

namespace Cut.MixPlace
open MixMark MixMenu MixWeight MixDiffuse
open scoped Classical
noncomputable section

def overhead (r : ℕ) := ((incidence r:ℝ)*12)*131072*((r:ℝ)+1)^3

structure Modest {r : ℕ} (c : Rates (width r)) (α τ : ℝ) : Prop where
  limited : Limited c
  thin : (c.θ+c.ψ)*(width r:ℝ) ≤ α/48
  budget : (c.θ+c.ψ)*overhead r ≤ τ/60000

theorem modest (r : ℕ) {α τ : ℝ} (pos : 0 < α) (step : 0 < τ) :
    ∃ c : Rates (width r), Modest c α τ := by
  have h : 0 ≤ overhead r := by unfold overhead; positivity
  let ξ := min (α/48) ((τ/60000)/(overhead r+1))
  have p : 0 < ξ := by unfold ξ; positivity
  obtain ⟨ψ,hψ,s,_,lim⟩ := limit_rate r 0 p p
  refine ⟨rates hψ s,lim,(thin hψ s).1.trans (min_le_left _ _),?_⟩
  have a : amplitude r 0 ξ ≤ ξ/(2*((width r:ℝ)+1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have w : amplitude r 0 ξ + ψ ≤ ξ := by
    have le := (le_div_iff₀ (by positivity : 0 < 2*((width r:ℝ)+1))).mp a
    linarith only [s,le,mul_nonneg (hψ.le.trans s) (Nat.cast_nonneg (α := ℝ) (width r))]
  exact (mul_le_mul w (le_add_of_nonneg_right zero_le_one) h p.le).trans
    ((le_div_iff₀ (by positivity : 0 < overhead r+1)).mp (min_le_right _ _))

variable {path : Bool} {M K : ℤ} {r : ℕ} {c : Rates (width r)} {α τ : ℝ}

theorem stretch (path : Bool) (s : Scale M K r) :
    (M:ℝ)^(arity path-1) ≤ ((r:ℝ)+1)^3*amount path K.toNat := by
  have h := s.size
  have l := s.small
  have e : (M : ℝ) = M.toNat := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ M)).symm
  have hp : (0 : ℝ) ≤ M := by rw [e]; positivity
  have high : (M:ℝ) ≤ ((r:ℝ)+1)*(K.toNat+1:ℝ) := by
    rw [e]
    have := s.enough
    exact_mod_cast (show M.toNat ≤ (r+1)*(K.toNat+1) by
      rw [add_mul,mul_add,one_mul,mul_one]; omega)
  apply le_trans (pow_le_pow_left₀ hp high (arity path-1))
  rw [mul_pow,amount]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by simp) (by cases path <;> decide)

#print axioms modest

end
end Cut.MixPlace
