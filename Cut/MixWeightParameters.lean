import Cut.MixWeightActual

/-! Explicit sufficient constants for the pending-window and joint
estimates. The common constant may depend on the offset and window
fractions. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {path : Bool} {d : Draw} {D : Reserve path} {n : ℕ}

theorem Rate.of_ratios {c ξ : ℝ} (many : 0 < n) (pos : 3/2 ≤ c)
    (marks : ∀ a, D.mark a ≤ ξ) (win : 3*ξ*d.H ≤ c*n) (noise : (d.H : ℝ) ≤ c*span d.R) :
    Rate d D n c := by
  have h : 0 < (d.H : ℝ) := by exact_mod_cast d.h
  have m : (0 : ℝ) < n := by exact_mod_cast many
  refine ⟨by linarith,?_,?_,?_⟩
  · rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right pos h.le
  · intro a
    rw [div_mul_eq_mul_div,div_le_div_iff₀ m h]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (marks a)
      (by norm_num : (0 : ℝ) ≤ 3)) h.le).trans win
  rw [div_le_div_iff₀ (span_pos d.r) h,one_mul]
  exact noise

theorem sufficient_room {H : ℤ} {γ τ : ℝ} (k : ℕ) (kpos : 0 < k)
    (h : 2 ≤ H) (g : 0 ≤ γ) (many : τ*H ≤ (n : ℝ))
    (small : 6*γ*5^k*2^(k-1) ≤ τ) :
    6*(γ/((H : ℝ)-1)^(k-1)) ≤ n*(1/(5*(H : ℝ)))^k := by
  have t : (2 : ℝ) ≤ H := by exact_mod_cast h
  have u : 0 < (H : ℝ) := by linarith
  have v : 0 < (H : ℝ)-1 := by linarith
  rw [← mul_div_assoc,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),mul_pow]
  have z : (H : ℝ)^k = H*(H : ℝ)^(k-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel kpos,pow_succ']
  have a : (H : ℝ)^(k-1) ≤ (2*((H : ℝ)-1))^(k-1) :=
    pow_le_pow_left₀ u.le (by linarith) _
  calc
    _ = 6*γ*5^k*H*(H : ℝ)^(k-1) := by rw [z]; ring
    _ ≤ 6*γ*5^k*H*(2*((H : ℝ)-1))^(k-1) :=
      mul_le_mul_of_nonneg_left a (by positivity)
    _ = (6*γ*5^k*2^(k-1))*H*((H : ℝ)-1)^(k-1) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right small u.le).trans many) (by positivity)

def Correction.of_ratios {γ τ : ℝ}
    (valid : D.Valid d.H (γ/((d.H : ℝ)-1)^(arity path-1)))
    (enough : 12 ≤ d.R) (short : d.R < d.H)
    (many : τ*d.H ≤ (n : ℝ)) (pos : 0 < τ) (g : 0 ≤ γ)
    (small : 6*γ*5^arity path*2^(arity path-1) ≤ τ) : Correction d D n where
  bound := γ/((d.H : ℝ)-1)^(arity path-1)
  valid := valid
  enough := enough
  short := short
  many := by
    have := d.h
    have t : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) many
    exact_mod_cast t
  room := sufficient_room _ (by cases path <;> decide) (by omega) g many small

#print axioms Rate.of_ratios
#print axioms Correction.of_ratios

end Cut.MixWeight
