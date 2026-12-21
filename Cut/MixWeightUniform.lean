import Cut.MixWeightScale

/-! Uniform exchange constants. These bounds allow the mobile
degrees of the two supplied vertex types to be left as parameters. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


namespace Case
variable {T : Case} (v : T.Valid)
include v

theorem uniform_coeff : T.e ≤ 6*T.det ∧ T.b ≤ 6*T.det ∧
    T.e*T.I.charge + T.b*T.II.charge ≤ 399*T.det := by
  cases T with
  | forest d =>
    have : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d from v)
    simp only [e,b,det,I,II,Deal.charge,Nat.cast_one]
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  | path => norm_num [e,b,det,I,II,Deal.charge]
  | copy d =>
    have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from v)
    simp only [e,b,det,I,II,Deal.charge,Nat.cast_one]
    exact ⟨by linarith,by linarith,by linarith⟩

theorem uniform_mass (s : ℕ) : T.massI s ≤ 6*s ∧ T.massII s ≤ 6*s := by
  have t := uniform_coeff v
  have h := positive v
  rw [massI,massII,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ h,div_le_iff₀ h]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left t.1 (Nat.cast_nonneg s)],
    by linarith only [mul_le_mul_of_nonneg_left t.2.1 (Nat.cast_nonneg s)]⟩

theorem uniform_factor : T.factor ≤ 400 := by
  have h := positive v
  rw [factor,div_mul_eq_mul_div,div_mul_eq_mul_div,add_assoc,← add_div]
  have f := (div_le_iff₀ h).mpr (uniform_coeff v).2.2
  linarith only [f]

theorem resolution {R : ℤ} {ε : ℝ} (t : 3202 ≤ ε*span R) :
    2+8*T.factor ≤ ε*span R := by linarith only [uniform_factor v,t]

#print axioms uniform_factor
#print axioms uniform_mass
end Case

end Cut.MixWeight
