import Cut.MixMarkLibrary
import Cut.MixWeightCorrection

/-!
When the number of windows is at least one per t positions, a
single rate bound suffices at both arities and at every later size.
-/

namespace Cut.MixMark
open MixWeight MixMenu MixDiffuse
open scoped Classical
noncomputable section

def expense (r t : ℕ) : ℝ :=
  (incidence r:ℝ)*12 * (6*131072) * (5:ℝ)^4 * t * ((r:ℝ)+1)^3

variable {path : Bool} {M K : ℤ} {r t n : ℕ} {a : ℝ}

theorem growth (path : Bool) (s : Scale M K r)
    (many : M+1 ≤ (t:ℤ)*n) :
    (5*((M:ℝ)+1))^arity path ≤
      (5:ℝ)^4 * t * ((r:ℝ)+1)^3 * (n * amount path K.toNat) := by
  have k := s.size
  have h := s.small
  have pos : 0 < (M:ℝ)+1 := by exact_mod_cast (show 0 < M+1 by omega)
  have a : (M:ℝ)+1 ≤ (t:ℝ)*n := by exact_mod_cast many
  have b : (M:ℝ)+1 ≤ ((r:ℝ)+1)*(K.toNat+1:ℝ) := by
    have e : M.toNat+1 ≤ (r+1)*(K.toNat+1) := by
      have := s.enough
      rw [add_mul,mul_add,one_mul,mul_one]
      omega
    have eq : (M:ℝ) = M.toNat := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ M)).symm
    rw [eq]
    exact_mod_cast e
  have p := mul_le_mul a
    (pow_le_pow_left₀ pos.le b (arity path-1)) (by positivity) (by positivity)
  have j : 1 ≤ arity path ∧ arity path ≤ 4 := by cases path <;> decide
  have y := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) j.2) p
    (by positivity) (by positivity)
  have last : ((r:ℝ)+1)^(arity path-1) ≤ ((r:ℝ)+1)^3 :=
    pow_le_pow_right₀ (by simp) (by omega)
  rw [mul_pow,show ((M:ℝ)+1)^arity path = ((M:ℝ)+1)*((M:ℝ)+1)^(arity path-1) from by
    rw [← pow_succ',Nat.sub_add_cancel j.1]]
  apply y.trans
  rw [mul_pow]
  unfold amount
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left last (by positivity : 0 ≤ (5:ℝ)^4*t))
      (by positivity : 0 ≤ (n:ℝ)*((K.toNat:ℝ)+1)^(arity path-1)))
  exact le_of_eq (by ring)

theorem price (path : Bool) (s : Scale M K r) (many : M+1 ≤ (t:ℤ)*n)
    (pos : 0 ≤ a) (low : a*expense r t ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ a*((incidence r:ℝ)*12) ≤ B*amount path K.toNat ∧
      6*(131072*B) ≤ n*(1/(5*(((M+1:ℤ):ℝ))))^arity path := by
  have ap : 0 < amount path K.toNat := by unfold amount; positivity
  have k := s.size
  have h := s.small
  have mp : 0 < (M:ℝ)+1 := by exact_mod_cast (show 0 < M+1 by omega)
  let c := a*((incidence r:ℝ)*12)
  have cp : 0 ≤ c := by unfold c; positivity
  refine ⟨c/amount path K.toNat,by positivity,le_of_eq (div_mul_cancel₀ _ ap.ne').symm,?_⟩
  have l := mul_le_mul_of_nonneg_left (growth path s many)
    (show (0:ℝ) ≤ 6*131072*c by positivity)
  have cap := mul_le_mul_of_nonneg_right low (show 0 ≤ (n:ℝ)*amount path K.toNat by positivity)
  rw [one_mul] at cap
  push_cast
  conv_rhs => rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ap
  calc
    _ = 6*131072*c * (5*((M:ℝ)+1))^arity path := by field_simp
    _ ≤ _ := l.trans (le_trans (le_of_eq (by unfold c expense; ring)) cap)

#print axioms price

end
end Cut.MixMark
