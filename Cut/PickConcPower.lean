import Cut.PickConcFinite
import Mathlib.Data.Real.Sqrt

/-!
For polynomially many tests the exponential price is bounded by an
arbitrarily small power. The power is presented by an integer a and
a real t with t^a at least H, so no logarithms are needed.
-/

namespace Cut.Pick

open Finset
noncomputable section

open Real

variable {a k : ℕ} {B H t U : ℝ}

theorem poly_exp (b : 0 ≤ B) (big : 1 ≤ t) (scale : H ≤ t^a) (pos : 0 ≤ H) (k : ℕ) :
    2*(B*H^k) ≤ exp (((a*k+1:ℕ):ℝ)*((2*B+1)*t)) := by
  let z := (2*B+1)*t
  have large : 2*B ≤ exp z := by
    apply le_trans _ (add_one_le_exp _)
    unfold z
    nlinarith
  have high : t ≤ exp z := by
    apply le_trans _ (add_one_le_exp _)
    unfold z
    nlinarith
  rw [exp_nat_mul,pow_succ',← mul_assoc]
  refine mul_le_mul large ?_ (pow_nonneg pos _) (exp_pos _).le
  exact (pow_le_pow_left₀ pos scale k).trans
    ((pow_mul t a k).ge.trans (pow_le_pow_left₀ (by linarith) high _))

theorem sqrt_cost {m : ℕ} {M C : ℝ} (pos : 0 < H) (len : (m:ℝ) ≤ U*H) :
    ((m:ℝ)*(H.sqrt⁻¹*C)^2+M)/H.sqrt⁻¹ ≤ (U*C^2+M)*H.sqrt := by
  rw [div_inv_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply add_le_add_right
  rw [mul_pow,inv_pow,sq_sqrt pos.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ pos).mpr len) (sq_nonneg _)

variable {A J : Type*} {m : ℕ} {r C M : ℝ} (p : ℕ → A → Law A)
    (s : Finset J) (valid : ℕ → A → Prop) (f : ℕ → A → J → ℝ) (x₀ : A)
    (start : valid 0 x₀)
    (keep : ∀ i < m, ∀ x, valid i x → ∀ y ∈ (p i x).supp, valid (i+1) y)
    (mean : ∀ i < m, ∀ x, valid i x → ∀ j ∈ s,
      (p i x).avg (fun y => f (i+1) y j) = f i x j)
    (jump : ∀ i < m, ∀ x, valid i x → ∀ y ∈ (p i x).supp,
      ∀ j ∈ s, |f (i+1) y j - f i x j| ≤ C)

include start keep mean jump

theorem concentrate_power (pos : 0 < H) (len : (m:ℝ) ≤ U*H)
    (num : (s.card:ℝ) ≤ B*H^k) (b : 0 ≤ B)
    (big : 1 ≤ t) (scale : H ≤ t^a) :
    ∃ y, valid m y ∧ ∀ j ∈ s,
      |f m y j - f 0 x₀ j| ≤ (U*C^2+((a*k+1:ℕ):ℝ)*((2*B+1)*t))*H.sqrt := by
  have cap := (mul_le_mul_of_nonneg_left num (by norm_num : (0:ℝ) ≤ 2)).trans
    (poly_exp b big scale pos.le k)
  obtain ⟨y,hy,h⟩ := concentrate p s valid f x₀ start keep mean jump
    (show 0 < H.sqrt⁻¹ by positivity) cap
  exact ⟨y,hy,fun j hj => (h j hj).trans (sqrt_cost pos len)⟩

#print axioms concentrate_power

end
end Cut.Pick
