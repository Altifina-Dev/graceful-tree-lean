import Cut.PickConcLaw
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
The one-step exponential estimate for a finite distribution. For
large exponents the pointwise bound already suffices. For small
exponents the linear term in the Taylor bound averages to zero.
-/

namespace Cut.Pick

open Finset
noncomputable section

open Real

variable {A J : Type*} {p : Law A} {r C x : ℝ} {f : A → ℝ}

theorem Law.avg_exp (mean : p.avg f = 0) (bound : ∀ a ∈ p.supp, |f a| ≤ C) :
    p.avg (fun a => exp (f a)) ≤ exp (C^2) := by
  by_cases h : C ≤ 1
  · have aux : p.avg (fun a => exp (f a)) ≤ p.avg (fun a => f a + (C^2+1)) := by
      apply p.avg_mono
      intro a ha
      have hh := bound a ha
      have eq := (abs_le.mp (abs_exp_sub_one_sub_id_le (hh.trans h))).2
      have le := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at le
      linarith
    rw [p.avg_add,mean,p.avg_const,zero_add] at aux
    exact aux.trans (add_one_le_exp _)
  apply p.avg_le
  intro a ha
  have hh := (le_abs_self _).trans (bound a ha)
  exact exp_le_exp.mpr (hh.trans (by nlinarith))

theorem Law.avg_exp_shift (mean : p.avg f = x) (bound : ∀ a ∈ p.supp, |f a-x| ≤ C)
    (r b : ℝ) :
    p.avg (fun a => exp (r*(f a-b))) ≤ exp ((r*C)^2)*exp (r*(x-b)) := by
  let d (a : A) := r*(f a-x)
  have zero : p.avg d = 0 := by
    unfold d
    rw [p.avg_const_mul,p.avg_sub,p.avg_const,mean,sub_self,mul_zero]
  have small : ∀ a ∈ p.supp, |d a| ≤ |r| * C := by
    intro a ha
    unfold d
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bound a ha) (abs_nonneg _)
  have step := Law.avg_exp zero small
  rw [mul_pow,sq_abs,← mul_pow] at step
  calc
    _ = p.avg (fun a => exp (d a)*exp (r*(x-b))) := by
      apply p.avg_congr
      intro a _
      rw [← exp_add]
      apply congrArg exp
      unfold d
      ring
    _ ≤ _ := by
      rw [p.avg_mul]
      exact mul_le_mul_of_nonneg_right step (exp_pos _).le

def lights (r x b : ℝ) := exp (r*(x-b)) + exp ((-r)*(x-b))

theorem lights_pos (r x b : ℝ) : 0 < lights r x b :=
  add_pos (exp_pos _) (exp_pos _)

theorem lights_abs (r x b : ℝ) : exp (r*|x-b|) ≤ lights r x b := by
  unfold lights
  rcases le_total b x with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos (sub_nonpos.mpr le),mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

theorem Law.avg_lights (mean : p.avg f = x) (bound : ∀ a ∈ p.supp, |f a-x| ≤ C)
    (r b : ℝ) :
    p.avg (fun a => lights r (f a) b) ≤ exp ((r*C)^2)*lights r x b := by
  have neg := Law.avg_exp_shift mean bound (-r) b
  rw [neg_mul,neg_sq] at neg
  unfold lights
  rw [p.avg_add,mul_add]
  exact add_le_add (Law.avg_exp_shift mean bound r b) neg

#print axioms Law.avg_lights

end
end Cut.Pick
