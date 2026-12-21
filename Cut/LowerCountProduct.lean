import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The count incurs three relative losses. They come from the width,
the occupied positions and the number of admissible matchings in
a free pass. Taking each loss at most 1/(3a) suffices.
-/

namespace Cut.Count

open Real

variable {a d p t N s B M : ℕ}

private theorem fraction (hd : 1 ≤ d) (free : (d-1)*N ≤ d*(p*t)) :
    (1-1/(d:ℝ))*N ≤ (p:ℝ)*t := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  have eq : ((d:ℝ)-1)*N ≤ (d:ℝ)*(p*t) := by
    have cast : (((d-1:ℕ):ℝ))*N ≤ (d:ℝ)*(p*t) := by exact_mod_cast free
    simpa [Nat.cast_sub hd] using cast
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,mul_sub,mul_one,mul_one_div_cancel pos.ne']
  exact eq

private theorem product_loss (ha : 2 ≤ a) (eq : d = 3*a) :
    1-1/(a:ℝ) ≤ (1-1/(d:ℝ))^3 := by
  have low : (2:ℝ) ≤ a := by exact_mod_cast ha
  have pos : 0 < (a:ℝ) := by linarith
  have de : (d:ℝ) = 3*a := by exact_mod_cast eq
  have e : 1/(3*(a:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he : 1/(a:ℝ) = 3*(1/(3*(a:ℝ))) := by field_simp
  rw [de,he]
  have hm := mul_le_mul_of_nonneg_left e (sq_nonneg (1/(3*(a:ℝ))))
  linarith only [hm,sq_nonneg (1/(3*(a:ℝ)))]

theorem pass_log (ha : 2 ≤ a) (eq : d = 3*a) (hn : 0 < N) (hs : 1 ≤ s)
    (wide : (1-1/(d:ℝ))*log ((N:ℝ)*s) ≤ 2*log p)
    (free : (d-1)*N ≤ d*(p*t))
    (many : (1-1/(d:ℝ))*p*log p ≤ log B)
    (pos : 0 < B) (count : B^t ≤ M) :
    (1-1/(a:ℝ))*((N:ℝ)/2)*log ((N:ℝ)*s) ≤ log M := by
  let u := 1-1/(d:ℝ)
  have hd : 1 ≤ d := by omega
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hu : 0 ≤ u := sub_nonneg.mpr ((div_le_one dp).mpr (by exact_mod_cast hd))
  have large : 0 ≤ log ((N:ℝ)*s) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ N*s from Nat.mul_pos hn hs))
  have power : (B:ℝ)^t ≤ M := by exact_mod_cast count
  calc
    _ ≤ u^3*((N:ℝ)/2)*log ((N:ℝ)*s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (product_loss ha eq) (by positivity)) large
    _ = (u*N)*(u/2)*(u*log ((N:ℝ)*s)) := by ring
    _ ≤ ((p:ℝ)*t)*(u/2)*(2*log p) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (fraction hd free) (by positivity))
        wide (mul_nonneg hu large) (by positivity)
    _ = (t:ℝ)*(u*p*log p) := by ring
    _ ≤ (t:ℝ)*log B := mul_le_mul_of_nonneg_left many (by positivity)
    _ = log ((B:ℝ)^t) := (log_pow _ _).symm
    _ ≤ _ := log_le_log (by positivity) power

#print axioms pass_log

end Cut.Count
