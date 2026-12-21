import Cut.MixWeightWindowLaw

/-! The quantitative room needed for the reserve correction is an
explicit inequality involving only supply size and the array bound. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def scale (R : ℤ) (n : ℕ) (e : ℤ) :=
  if Middle R e then 1/(fraction R*n) else 0

structure Correction {path : Bool} (d : Draw) (D : Reserve path) (n : ℕ) where
  bound : ℝ
  valid : D.Valid d.H bound
  enough : 12 ≤ d.R
  short : d.R < d.H
  many : 0 < n
  room : 6*bound ≤ n*(1/(5*(d.H : ℝ)))^arity path

namespace Correction
variable {path : Bool} {d : Draw} {D : Reserve path} {n : ℕ} (K : Correction d D n)
include K

theorem scale_bound (e : ℤ) : 0 ≤ scale d.R n e ∧ scale d.R n e ≤ 3/(n : ℝ) := by
  have b := third K.enough
  have f : 0 < fraction d.R := by linarith
  have g : (0 : ℝ) < n := by exact_mod_cast K.many
  unfold scale
  split
  · refine ⟨by positivity,?_⟩
    rw [div_le_div_iff₀ (by positivity) g]
    nlinarith
  exact ⟨le_rfl,by positivity⟩

theorem scale_mean : mean d.R (scale d.R n) = 1/(n : ℝ) := by
  have f : 0 < fraction d.R := by linarith [third K.enough]
  have g : (0 : ℝ) < n := by exact_mod_cast K.many
  unfold mean scale
  rw [← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have h := span_pos d.r
  rw [show (((offsets d.R).filter (Middle d.R)).card : ℝ) = fraction d.R*span d.R by
    unfold fraction
    field_simp]
  field_simp

def adjustment (d : Draw) (D : Reserve path) (n : ℕ) (e : ℤ) (z : Tuple path) :=
  if z ∈ box path d.H then scale d.R n e * D.w z else 0

theorem adjustment_half {e : ℤ} {z : Tuple path} (hz : z ∈ (d.window path e).supp) :
    |adjustment d D n e z| ≤ (d.window path e).mass z / 2 := by
  have g : (0 : ℝ) < n := by exact_mod_cast K.many
  have nn := (d.window path e).nonneg z hz
  unfold adjustment
  split
  · next h =>
      by_cases m : Middle d.R e
      · have lb := d.prob_low K.short m h
        rw [d.prob_eq,if_pos hz] at lb
        obtain ⟨a,b⟩ := K.scale_bound e
        rw [abs_mul,abs_of_nonneg a]
        apply (mul_le_mul b (K.valid.small _ h) (abs_nonneg _) (by positivity)).trans
        rw [div_mul_eq_mul_div,div_le_div_iff₀ g (by norm_num)]
        nlinarith [K.room]
      simp only [scale,if_neg m,zero_mul,abs_zero]
      positivity
  rw [abs_zero]
  positivity

theorem adjust_sum (e : ℤ) (f : Tuple path → ℝ) :
    ∑ z ∈ (d.window path e).supp, adjustment d D n e z * f z =
      scale d.R n e * D.weight d.H f := by
  by_cases he : Middle d.R e
  · have sub : box path d.H ⊆ (d.window path e).supp :=
      fun _ hz => d.window_mem K.short he hz
    rw [← sum_subset sub]
    · rw [Reserve.weight,mul_sum]
      exact sum_congr rfl fun z hz => by rw [adjustment,if_pos hz,mul_assoc]
    intro z _ h
    rw [adjustment,if_neg h,zero_mul]
  simp [adjustment,scale,he]

#print axioms adjust_sum
#print axioms adjustment_half
end Correction

end Cut.MixWeight
