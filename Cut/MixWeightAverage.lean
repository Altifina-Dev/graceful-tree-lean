import Cut.MixWeightMean

/-!
Pair each averaging interval with its reflection. At a positive
length the two reflected intervals use at most R+2 old positions,
counting length zero twice. In the interior there is no truncation
and the reflected interval uses no old positions.
-/

noncomputable section
namespace Cut.MixWeight
open Finset

variable {H R j a : ℤ} {m : ℤ → ℝ} {β E A : ℝ}

theorem negative_zero (far : R < j) : shifted H R m (-j) = 0 := by
  unfold shifted mean
  have g : ∀ e ∈ offsets R, sample H R m (-j) e = 0 := by
    intro e he
    rw [mem_offsets] at he
    unfold sample band
    have eq : (ranks H).filter (fun x => -j+e-R ≤ x ∧ x < -j+e+1) = ∅ := by
      ext x
      simp only [mem_filter,mem_ranks,notMem_empty,iff_false]
      omega
    rw [eq,sum_empty,zero_div]
  rw [sum_eq_zero g,zero_div]

theorem Uniform.middle (u : Uniform H m β E) (r : 0 ≤ R)
    (lo : R < j) (hi : j+R < H) :
    |folded H R m j - β| ≤ 2*E/span R := by
  rw [folded,negative_zero lo,add_zero]
  apply mean_approx r
  intro e he
  rw [mem_offsets] at he
  have h := u.interval (a := j+e-R) (b := j+e+1) (by omega) (by omega)
  have size : (cap H (j+e+1) : ℝ) - cap H (j+e-R) = span R := by
    unfold span
    exact_mod_cast (show cap H (j+e+1) - cap H (j+e-R) = R+1 by unfold cap; omega)
  rw [size] at h
  have pos := span_pos r
  have eq : sample H R m j e - β =
      (band H m (j+e-R) (j+e+1)-β*span R)/span R := by
    rw [sample,sub_div,mul_div_cancel_right₀ _ pos.ne']
  rw [eq,abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right h pos.le

theorem Uniform.upper (u : Uniform H m β E) (p : 0 ≤ β) (h : 0 ≤ H) (r : 0 ≤ R)
    (j : ℤ) :
    folded H R m j ≤ β + (β+4*E)/span R := by
  rw [folded,shifted,shifted,← mean_reflect R (sample H R m (-j)),← mean_add]
  apply mean_le r
  intro e _
  let a := j+e-R
  let b := j+e+1
  let c := -j+(R-e)-R
  let d := -j+(R-e)+1
  have sum : cap H b - cap H a + (cap H d - cap H c) ≤ R + 1 + 1 := by
    unfold a b c d cap
    omega
  have count : (cap H b : ℝ) - cap H a + (cap H d - (cap H c : ℝ)) ≤ span R + 1 := by
    unfold span
    exact_mod_cast sum
  have x := (abs_le.mp (u.interval (a := a) (b := b) h (by unfold a b; omega))).2
  have y := (abs_le.mp (u.interval (a := c) (b := d) h (by unfold c d; omega))).2
  change band H m a b / span R + band H m c d / span R ≤ _
  rw [← add_div,div_le_iff₀ (span_pos r),add_mul,div_mul_cancel₀ _ (span_pos r).ne']
  linarith only [x,y,mul_le_mul_of_nonneg_left count p]

theorem Point.shifted_bounds (u : Point H m A) (p : 0 ≤ A) (r : 0 ≤ R) (j : ℤ) :
    0 ≤ shifted H R m j ∧ shifted H R m j ≤ A := by
  constructor
  · apply mean_nonneg r
    intro e _
    exact div_nonneg (u.interval p (show j+e-R ≤ j+e+1 by omega)).1 (span_pos r).le
  apply mean_le r
  intro e _
  have g := (u.interval p (show j+e-R ≤ j+e+1 by omega)).2
  rw [sample,div_le_iff₀ (span_pos r)]
  apply g.trans
  unfold span
  push_cast
  exact le_of_eq (by ring)

theorem Point.shift_error (u : Point H m A) (p : 0 ≤ A) (r : 0 ≤ R) (small : 0 ≤ a)
    (j : ℤ) :
    |shifted H R m (j+a) - shifted H R m j| ≤ a * A / span R := by
  apply mean_error r
  intro e _
  have b := u.shift p (show j+e-R ≤ j+e+1 by omega) small
  rw [sample,sample,← sub_div,abs_div,abs_of_pos (span_pos r),
    show j+a+e-R = j+e-R+a by omega,show j+a+e+1 = j+e+1+a by omega]
  exact div_le_div_of_nonneg_right b (span_pos r).le

#print axioms Uniform.middle
#print axioms Uniform.upper
#print axioms Point.shift_error

end Cut.MixWeight
