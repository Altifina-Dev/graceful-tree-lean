import Cut.CountFamilies

/-! Compare the two scales in the logarithms. A factor whose
logarithm is o(log N) has no effect on the leading term. -/

noncomputable section
namespace Cut.Count
open G57 Filter Real
open scoped Topology Classical
universe u

theorem target_pos {N s : ℕ} (large : 2 ≤ N) (hs : 1 ≤ s) : 0 < target N s := by
  have n : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have m : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h : (1 : ℝ) < N*s := by nlinarith
  exact mul_pos (by positivity) (log_pos h)

private theorem compare {N s : ℕ} {a w : ℝ} (large : 2 ≤ N) (hs : 1 ≤ s)
    (hw : 0 ≤ w) (ha : 0 < a) (h : a ≤ ((N : ℝ)*s) * 3 * exp (w*log N)) :
    (N : ℝ)/2*log a + 19*N ≤
      (1+w+(log 3+38)/log N)*target N s := by
  have n : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have n' : (0 : ℝ) < N := zero_lt_one.trans n
  have m : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have p := log_pos n
  have mn : log N ≤ log ((N : ℝ)*s) := log_le_log n' (by nlinarith)
  have hb := log_le_log ha h
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity)
    (by norm_num),log_exp] at hb
  have mul := mul_le_mul_of_nonneg_left mn hw
  have c : 0 ≤ (log 3 + 38)/log N :=
    div_nonneg (by linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]) p.le
  have b := mul_le_mul_of_nonneg_left mn c
  rw [div_mul_cancel₀ _ p.ne'] at b
  have d : log a + 38 ≤ (1+w+(log 3+38)/log N)*log ((N : ℝ)*s) := by
    linarith only [hb,b,mul]
  unfold target
  linarith only [mul_le_mul_of_nonneg_left d n'.le]

theorem refined_upper {Y : Example.{u}} {q : ℕ} {w : ℝ} (hn : 2 ≤ Y.N) (hq : q ≤ Y.N)
    (hf : Y.f^2 ≤ Y.N*Y.s q) (hw : 0 ≤ w)
    (he : (Y.e : ℝ) ≤ (Y.s q : ℝ)*exp (w*log Y.N)) :
    log (Y.Gq q) ≤ (1+w+(log 3+38)/log Y.N)*target Y.N (Y.s q) := by
  have first := (Y.small_s hn q).1
  have n : (1 : ℝ) < Y.N := by exact_mod_cast (show 1 < Y.N by omega)
  have n' : (0 : ℝ) < Y.N := zero_lt_one.trans n
  have hi : ((Y.f : ℝ))^2 ≤ (Y.N : ℝ)*Y.s q := by exact_mod_cast hf
  have sub : (1 : ℝ) + (min (q+(Y.f-Y.D)) Y.f : ℕ) ≤ (Y.s q : ℝ) + Y.e := by
    exact_mod_cast (show 1 + min (q+(Y.f-Y.D)) Y.f ≤ Y.s q + Y.e from by
      unfold Example.s Example.e; omega)
  have gain : (Y.s q : ℝ) ≤ (Y.s q : ℝ)*exp (w*log Y.N) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp (mul_nonneg hw (log_pos n).le))
  apply (Y.upper_q hn hq).trans
  apply compare hn first hw (by unfold scale; positivity)
  unfold scale
  linarith only [hi,mul_le_mul_of_nonneg_left sub n'.le,mul_le_mul_of_nonneg_left he n'.le,
    mul_le_mul_of_nonneg_left gain n'.le]

theorem total_upper {Y : Example.{u}} (hn : 2 ≤ Y.N) :
    log Y.G ≤ (1+0+(log 3+38)/log Y.N)*target Y.N Y.f := by
  have hf : 1 ≤ Y.f := (show 1 ≤ 2 by decide).trans (Y.size hn).2.1
  apply (Y.upper hn).trans
  apply compare hn hf le_rfl (by positivity)
  rw [zero_mul,exp_zero,mul_one,mul_comm (Y.f : ℝ)]
  linarith [show 0 ≤ (Y.N : ℝ)*Y.f by positivity]

#print axioms refined_upper
#print axioms total_upper

end Cut.Count
