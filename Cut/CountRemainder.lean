import Cut.CountResults

/-! Explicit remainder versions of the lower bounds. The single family
selected in stages works for all the simultaneous estimates. -/

noncomputable section
namespace Cut.Count
open G57 Filter Real
open scoped Topology Classical
universe u

variable {X : ℕ → Example.{u}} {q : ℕ → ℕ}

theorem error_scale {N s : ℕ} (hN : 2 ≤ N) (hs : 1 ≤ s) (h : s ≤ 1+N) :
    target N s ≤ 2*((N : ℝ)*log N) := by
  have n : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have nn := zero_lt_one.trans n
  have sq : s ≤ N^2 := by nlinarith
  have logle := log_le_log (x := (N : ℝ)*s) (y := (N : ℝ)^3)
    (by positivity) (by rw [pow_succ' _ 2]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast sq) nn.le)
  rw [log_pow,Nat.cast_ofNat] at logle
  unfold target
  linarith only [mul_le_mul_of_nonneg_left logle nn.le,mul_nonneg nn.le (log_pos n).le]

theorem Allows.lower (h : Allows X q) :
    ∃ (F : ∀ i, Family (X i)) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => ((F n).r : ℝ) / (X n).s (q n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (F n).r ≤ q n ∧ 0 < (F n).size ∧ (F n).size ≤ (X n).Gq (q n) ∧
        target (X n).N ((X n).s (q n)) - δ n * ((X n).N * log (X n).N) ≤ log (F n).size := by
  obtain ⟨F,ε,lim,cost,good⟩ := h.families
  refine ⟨F,fun n => 2 * |ε n|,by simpa using lim.abs.const_mul 2,cost,?_⟩
  filter_upwards [good,h.1.large,h.2.1] with i hi hn hq
  refine ⟨hi.1,hi.2.1,(F i).le_budget hi.1,le_trans ?_ hi.2.2⟩
  have hs := ((X i).small_s hn (q i)).1
  have hr : (X i).s (q i) ≤ 1+(X i).N := by unfold Example.s; omega
  have pay := mul_le_mul (le_abs_self (ε i)) (error_scale hn hs hr)
    (target_pos hn hs).le (abs_nonneg _)
  linarith only [pay]

theorem Sparse.common (h : Sparse X) :
    ∃ F : ∀ i, Family (X i),
      (∀ᶠ n in atTop, 0 < (F n).size ∧ (F n).size ≤ (X n).G) ∧
      Tendsto (fun n => ((F n).r : ℝ) / (X n).f) atTop (𝓝 0) ∧
      Tendsto (fun n => log (F n).size / target (X n).N (X n).f) atTop (𝓝 1) := by
  obtain ⟨F,good,cost,lim⟩ := h.graceful.2
  refine ⟨F,good.mono (fun _ hi => hi.2),?_,lim⟩
  have two := cost.const_mul 2
  rw [mul_zero] at two
  apply tendsto_const_nhds.squeeze' two (Eventually.of_forall fun _ => by positivity)
  filter_upwards [h.large] with i hi
  have f : (1 : ℝ) ≤ (X i).f := by
    exact_mod_cast (show 1 ≤ (X i).f by have := ((X i).size hi).2.1; omega)
  simp only [Example.s,min_self,Nat.cast_add,Nat.cast_one]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) (F i).r)]

#print axioms Allows.lower
#print axioms Sparse.common

end Cut.Count
