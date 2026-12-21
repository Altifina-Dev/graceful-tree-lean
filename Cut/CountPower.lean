import Cut.CountSharp

/-! Passing from a leaf exponent below one half to the zero allowance.
The restricted equivalence needs only a subpolynomial excess f-D. -/

noncomputable section
namespace Cut.Count
open G57 Filter Real
open scoped Topology Classical
universe u

variable {X : ℕ → Example.{u}} {β : ℝ}

def Power (X : ℕ → Example.{u}) (β : ℝ) : Prop :=
  Tendsto (fun n => (X n).N) atTop atTop ∧
  Tendsto (fun n => log (X n).f / log (X n).N) atTop (𝓝 β)

theorem Power.squares (h : Power X β) (hb : β < 1/2) :
    Tendsto (fun n => ((X n).f : ℝ)^2 / (X n).N) atTop (𝓝 0) := by
  have neg := ((h.2.const_mul 2).sub_const 1).neg_mul_atTop
    (by linarith : 2*β-1 < 0) (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.1))
  apply (tendsto_exp_atBot.comp neg).congr'
  filter_upwards [h.1.eventually (eventually_ge_atTop 2)] with i hi
  have pos : (1 : ℝ) < (X i).N := by exact_mod_cast (show 1 < (X i).N by omega)
  have nn := zero_lt_one.trans pos
  have ff : (0 : ℝ) < (X i).f := by
    exact_mod_cast (show 0 < (X i).f by have := ((X i).size hi).2.1; omega)
  change exp ((2*(log (X i).f / log (X i).N)-1)*log (X i).N) =
    ((X i).f : ℝ)^2 / (X i).N
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ (log_pos pos).ne',one_mul,exp_sub,exp_log nn,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,exp_nat_mul,exp_log ff]

theorem zero_allowed (large : Tendsto (fun n => (X n).N) atTop atTop)
    (small : Tendsto (fun n => ((X n).f : ℝ)^2 / (X n).N) atTop (𝓝 0)) :
    Allows X (fun _ => 0) := by
  refine ⟨⟨large,?_⟩,Eventually.of_forall (fun _ => Nat.zero_le _),by simpa using small⟩
  apply tendsto_const_nhds.squeeze' small (Eventually.of_forall (fun _ => by positivity))
  filter_upwards [large.eventually (eventually_ge_atTop 2)] with i hi
  have f : (1 : ℝ) ≤ (X i).f := by
    exact_mod_cast (show 1 ≤ (X i).f by have := ((X i).size hi).2.1; omega)
  exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)

theorem Power.zero (h : Power X β) (hb : β < 1/2) : Allows X (fun _ => 0) :=
  zero_allowed h.1 (h.squares hb)

theorem subpoly_excess (large : Tendsto (fun n => (X n).N) atTop atTop)
    (small : Tendsto (fun n => log (1+((X n).e : ℝ)) / log (X n).N) atTop (𝓝 0)) :
    Comparable X (fun _ => 0) := by
  refine ⟨_,small,?_⟩
  filter_upwards [large.eventually (eventually_ge_atTop 2)] with i hi
  have pos : (1 : ℝ) < (X i).N := by exact_mod_cast (show 1 < (X i).N by omega)
  have he : (1 : ℝ) ≤ 1 + (X i).e := by simp
  refine ⟨div_nonneg (log_nonneg he) (log_pos pos).le,?_⟩
  rw [div_mul_cancel₀ _ (log_pos pos).ne',exp_log (zero_lt_one.trans_le he)]
  simp [Example.s]

theorem subpoly (h : Power X 0) : Comparable X (fun _ => 0) := by
  refine ⟨_,h.2,?_⟩
  filter_upwards [h.1.eventually (eventually_ge_atTop 2)] with i hi
  have pos : (1 : ℝ) < (X i).N := by exact_mod_cast (show 1 < (X i).N by omega)
  have f : (1 : ℝ) ≤ (X i).f := by
    exact_mod_cast (show 1 ≤ (X i).f by have := ((X i).size hi).2.1; omega)
  refine ⟨div_nonneg (log_nonneg f) (log_pos pos).le,?_⟩
  rw [div_mul_cancel₀ _ (log_pos pos).ne',exp_log (zero_lt_one.trans_le f)]
  simp [Example.s,Example.e]

#print axioms Power.zero
#print axioms subpoly
#print axioms subpoly_excess

end Cut.Count
