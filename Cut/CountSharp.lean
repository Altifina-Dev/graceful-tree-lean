import Cut.CountLog

/-! Agreement to leading order, with the same conclusion for
one family with a common cut and common principal labels. -/

noncomputable section
namespace Cut.Count
open G57 Filter Real
open scoped Topology Classical
universe u

variable {X : ℕ → Example.{u}} {q : ℕ → ℕ}

def Sharp (X : ℕ → Example.{u}) (q s b : ℕ → ℕ) : Prop :=
  Tendsto (fun n => log (b n) / target (X n).N (s n)) atTop (𝓝 1) ∧
  ∃ F : ∀ i, Family (X i),
    (∀ᶠ n in atTop, (F n).r ≤ q n ∧ 0 < (F n).size ∧ (F n).size ≤ b n) ∧
    Tendsto (fun n => ((F n).r : ℝ) / (X n).s (q n)) atTop (𝓝 0) ∧
    Tendsto (fun n => log (F n).size / target (X n).N (s n)) atTop (𝓝 1)

theorem Allows.sharp (h : Allows X q) {s b : ℕ → ℕ} {w : ℕ → ℝ}
    (hw : Tendsto w atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, 1 ≤ s n ∧ s n ≤ (X n).s (q n))
    (hb : ∀ᶠ n in atTop, ∀ F : Family (X n), F.r ≤ q n → F.size ≤ b n)
    (hu : ∀ᶠ n in atTop, log (b n) ≤ (1+w n+(log 3+38)/log (X n).N) *
      target (X n).N (s n)) :
    Sharp X q s b := by
  obtain ⟨F,ε,hε,cost,good⟩ := h.families
  have limit : Tendsto (fun n => 1+w n+(log 3+38)/log (X n).N) atTop (𝓝 1) := by
    have corr : Tendsto (fun n => (log 3+38)/log (X n).N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h.1.log_large
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hw).add corr
  have lo : Tendsto (fun n => 1-ε n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε
  have mid : ∀ᶠ n in atTop, 1-ε n ≤ log (F n).size / target (X n).N (s n) ∧
      log (F n).size / target (X n).N (s n) ≤ log (b n) / target (X n).N (s n) ∧
      log (b n) / target (X n).N (s n) ≤ 1+w n+(log 3+38)/log (X n).N := by
    filter_upwards [h.1.large,good,hs,hb,hu,hε.eventually (gt_mem_nhds zero_lt_one)]
      with n large hh size bound top small
    have t := target_pos large size.1
    have pos := hh.2.1
    refine ⟨(le_div_iff₀ t).mpr ?_,div_le_div_of_nonneg_right
      (log_le_log (by positivity) (Nat.cast_le.mpr (bound _ hh.1))) t.le,
      (div_le_iff₀ t).mpr top⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (le_of_lt small))) hh.2.2
    unfold target
    have ns := size.1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size.2) (Nat.cast_nonneg _))
  refine ⟨lo.squeeze' limit (mid.mono fun _ hi => hi.1.trans hi.2.1)
    (mid.mono fun _ hi => hi.2.2),F,?_,cost,lo.squeeze' limit
    (mid.mono fun _ hi => hi.1) (mid.mono fun _ hi => hi.2.1.trans hi.2.2)⟩
  filter_upwards [good,hb] with i hi hb'
  exact ⟨hi.1,hi.2.1,hb' _ hi.1⟩

theorem Sparse.graceful (h : Sparse X) :
    Sharp X (fun n => (X n).f) (fun n => (X n).f) (fun n => (X n).G) := by
  apply h.total.sharp (w := fun _ => 0) tendsto_const_nhds
  · filter_upwards [h.large] with i hi
    have := ((X i).size hi).2.1
    unfold Example.s
    omega
  · exact Eventually.of_forall fun _ F _ => F.le_total
  · exact h.large.mono fun _ hi => total_upper hi

/-- The extra contribution of leaves away from the largest degree
is at most the allowed factor times a subpolynomial multiplier. -/
def Comparable (X : ℕ → Example.{u}) (q : ℕ → ℕ) : Prop :=
  ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 ≤ w i ∧
    ((X i).e : ℝ) ≤ ((X i).s (q i) : ℝ)*exp (w i*log (X i).N)

theorem Allows.agreement (h : Allows X q) (e : Comparable X q) :
    Sharp X q (fun n => (X n).s (q n)) (fun n => (X n).Gq (q n)) := by
  obtain ⟨w,hw,he⟩ := e
  apply h.sharp hw
  · exact Eventually.of_forall fun _ => ⟨Nat.le_add_right _ _,le_rfl⟩
  · exact Eventually.of_forall fun _ F hF => F.le_budget hF
  · filter_upwards [h.1.large,h.2.1,h.cost 1,he] with i hi hq hc hh
    rw [one_mul] at hc
    exact refined_upper hi hq hc hh.1 hh.2

#print axioms Sparse.graceful
#print axioms Allows.agreement

end Cut.Count
