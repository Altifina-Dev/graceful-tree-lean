import Cut.CountSequence

/-!
For every fixed required accuracy, the two costs of the construction
are eventually affordable. We can then increase the accuracy in stages.
-/

noncomputable section
namespace Cut.Count
open G57 Filter Real
open scoped Topology Classical
universe u

variable {X : ℕ → Example.{u}} {q : ℕ → ℕ}

theorem small_ratio {a b : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (h : Tendsto (fun n => (a n : ℝ) / b n) atTop (𝓝 0)) (C : ℕ) :
    ∀ᶠ n in atTop, C * a n ≤ b n := by
  have hh : Tendsto (fun n => (C : ℝ) * ((a n : ℝ) / b n)) atTop (𝓝 0) := by
    simpa using h.const_mul (C : ℝ)
  filter_upwards [hb,hh.eventually (gt_mem_nhds zero_lt_one)] with i hi h'
  change (C : ℝ) * ((a i : ℝ) / b i) < 1 at h'
  rw [← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr hi),one_mul] at h'
  exact_mod_cast h'.le

theorem Sparse.first (h : Sparse X) (C : ℕ) :
    ∀ᶠ n in atTop, C * (X n).m ≤ (X n).N := by
  have enough := small_ratio (a := fun i => (X i).f) (b := fun i => (X i).N)
    (h.large.mono fun i hi => show 0 < (X i).N from by omega) h.2 (C*2)
  filter_upwards [h.large,enough] with i hi hh
  rw [mul_assoc] at hh
  exact (Nat.mul_le_mul_left C ((X i).size hi).2.2.2.1).trans hh

theorem Allows.cost (h : Allows X q) (C : ℕ) :
    ∀ᶠ n in atTop, C*(X n).f^2 ≤ (X n).N * (X n).s (q n) := by
  have b : ∀ᶠ i in atTop, 0 < (X i).N * (1+q i) :=
    h.1.large.mono fun _ hi => Nat.mul_pos (by omega) (by omega)
  have he := small_ratio (a := fun i => (X i).f^2) b (by simpa using h.2.2) C
  have hf := small_ratio (a := fun i => (X i).f) (b := fun i => (X i).N)
    (h.1.large.mono fun i hi => show 0 < (X i).N from by omega) h.1.2 C
  filter_upwards [he,hf] with i hi hi'
  unfold Example.s
  rcases le_total (q i) (X i).f with hq | hq
  · rw [min_eq_left hq]; exact hi
  rw [min_eq_right hq,pow_two,← mul_assoc]
  exact Nat.mul_le_mul hi' (by omega)

theorem Allows.second (h : Allows X q) (C : ℕ) :
    ∀ᶠ n in atTop, C*(X n).m^2 ≤ (X n).N * (X n).s (q n) := by
  filter_upwards [h.1.large,h.cost (C*4)] with i hi hc
  have hm := Nat.pow_le_pow_left ((X i).size hi).2.2.2.1 2
  rw [mul_pow] at hm
  rw [mul_assoc] at hc
  exact (Nat.mul_le_mul_left C hm).trans hc

theorem stages {P : ℕ → ℕ → Prop} (h : ∀ a, 2 ≤ a → ∀ᶠ n in atTop, P a n) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∀ᶠ n in atTop, 2 ≤ a n ∧ P (a n) n := by
  let R (i k : ℕ) := 2 ≤ k ∧ P k i
  let a (i : ℕ) := Nat.findGreatest (R i) i
  refine ⟨a,tendsto_atTop.2 ?_,?_⟩
  · intro j
    filter_upwards [h (j+2) (by omega),eventually_ge_atTop (j+2)] with i hi hi'
    exact le_trans (by omega : j ≤ j+2) (Nat.le_findGreatest (P := R i) hi' ⟨by omega,hi⟩)
  · filter_upwards [h 2 le_rfl,eventually_ge_atTop 2] with i hi hi'
    exact Nat.findGreatest_spec (P := R i) hi' ⟨le_rfl,hi⟩

#print axioms Allows.second
#print axioms stages

end Cut.Count
