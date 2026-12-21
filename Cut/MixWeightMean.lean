import Cut.MixWeightBand

/-!
Average over the possible subtracted offset. Conditional on it,
one additional offset samples an interval of R+1 old ranks.
-/

noncomputable section
namespace Cut.MixWeight

open Finset

def offsets (R : ℤ) := ranks (R+1)
def span (R : ℤ) : ℝ := (R : ℝ)+1
def mean (R : ℤ) (f : ℤ → ℝ) := (∑ e ∈ offsets R, f e) / span R
def hit (j x : ℤ) : ℝ := if x = j then 1 else 0
def sample (H R : ℤ) (m : ℤ → ℝ) (j e : ℤ) :=
  band H m (j+e-R) (j+e+1) / span R

def shifted (H R : ℤ) (m : ℤ → ℝ) (j : ℤ) := mean R (sample H R m j)
def folded (H R : ℤ) (m : ℤ → ℝ) (j : ℤ) := shifted H R m j + shifted H R m (-j)

variable {H R j : ℤ} {m f g : ℤ → ℝ} {β E A : ℝ}

theorem mem_offsets {e : ℤ} : e ∈ offsets R ↔ 0 ≤ e ∧ e ≤ R := by
  rw [offsets,mem_ranks]
  omega

theorem span_pos (r : 0 ≤ R) : 0 < span R := by
  unfold span
  have : (0 : ℝ) ≤ R := by exact_mod_cast r
  linarith

theorem offsets_card (r : 0 ≤ R) : ((offsets R).card : ℝ) = span R := by
  rw [offsets,rank_card (by omega),span]
  push_cast
  rfl

theorem mean_const (r : 0 ≤ R) (a : ℝ) : mean R (fun _ => a) = a := by
  rw [mean,sum_const,nsmul_eq_mul,offsets_card r]
  have := span_pos r
  field_simp

theorem mean_add (R : ℤ) (f g : ℤ → ℝ) :
    mean R (fun e => f e + g e) = mean R f + mean R g := by
  rw [mean,sum_add_distrib,add_div]
  rfl

theorem mean_sub (R : ℤ) (f g : ℤ → ℝ) :
    mean R (fun e => f e - g e) = mean R f - mean R g := by
  rw [mean,sum_sub_distrib,sub_div]
  rfl

theorem mean_le (r : 0 ≤ R) (b : ∀ e ∈ offsets R, f e ≤ A) : mean R f ≤ A := by
  rw [← mean_const r A]
  exact div_le_div_of_nonneg_right (sum_le_sum b) (span_pos r).le

theorem mean_nonneg (r : 0 ≤ R) (b : ∀ e ∈ offsets R, 0 ≤ f e) : 0 ≤ mean R f :=
  div_nonneg (sum_nonneg b) (span_pos r).le

theorem mean_error (r : 0 ≤ R) (b : ∀ e ∈ offsets R, |f e - g e| ≤ E) :
    |mean R f - mean R g| ≤ E := by
  rw [← mean_sub,mean,abs_div,abs_of_pos (span_pos r)]
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (span_pos r).le).trans (mean_le r b)

theorem mean_approx (r : 0 ≤ R) (b : ∀ e ∈ offsets R, |f e - β| ≤ E) :
    |mean R f - β| ≤ E := by
  simpa only [mean_const r] using mean_error (g := fun _ => β) r b

theorem mean_reflect (R : ℤ) (f : ℤ → ℝ) :
    mean R (fun e => f (R-e)) = mean R f := by
  unfold mean
  congr 1
  apply sum_bij' (fun e _ => R-e) (fun e _ => R-e)
  · intro e h
    rw [mem_offsets] at h ⊢
    omega
  · intro e h
    rw [mem_offsets] at h ⊢
    omega
  · exact fun _ _ => by omega
  · exact fun _ _ => by omega
  · exact fun _ _ => rfl

theorem sample_eq (H R : ℤ) (m : ℤ → ℝ) (j e : ℤ) :
    sample H R m j e =
      mean R (fun t => ∑ x ∈ ranks H, m x * hit j (x+t-e)) := by
  unfold sample band mean
  rw [sum_comm (s := offsets R),sum_filter]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  have eq (t : ℤ) : hit j (x+t-e) = if t = j+e-x then 1 else 0 := by
    simp only [hit,show x+t-e = j ↔ t = j+e-x by omega]
  simp only [eq,sum_ite_eq',mem_offsets]
  split_ifs <;> first | omega | ring

theorem shifted_eq (H R : ℤ) (m : ℤ → ℝ) (j : ℤ) :
    shifted H R m j =
      mean R (fun e => mean R (fun t => ∑ x ∈ ranks H, m x * hit j (x+t-e))) := by
  unfold shifted
  exact congrArg (mean R) (funext (sample_eq H R m j))

#print axioms mean_error
#print axioms shifted_eq

end Cut.MixWeight
