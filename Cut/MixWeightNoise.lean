import Cut.MixWeightAverage

/-! A mobile edge takes an absolute length after the noise. A contact
takes a signed length and subtracts the old site label. The common
subtraction cancels on mobile edges. -/

noncomputable section
namespace Cut.MixWeight
open Finset

def noise (R : ℤ) (f : ℤ → ℝ) :=
  mean R (fun e => mean R (fun t => f (t-e)))

def recorded (H R : ℤ) (m : ℤ → ℝ) (q : Option ℤ) (j : ℤ) := match q with
  | none => folded H R m j
  | some a => shifted H R m (j+a)

variable {I : Type*} {H R j : ℤ} {m : ℤ → ℝ}

theorem shared (u v a b c : ℤ) : (u+a-c)-(v+b-c) = u-v+(a-b) := by omega

theorem noise_symm (R : ℤ) (f : ℤ → ℝ) :
    noise R (fun d => f (-d)) = noise R f := by
  simp only [noise,mean,div_eq_mul_inv,← sum_mul,neg_sub]
  rw [sum_comm]

theorem noise_sum (R : ℤ) (s : Finset I) (f : I → ℤ → ℝ) :
    noise R (fun d => ∑ i ∈ s, f i d) = ∑ i ∈ s, noise R (f i) := by
  have exchange (g : I → ℤ → ℝ) :
      mean R (fun e => ∑ i ∈ s, g i e) = ∑ i ∈ s, mean R (g i) := by
    simp only [mean,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
  unfold noise
  rw [← exchange (fun i e => mean R (fun t => f i (t-e)))]
  apply congrArg (mean R)
  funext e
  exact exchange (fun i t => f i (t-e))

theorem signed_shift (H R j : ℤ) (m : ℤ → ℝ) :
    shifted H R m j =
      noise R (fun d => ∑ x ∈ ranks H, m x * hit j (x+d)) := by
  rw [shifted_eq]
  simp only [noise,add_sub_assoc]

theorem signed_contact (H R j a : ℤ) (m : ℤ → ℝ) :
    recorded H R m (some a) j =
      noise R (fun d => ∑ x ∈ ranks H, m x * hit j (x+d-a)) := by
  simp only [recorded,signed_shift,hit,sub_eq_iff_eq_add]

theorem abs_mobile (H R : ℤ) (m : ℤ → ℝ) (pos : 0 < j) :
    recorded H R m none j =
      noise R (fun d => ∑ x ∈ ranks H, m x * hit j |x+d|) := by
  have eq (z : ℤ) : hit j |z| = hit j z + hit (-j) z := by
    unfold hit
    simp only [abs_eq_max_neg]
    split_ifs <;> first | omega | norm_num
  simp only [recorded,folded,signed_shift,eq,mul_add,sum_add_distrib,noise,mean_add]

theorem abs_sign (R x j : ℤ) :
    noise R (fun d => hit j |x+d|) = noise R (fun d => hit j |(|x|)+d|) := by
  rcases le_total 0 x with p | p
  · rw [abs_of_nonneg p]
  rw [abs_of_nonpos p,← noise_symm R (fun d => hit j |-x+d|)]
  simp only [← neg_add,abs_neg]

theorem shifted_sum (H R j : ℤ) (s : Finset I) (m : I → ℤ → ℝ) :
    shifted H R (fun x => ∑ i ∈ s, m i x) j = ∑ i ∈ s, shifted H R (m i) j := by
  simp only [signed_shift]
  rw [← noise_sum R s (fun i d => ∑ x ∈ ranks H, m i x * hit j (x+d))]
  apply congrArg (noise R)
  funext d
  simp only [sum_mul]
  rw [sum_comm]

theorem folded_sum (H R j : ℤ) (s : Finset I) (m : I → ℤ → ℝ) :
    folded H R (fun x => ∑ i ∈ s, m i x) j = ∑ i ∈ s, folded H R (m i) j := by
  simp only [folded,shifted_sum,sum_add_distrib]

#print axioms signed_contact
#print axioms abs_sign
#print axioms abs_mobile
#print axioms folded_sum

end Cut.MixWeight
