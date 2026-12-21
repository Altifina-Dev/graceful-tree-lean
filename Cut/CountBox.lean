import Cut.CountWeight
import Mathlib.Algebra.BigOperators.Field

/-! A bound for the number of bounded-energy vectors in any finite box. -/

noncomputable section
namespace Cut.Count
open Finset Real
open scoped Classical

variable {ι : Type*} [Fintype ι] {a : ℝ}

theorem weight_lower (ha : 1 ≤ a) (d : ι → ℤ)
    (h : ∑ i, (d i : ℝ)^2 ≤ (Fintype.card ι : ℝ) * a^2) :
    exp (-(Fintype.card ι : ℝ)) ≤ ∏ i, weight a (d i) := by
  have pos : 0 < a := by linarith
  have one (i : ι) : 2*a*((d i).natAbs : ℝ) ≤ a^2+(d i : ℝ)^2 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    nlinarith only [sq_nonneg (a-|(d i : ℝ)|),sq_abs (d i : ℝ)]
  have sum := sum_le_sum (s := univ) (fun i _ => one i)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at sum
  simp only [weight,mass,← exp_sum,exp_le_exp,sum_neg_distrib,← sum_div,neg_le_neg_iff,
    div_le_iff₀ pos]
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by linarith)
  linarith only [h,sum]

theorem weight_box (ha : 1 ≤ a) (s : Finset (ι → ℤ)) :
    ∑ d ∈ s, ∏ i, weight a (d i) ≤ (4*a)^(Fintype.card ι) := by
  let t (i : ι) := s.image (fun d => d i)
  have incl : s ⊆ Fintype.piFinset t := by
    intro d hd
    exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨d,hd,rfl⟩
  have pos (d : ι → ℤ) : 0 ≤ ∏ i, weight a (d i) :=
    prod_nonneg (fun _ _ => (weight_pos _ _).le)
  refine (sum_le_sum_of_subset_of_nonneg incl (fun d _ _ => pos d)).trans ?_
  rw [← prod_univ_sum t (fun _ i => weight a i)]
  refine (prod_le_prod (fun i _ => sum_nonneg (fun _ _ => (weight_pos _ _).le))
    (fun i _ => weight_total ha (t i))).trans ?_
  rw [prod_const,card_univ]

theorem box_bound (ha : 1 ≤ a) (s : Finset (ι → ℤ))
    (h : ∀ d ∈ s, ∑ i, (d i : ℝ)^2 ≤ (Fintype.card ι : ℝ) * a^2) :
    (s.card : ℝ) ≤ exp (Fintype.card ι) * (4*a)^(Fintype.card ι) := by
  have res := (sum_le_sum (s := s) (fun d hd => weight_lower ha d (h d hd))).trans
    (weight_box ha s)
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm] at res
  exact res

#print axioms box_bound

end Cut.Count
