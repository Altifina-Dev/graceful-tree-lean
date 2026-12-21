import Cut.MixWeightEval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Uniform contact ranks, complementary neighbors and independent
neighbors. The two length laws have cumulative error at most 1/H. -/

noncomputable section
namespace Cut.MixWeight
open Finset

def comp (H k : ℤ) := base H (fun x => cut k |H-1-x-x|)

def independent (H k : ℤ) := base H (fun x => base H (fun y => cut k |x-y|))

variable {H k : ℤ}

private theorem base_count (f : ℤ → ℤ) :
    base H (fun x => cut k (f x)) =
      (((ranks H).filter (fun x => f x < k)).card : ℝ) / H := by
  simp only [base,← mul_sum,cut,sum_boole]
  ring

theorem uniform_rank (p : Test H k) : base H (cut k) = U H k := by
  obtain ⟨_,a,b⟩ := p
  have eq : (ranks H).filter (fun x => x < k) = ranks k := by
    rw [ranks,Ico_filter_lt,min_eq_right b]
    rfl
  change base H (fun x => cut k x) = _
  rw [base_count (fun x => x),eq,rank_card a]
  rfl

theorem comp_error (p : Test H k) :
    |comp H k - U H k| ≤ 1/(H : ℝ) := by
  obtain ⟨h,a,b⟩ := p
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  have eq : (ranks H).filter (fun x => |H-1-x-x| < k) =
      Ico ((H+1-k)/2) ((H+k)/2) := by
    ext x
    rw [mem_filter,mem_ranks,mem_Ico,abs_lt]
    omega
  rw [comp,base_count (fun x => |H-1-x-x|),eq,Int.card_Ico,U,← sub_div,abs_div,
    abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  let n := ((H+k)/2 - (H+1-k)/2).toNat
  have le : |(n : ℤ) - k| ≤ 1 := by unfold n; rw [abs_le]; omega
  exact_mod_cast le

private def above (k x y : ℤ) : ℝ := if x+k ≤ y then 1 else 0

private theorem triangle_count (p : Test H k) :
    (∑ x ∈ ranks H, ∑ y ∈ ranks H, above k x y) =
      ((H : ℝ)-k)*(H-k+1 : ℝ)/2 := by
  obtain ⟨_,a,b⟩ := p
  have inner (x : ℤ) (hx : x ∈ ranks H) : ∑ y ∈ ranks H, above k x y =
      if x < H-k then (H : ℝ)-k-x else 0 := by
    have := mem_ranks.mp hx
    have eq : (ranks H).filter (fun y => x+k ≤ y) = Ico (x+k) H := by
      ext y
      rw [mem_filter,mem_ranks,mem_Ico]
      omega
    rw [show above k x = fun y => if x+k ≤ y then (1:ℝ) else 0 from rfl,sum_boole,
      eq,Int.card_Ico]
    split
    · have h : ((H - (x+k)).toNat : ℤ) = H-k-x := by omega
      exact_mod_cast h
    · simp [Int.toNat_of_nonpos (show H-(x+k) ≤ 0 by omega)]
  let v (i : ℤ) := (i : ℝ)*(2*(H-k : ℝ)-i+1)/2
  rw [sum_congr rfl inner,← sum_filter,ranks,Ico_filter_lt,min_eq_right (by omega)]
  have step (i : ℤ) (_ : i ∈ Ico 0 (H-k)) :
      (H : ℝ)-k-i = v (i+1) - v i := by
    unfold v
    push_cast
    ring
  rw [sum_congr rfl step,telescope v (by omega)]
  unfold v
  push_cast
  ring

private theorem square_count (p : Test H k) (pos : 0 < k) :
    (∑ x ∈ ranks H, ∑ y ∈ ranks H, cut k |x-y|) =
    (H : ℝ)^2 - ((H : ℝ)-k)*(H-k+1 : ℝ) := by
  have eq (x y : ℤ) : cut k |x-y| = 1 - above k x y - above k y x := by
    unfold cut above
    simp only [abs_lt]
    split_ifs <;> first | omega | norm_num
  have same : (∑ x ∈ ranks H, ∑ y ∈ ranks H, above k y x) =
      ∑ y ∈ ranks H, ∑ x ∈ ranks H, above k y x := sum_comm
  simp only [eq,sum_sub_distrib,same,triangle_count p,sum_const,nsmul_eq_mul,rank_card p.1.le]
  ring

theorem independent_error (p : Test H k) :
    |independent H k - (U H k-F H k)| ≤ 1/(H : ℝ) := by
  have pos : 0 < (H : ℝ) := by exact_mod_cast p.1
  rcases p.2.1.eq_or_lt with e|g
  · subst k
    simp [independent,base,cut,F,U,not_lt_of_ge (abs_nonneg _),pos.le]
  have hk : (0 : ℝ) ≤ k := by exact_mod_cast p.2.1
  have kh : (k : ℝ) ≤ H := by exact_mod_cast p.2.2
  simp only [independent,base,← mul_sum,square_count p g,F,U]
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

#print axioms comp_error
#print axioms independent_error

end Cut.MixWeight
