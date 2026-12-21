import Cut.ManyWeight
import Cut.FiberSpares

/-! Marginal at a fixed entry. The partner interval contains zero and
has endpoint magnitudes r and r minus the magnitude of the entry. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

private theorem abs_left (a : ℕ) :
    2 * ∑ y ∈ Icc (-(a:ℤ)) 0, |y| = (a:ℤ)*(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show Icc (-((a+1:ℕ):ℤ)) 0 = insert (-((a+1:ℕ):ℤ)) (Icc (-(a:ℤ)) 0) by
      ext; simp only [mem_insert,mem_Icc]; omega]
    rw [sum_insert (by rw [mem_Icc]; omega),mul_add,ih,abs_neg,abs_of_nonneg (by positivity)]
    push_cast
    ring

private theorem abs_both (a b : ℕ) :
    2 * ∑ y ∈ Icc (-(a:ℤ)) (b:ℤ), |y| = (a:ℤ)*(a+1)+(b:ℤ)*(b+1) := by
  induction b with
  | zero => simpa using abs_left a
  | succ b ih =>
    rw [show Icc (-(a:ℤ)) ((b+1:ℕ):ℤ) = insert ((b+1:ℕ):ℤ) (Icc (-(a:ℤ)) (b:ℤ)) by
      ext; simp only [mem_insert,mem_Icc]; omega]
    rw [sum_insert (by rw [mem_Icc]; omega),mul_add,ih,abs_of_nonneg (by positivity)]
    push_cast
    ring

private theorem sum_pair {r : ℕ} (x : Cell r) :
    (∑ _y ∈ partners r x.val, |x.val|) + 2 * ∑ y ∈ partners r x.val, |y| =
      2 * (r:ℤ)*(r+1) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp x.property
  have formula {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      2 * ∑ y ∈ Icc (-a) b, |y| = a*(a+1)+b*(b+1) := by
    simpa [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb] using abs_both a.toNat b.toNat
  rw [sum_const,nsmul_eq_mul,partners]
  by_cases h : 0 ≤ x.val
  · rw [max_eq_left (by omega),min_eq_right (by omega),abs_of_nonneg h,
      Int.card_Icc,Int.toNat_of_nonneg (by omega),formula (by omega) (by omega)]
    ring
  · rw [max_eq_right (by omega),min_eq_left (by omega),abs_of_nonpos (by omega)]
    rw [show -x.val - r = -(x.val+r) by omega,Int.card_Icc,Int.toNat_of_nonneg (by omega),
      formula (by omega) (by omega)]
    ring

variable {r : ℕ}

def amount (e : Legal r) := |e.val.x| + |e.val.y| + |e.val.z|

theorem marginal (v : Vertex r) :
    ∑ e ∈ star edge v, amount e = 2 * (r:ℤ)*(r+1) := by
  obtain ⟨i,x⟩ := v
  obtain ⟨j,k,ij,ik,jk,_,_⟩ := Fibers.others i
  have eq (e : Legal r) (he : e ∈ star edge (i,x)) :
      amount e = |x.val| + |col j e.val| + |col k e.val| := by
    have read (c) : col c ⟨|e.val.x|,|e.val.y|,|e.val.z|⟩ = |col c e.val| := by
      rcases col_cases c with rfl | rfl | rfl <;> rfl
    have a := Burn.permuted_sum ij ik jk ⟨|e.val.x|,|e.val.y|,|e.val.z|⟩
    rwa [read,read,read,mem_edge.mp (mem_filter.mp he).2] at a
  rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib,
    project ij ik jk x (fun _ => |x.val|),project ij ik jk x abs,project ik ij jk.symm x abs]
  linarith [sum_pair x]

def fraction (e : Legal r) : ℝ := amount e / (2 * (r:ℝ)*(r+1))

theorem full (hr : 0 < r) (v : Vertex r) : load edge fraction v = 1 := by
  simp only [load,fraction,div_eq_mul_inv,← sum_mul,← Int.cast_sum,marginal]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

theorem nonnegative (e : Legal r) : 0 ≤ fraction e := by
  unfold fraction amount
  positivity

theorem diffuse (hr : 0 < r) (e : Legal r) : fraction e * (↑(2*r+1:ℕ) : ℝ) ≤ 3 := by
  have b (c) := mem_band.mp (e.property.2 c)
  have size : (amount e : ℝ) ≤ 3*r := by
    have h : amount e ≤ 3*(r:ℤ) := by
      have x := b 0
      have y := b 1
      have z := b 2
      simp only [col] at x y z
      unfold amount
      omega
    exact_mod_cast h
  rw [fraction,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right size (show (0:ℝ) ≤ r by positivity)]

#print axioms full
#print axioms diffuse
end
end Cut.Many
