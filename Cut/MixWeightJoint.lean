import Cut.MixWeightAtoms

/-!
The joint mass of the old and new rank consists of a diagonal
remainder and the sampled transitions. Multiplication by H gives
a stochastic kernel, conditional on the old rank.
-/

noncomputable section
namespace Cut.MixWeight.Trade

open Finset

def flow (A : Trade) (H : ℤ) (i : Bool) (x y : ℤ) :=
  ∑ n ∈ samples H with A.rank H i n = x ∧ A.rank H (!i) n = y, weight H n

def hold (A : Trade) (H : ℤ) (i : Bool) (r : ℝ) (x : ℤ) :=
  1/(H : ℝ) - r*atom H (A.rank H i) x

def joint (A : Trade) (H : ℤ) (i : Bool) (r : ℝ) (x y : ℤ) :=
  (if x = y then A.hold H i r x else 0) + r*A.flow H i x y

variable (A : Trade) {H : ℤ} (i : Bool) {r : ℝ} {x y : ℤ}

theorem flow_swap (x y : ℤ) : A.flow H i x y = A.flow H (!i) y x := by
  simp only [flow,Bool.not_not,and_comm]

theorem flow_row (x : ℤ) :
    ∑ y ∈ ranks H, A.flow H i x y = atom H (A.rank H i) x := by
  unfold flow atom
  simp only [← filter_filter]
  exact sum_fiberwise_of_maps_to
    (fun n hn => A.fits (!i) (mem_filter.mp hn).1) (weight H)

theorem flow_col (y : ℤ) :
    ∑ x ∈ ranks H, A.flow H i x y = atom H (A.rank H (!i)) y := by
  simp only [A.flow_swap i]
  exact A.flow_row _ _

theorem hold_nonneg (h : 0 < H) (r0 : 0 ≤ r) (r1 : 8*r ≤ 1) (x : ℤ) :
    0 ≤ A.hold H i r x := by
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (A.rank_atom i h x) r0).trans ?_)
  rw [← mul_div_assoc,mul_comm r]
  exact div_le_div_of_nonneg_right r1 pos.le

theorem joint_nonneg (h : 0 < H) (r0 : 0 ≤ r) (r1 : 8*r ≤ 1) (x y : ℤ) :
    0 ≤ A.joint H i r x y := by
  unfold joint
  apply add_nonneg
  · split
    · exact A.hold_nonneg i h r0 r1 _
    · exact le_rfl
  · apply mul_nonneg r0
    exact sum_nonneg (fun _ m => (weight_bounds h (mem_filter.mp m).1).1)

theorem joint_row (r : ℝ) (hx : x ∈ ranks H) :
    ∑ y ∈ ranks H, A.joint H i r x y = 1/(H : ℝ) := by
  simp only [joint,sum_add_distrib,← mul_sum,flow_row,sum_ite_eq,if_pos hx,hold]
  ring

theorem joint_col (r : ℝ) (hy : y ∈ ranks H) :
    ∑ x ∈ ranks H, A.joint H i r x y =
      1/(H : ℝ) + r * (atom H (A.rank H (!i)) y - atom H (A.rank H i) y) := by
  simp only [joint,sum_add_distrib,← mul_sum,flow_col,sum_ite_eq',if_pos hy,hold]
  ring

theorem label_error (h : 0 < H) (r0 : 0 ≤ r) (hy : y ∈ ranks H) :
    |(∑ x ∈ ranks H, A.joint H i r x y) - 1/(H : ℝ)| ≤ 8*r/H := by
  rw [A.joint_col i r hy,add_sub_cancel_left,abs_mul,abs_of_nonneg r0,mul_comm 8,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ r0
  have p := A.rank_atom i h y
  have q := A.rank_atom (!i) h y
  have a := atom_nonneg (f := A.rank H i) (k := y) h
  have b := atom_nonneg (f := A.rank H (!i)) (k := y) h
  rw [abs_le]
  constructor <;> linarith

theorem balance (r : ℝ) (hy : y ∈ ranks H) :
    (∑ x ∈ ranks H, A.joint H false r x y) +
    (∑ x ∈ ranks H, A.joint H true r x y) = 2/(H : ℝ) := by
  rw [A.joint_col _ r hy,A.joint_col _ r hy]
  simp only [Bool.not_true,Bool.not_false]
  ring

#print axioms joint_nonneg
#print axioms joint_row
#print axioms balance

end Cut.MixWeight.Trade
