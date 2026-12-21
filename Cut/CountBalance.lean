import Cut.CountDegree
import Cut.CountSeries

/-!
The degree sums on the two sides can differ only on missed edges.
The sum of the signs on vertices measures the shift of the center.
-/

noncomputable section

namespace Cut.Count
open G57 Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {N : ℕ}

def sign (f : Label V) (j : ℕ) (x : V) : ℝ :=
  if (f x).val ≤ j then 1 else -1

theorem sign_sum (f : Label V) {j : ℕ} (hj : j+1 < Fintype.card V) :
    ∑ x, sign f j x = 2*((j : ℝ)+1) - Fintype.card V := by
  let w (i : ℕ) : ℝ := 2*(if i < j+1 then 1 else 0) - 1
  have one (x : V) : sign f j x = w (f x).val := by
    unfold sign w
    split_ifs <;> norm_num <;> omega
  simp_rw [one]
  rw [label_sum f w]
  unfold w
  rw [sum_sub_distrib,← mul_sum,sum_boole,range_cut hj.le,card_range,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_one]

theorem sign_edge (f : Label V) (j : ℕ) (e : Sym2 V) :
    |ends (sign f j) e| = if sameSide f j e then 2 else 0 := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [ends_pair,sign,sameSide_mk]
    by_cases hx : (f x).val ≤ j <;> by_cases hy : (f y).val ≤ j <;> norm_num [hx,hy]

theorem cut_shift (ht : T.IsTree) (hn : Fintype.card V = N+1)
    {f : Label V} {j q : ℕ} (hj : j+1 < Fintype.card V) (hq : misses T f j ≤ q) :
    |2*((j : ℝ)+1/2) - N| ≤ q + (leaves T : ℝ) := by
  have cross : |∑ x, (T.degree x : ℝ) * sign f j x| ≤ 2*(q : ℝ) := by
    rw [← endpoint_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [sign_edge]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (by norm_num)
  have stray : |∑ x, excess T x * sign f j x| ≤ 2 * (leaves T : ℝ) - 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have one (x : V) : |sign f j x| = 1 := by unfold sign; split <;> norm_num
    simp_rw [abs_mul,one,mul_one]
    exact sum_abs_excess ht (by omega)
  have eq : ∑ x, (T.degree x : ℝ) * sign f j x =
      ∑ x, excess T x * sign f j x + 2 * ∑ x, sign f j x := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold excess
    ring
  rw [eq,sign_sum f hj,hn,Nat.cast_succ] at cross
  rw [abs_le] at cross stray ⊢
  constructor <;> linarith

#print axioms cut_shift

end Cut.Count
