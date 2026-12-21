import Cut.CountDistance
import Cut.CountBalance
import Mathlib.Tactic.Positivity

/-! Expand the square about the distance of a vertex of largest
degree. Its own contribution to the remainder is zero. -/

noncomputable section

namespace Cut.Count
open G57 Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {N : ℕ}

theorem remainder (ht : T.IsTree) (hn : 2 ≤ Fintype.card V)
    {c : V} (hc : T.maxDegree = T.degree c) {z : V → ℝ}
    (hz : ∀ x, 0 ≤ z x ∧ z x ≤ N) :
    ∑ x, excess T x * (z x - z c)^2 ≤
      ((leaves T - T.maxDegree : ℕ) : ℝ) * (N : ℝ)^2 := by
  have one (x : V) : excess T x * (z x - z c)^2 ≤ upper T x * (N : ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right (excess_le x) (sq_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (upper_nn ht hn x)
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),abs_le]
    constructor <;> linarith [(hz x).1,(hz x).2,(hz c).1,(hz c).2]
  rw [← sum_erase_add _ _ (mem_univ c),sub_self,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero]
  refine (sum_le_sum (fun x _ => one x)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (off_center ht hn hc) (sq_nonneg _)

theorem second_distance (ht : T.IsTree) (hn : Fintype.card V = N+1)
    {f : Label V} (hf : Realizes T f) {j q : ℕ}
    (hj : j+1 < Fintype.card V) (hq : misses T f j ≤ q) :
    ∑ x, excess T x * ((f x).val - ((j : ℝ)+1/2))^2 ≤
      (4*(q : ℝ)+2+((leaves T - T.maxDegree : ℕ) : ℝ)) * (N : ℝ)^2 := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c,hc⟩ := T.exists_maximal_degree_vertex
  have hv : 2 ≤ Fintype.card V := by omega
  let z := distance f j
  have hz : ∀ x, 0 ≤ z x ∧ z x ≤ N := distance_bounds hn hj f
  have eq : ∑ x, excess T x * ((f x).val - ((j : ℝ)+1/2))^2 =
      2 * z c * ∑ x, excess T x * z x - (∑ x, excess T x) * (z c)^2 +
      ∑ x, excess T x * (z x - z c)^2 := by
    rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have h : ((f x).val - ((j : ℝ)+1/2))^2 = (z x)^2 := (sq_abs _).symm
    rw [h]; ring
  rw [eq,sum_excess ht hv]
  have h₁ := mul_le_mul_of_nonneg_left (first_distance hn hf hj hq)
    (show 0 ≤ 2*z c by linarith [(hz c).1])
  have h₂ := mul_le_mul_of_nonneg_right (hz c).2
    (show 0 ≤ 2*(N : ℝ)*q by positivity)
  have h₃ := pow_le_pow_left₀ (hz c).1 (hz c).2 2
  linarith only [h₁,h₂,h₃,remainder ht hv hc hz]

private theorem budget_algebra {n f q b e : ℝ} (hn : 2 ≤ n)
    (hq : 0 ≤ q) (he : 0 ≤ e) (hqn : q ≤ n) (hb : |2*b - n| ≤ q+f) :
    n*(n+1)/2 + 4*(n+1)*(b-n/2)^2 + 2*((4*q+2+e)*n^2) ≤
      n * (16 * (n * (1+(q+e)) + f^2)) := by
  have sq : (2*b-n)^2 ≤ (q+f)^2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
  have small : 4*(b-n/2)^2 ≤ 2*(n*q+f^2) := by
    nlinarith only [sq,sq_nonneg (q-f),mul_le_mul_of_nonneg_right hqn hq]
  have pay := mul_le_mul (show n+1 ≤ 2*n by linarith) small
    (by positivity) (by linarith)
  have nn : 0 ≤ n := by linarith
  linarith only [pay,sq_nonneg n,mul_le_mul_of_nonneg_right hn nn,
    mul_nonneg (sq_nonneg n) hq,mul_nonneg (sq_nonneg n) he,
    mul_nonneg nn (sq_nonneg f)]

theorem shifted_moment (ht : T.IsTree) (hn : Fintype.card V = N+1) (hN : 2 ≤ N)
    {f : Label V} (hf : Realizes T f) {j q : ℕ} (hj : j+1 < Fintype.card V)
    (hq : misses T f j ≤ q) (hqn : q ≤ N) :
    ∑ e : T.edgeSet, (displacement f (2*j+1) e.val : ℝ)^2 ≤
      N * (16 * (N * (1+((q : ℝ)+((leaves T - T.maxDegree : ℕ) : ℝ))) +
      (leaves T : ℝ)^2)) := by
  rw [moment hn hf (b := (j : ℝ)+1/2) (by push_cast; ring)]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (second_distance ht hn hf hj hq) (by norm_num))) ?_
  exact budget_algebra (by exact_mod_cast hN) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast hqn) (cut_shift ht hn hj hq)

#print axioms shifted_moment

end Cut.Count
