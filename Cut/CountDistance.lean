import Cut.CountMoment

/-! The sum of distances from the cut charges at most twice the
order for each edge that misses the cut. -/

noncomputable section

namespace Cut.Count
open G57 Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {N : ℕ}

def distance (f : Label V) (j : ℕ) (x : V) := |((f x).val : ℝ) - ((j : ℝ)+1/2)|

theorem distance_bounds (hn : Fintype.card V = N+1) {j : ℕ} (hj : j+1 < Fintype.card V)
    (f : Label V) (x : V) : 0 ≤ distance f j x ∧ distance f j x ≤ N := by
  have a : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have b : (j : ℝ) + 1 ≤ N := by exact_mod_cast (show j+1 ≤ N by omega)
  exact ⟨abs_nonneg _,distance_le hn f x (by linarith) (by linarith)⟩

theorem distance_edge (hn : Fintype.card V = N+1) {j : ℕ} (hj : j+1 < Fintype.card V)
    (f : Label V) (e : Sym2 V) :
    ends (distance f j) e ≤ (edgeLength f e : ℝ) + if sameSide f j e then 2*(N : ℝ) else 0 := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [ends_pair]
    split
    · linarith [(distance_bounds hn hj f x).2,(distance_bounds hn hj f y).2,
        Nat.cast_nonneg (α := ℝ) (edgeLength f s(x,y))]
    next h =>
      rw [sameSide_mk] at h
      rw [length_real,add_zero]
      have one (u v : V) (hu : (f u).val ≤ j) (hv : j < (f v).val) :
          distance f j u + distance f j v ≤ |((f u).val : ℝ) - (f v).val| := by
        have h₁ : ((f u).val : ℝ) ≤ j := by exact_mod_cast hu
        have h₂ : (j : ℝ)+1 ≤ (f v).val := by exact_mod_cast hv
        unfold distance
        rw [abs_of_nonpos (by linarith : ((f u).val : ℝ) - ((j : ℝ)+1/2) ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ ((f v).val : ℝ) - ((j : ℝ)+1/2)),
          abs_of_nonpos (by linarith)]
        linarith
      by_cases hx : (f x).val ≤ j
      · exact one x y hx (by omega)
      · rw [add_comm,abs_sub_comm]
        exact one y x (by omega) (by omega)

theorem first_distance (hn : Fintype.card V = N+1) {f : Label V} (hf : Realizes T f)
    {j q : ℕ} (hj : j+1 < Fintype.card V) (hq : misses T f j ≤ q) :
    ∑ x, excess T x * distance f j x ≤ 2*(N : ℝ)*q := by
  have he := sum_le_sum (s := T.edgeFinset) (fun e _ => distance_edge hn hj f e)
  rw [endpoint_sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,edge_sum,
    color_first hn hf] at he
  have cut : (misses T f j : ℝ) ≤ q := by exact_mod_cast hq
  unfold misses at cut
  have nn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have fee := mul_le_mul_of_nonneg_right cut (by linarith : 0 ≤ 2 * (N : ℝ))
  have hz : (Fintype.card V : ℝ)^2 / 4 ≤ ∑ x, distance f j x := side_distance hj f
  rw [hn,Nat.cast_succ] at hz
  simp only [excess,sub_mul,sum_sub_distrib,← mul_sum]
  linarith only [he,fee,hz,nn]

#print axioms first_distance

end Cut.Count
