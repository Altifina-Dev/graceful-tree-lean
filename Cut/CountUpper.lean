import Cut.CountEncode

/-!
The uniform upper estimates. The error is at most 19N, independently
of the tree and the allowance. For zero classes the same inequalities
hold using Real.log 0 = 0.
-/

noncomputable section

namespace Cut.Count
open G57 Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {N : ℕ}

open Real

private theorem log_bound {b W : ℝ} (hb : 0 ≤ b) (hw : 1 ≤ W)
    (bound : b ≤ ((2*(N : ℝ)+1)*(N+1))*(exp N * (4*(4*√W))^N)) :
    log b ≤ (N : ℝ)/2 * log W + 19*(N : ℝ) := by
  rcases hb.eq_or_lt with h|h
  · rw [← h,log_zero]
    have := log_nonneg hw
    positivity
  have hw' : 0 < W := by linarith
  refine (log_le_log h bound).trans ?_
  rw [show 4*(4*√W) = 16*√W by ring,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,
    log_mul (by norm_num) (by positivity),log_sqrt hw'.le]
  have h₁ := log_le_sub_one_of_pos (show (0 : ℝ) < 2*N+1 by positivity)
  have h₂ := log_le_sub_one_of_pos (show (0 : ℝ) < N+1 by positivity)
  have h₃ := log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg N)]

theorem log_classes (ht : T.IsTree) (hn : Fintype.card V = N+1) {W : ℝ} (hw : 1 ≤ W)
    (P : Label V → Prop)
    (h : ∀ f, Realizes T f → P f → ∃ t ≤ 2*N,
      ∑ e : T.edgeSet, (displacement f t e.val : ℝ)^2 ≤ (N : ℝ) * (16 * W)) :
    log (classes T P).card ≤ (N : ℝ)/2 * log W + 19*N := by
  have a : 1 ≤ 4 * √W := by
    have := sqrt_le_sqrt hw
    rw [sqrt_one] at this
    linarith
  apply log_bound (Nat.cast_nonneg _) hw
  have le : (classes T P).card ≤ (labels T P).card := card_image_le
  refine (Nat.cast_le.mpr le).trans (encoding_bound ht hn a _ ?_)
  intro f hf
  obtain ⟨hl,hp⟩ := (mem_labels T).mp hf
  rw [mul_pow,sq_sqrt (by linarith : 0 ≤ W),show (4 : ℝ)^2 = 16 by norm_num]
  exact h f hl hp

theorem upper_total (ht : T.IsTree) (hn : Fintype.card V = N+1) (hN : 2 ≤ N) :
    log (total T) ≤ (N : ℝ)/2 * log ((leaves T : ℝ)*N) + 19*N := by
  have hf := leaves_ge_two ht (by omega)
  have hw : 1 ≤ (leaves T : ℝ)*N := by
    exact_mod_cast (show 1 ≤ leaves T * N from Nat.mul_pos (by omega) (by omega))
  apply log_classes ht hn hw
  intro f h _
  exact ⟨N,by omega,(plain_moment ht hn hN h).trans (mul_le_mul_of_nonneg_left
    (by linarith) (Nat.cast_nonneg _))⟩

def scale (N f D q : ℕ) : ℝ :=
  (N : ℝ) * (1 + (min (q+(f-D)) f : ℕ)) + (f : ℝ)^2

theorem upper_budget (ht : T.IsTree) (hn : Fintype.card V = N+1)
    (hN : 2 ≤ N) {q : ℕ} (hqn : q ≤ N) :
    log (budget T q) ≤ (N : ℝ)/2 * log (scale N (leaves T) T.maxDegree q) + 19*N := by
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hw : 1 ≤ scale N (leaves T) T.maxDegree q := by
    unfold scale
    rw [mul_add,mul_one,add_assoc]
    exact hn'.trans (le_add_of_nonneg_right (by positivity))
  apply log_classes ht hn hw
  intro f hf hp
  obtain ⟨j,hj,hq⟩ := hp
  by_cases h : q+(leaves T-T.maxDegree) ≤ leaves T
  · refine ⟨2*j+1,by omega,?_⟩
    rw [scale,min_eq_left h,Nat.cast_add]
    exact shifted_moment ht hn hN hf hj hq hqn
  · refine ⟨N,by omega,(plain_moment ht hn hN hf).trans ?_⟩
    rw [scale,min_eq_right (le_of_not_ge h)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h₁ : 0 ≤ (leaves T : ℝ)*N := by positivity
    linarith [sq_nonneg (leaves T : ℝ)]

#print axioms upper_total
#print axioms upper_budget

end Cut.Count
