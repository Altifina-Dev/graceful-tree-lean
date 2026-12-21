import Cut.CountDegree
import Cut.CountSeries

/-! The integer sums on the edges, centered at twice b. -/

noncomputable section

namespace Cut.Count
open G57 Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {N : ℕ}

def displacement (f : Label V) (t : ℕ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun x y => ((f x).val : ℤ) + (f y).val - t,fun x y => by dsimp; omega⟩

theorem length_real (f : Label V) (x y : V) :
    (edgeLength f s(x,y) : ℝ) = |((f x).val : ℝ) - (f y).val| := by
  rw [edgeLength_mk,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,
    Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem moment (hn : Fintype.card V = N+1) {f : Label V} (hf : Realizes T f)
    {t : ℕ} {b : ℝ} (hb : (t : ℝ) = 2*b) :
    ∑ e : T.edgeSet, (displacement f t e.val : ℝ)^2 =
      (N : ℝ)*(N+1)/2 + 4*(N+1)*(b - N/2)^2 +
      2 * ∑ x, excess T x * ((f x).val - b)^2 := by
  let w (x : V) := ((f x).val - b)^2
  have one (e : Sym2 V) :
      (displacement f t e : ℝ)^2 + (edgeLength f e : ℝ)^2 = 2 * ends w e := by
    induction e using Sym2.ind with
    | _ x y =>
      rw [length_real,sq_abs,ends_pair]
      change (((((f x).val : ℤ) + (f y).val - t : ℤ) : ℝ))^2 + _ = _
      rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,hb]
      unfold w
      ring
  have both := sum_congr (s₁ := (univ : Finset T.edgeSet)) rfl (fun e _ => one e.val)
  rw [sum_add_distrib,← mul_sum,← edge_sum,endpoint_sum,color_second hn hf] at both
  have split : ∑ x, (T.degree x : ℝ) * w x =
      ∑ x, excess T x * w x + 2 * ∑ x, w x := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold excess
    ring
  rw [split] at both
  unfold w at both
  rw [centered_second hn] at both
  linarith only [both]

theorem label_le (hn : Fintype.card V = N+1) (f : Label V) (x : V) :
    ((f x).val : ℝ) ≤ N := by
  exact_mod_cast (show (f x).val ≤ N by have := (f x).isLt; omega)

theorem distance_le (hn : Fintype.card V = N+1) (f : Label V) (x : V)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ N) : |((f x).val : ℝ)-b| ≤ N := by
  have h : (0 : ℝ) ≤ (f x).val := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith [label_le hn f x]

theorem plain_moment (ht : T.IsTree) (hn : Fintype.card V = N+1) (hN : 2 ≤ N)
    {f : Label V} (hf : Realizes T f) :
    ∑ e : T.edgeSet, (displacement f N e.val : ℝ)^2 ≤
      N * (2 * ((leaves T : ℝ) * N)) := by
  have hh : 2 ≤ Fintype.card V := by omega
  have hz : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have aux (x : V) : excess T x * ((f x).val - (N : ℝ)/2)^2 ≤
      upper T x * (N : ℝ)^2 := by
    have hu := distance_le hn f x (b := (N : ℝ)/2) (by linarith) (by linarith)
    refine (mul_le_mul_of_nonneg_right (excess_le x) (sq_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (upper_nn ht hh x)
    exact sq_le_sq.mpr (hu.trans (le_abs_self _))
  have hs := sum_le_sum (s := univ) (fun x _ => aux x)
  rw [← sum_mul,sum_upper ht hh] at hs
  rw [moment hn hf (b := (N : ℝ)/2) (by ring)]
  have h' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith only [hs,mul_le_mul_of_nonneg_right h' hz,sq_nonneg (N : ℝ)]

#print axioms moment
#print axioms plain_moment

end Cut.Count
