import Cut.CountClass
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sums over labels and edge colors. -/

noncomputable section

namespace Cut.Count
open G57 Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {N : ℕ}

theorem label_sum (f : Label V) (w : ℕ → ℝ) :
    ∑ x, w (f x).val = ∑ i ∈ range (Fintype.card V), w i :=
  (f.sum_comp (fun i => w i.val)).trans (Fin.sum_univ_eq_sum_range w _)

theorem color_sum {f : Label V} (hf : Realizes T f) (w : ℕ → ℝ) :
    ∑ e : T.edgeSet, w (edgeLength f e.val) =
      ∑ i ∈ range (Fintype.card V - 1), w (i+1) := by
  obtain ⟨d,hd⟩ := hf
  have one (e : T.edgeSet) : edgeLength f e.val = (d e).val + 1 := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ x y => exact hd x y (T.mem_edgeSet.mp he)
  simp_rw [one]
  exact (d.sum_comp (fun i => w (i.val+1))).trans
    (Fin.sum_univ_eq_sum_range (fun i => w (i+1)) _)

theorem range_first (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) = n * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem range_second (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ)^2 = n * ((n : ℝ) - 1) * (2*n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem color_first {f : Label V} (hn : Fintype.card V = N+1) (hf : Realizes T f) :
    ∑ e : T.edgeSet, (edgeLength f e.val : ℝ) = (N : ℝ) * (N+1) / 2 := by
  rw [color_sum hf (fun i => (i : ℝ)),hn,Nat.add_sub_cancel]
  simp only [Nat.cast_add,Nat.cast_one,sum_add_distrib,range_first,sum_const,card_range,nsmul_eq_mul]
  ring

theorem color_second {f : Label V} (hn : Fintype.card V = N+1) (hf : Realizes T f) :
    ∑ e : T.edgeSet, (edgeLength f e.val : ℝ)^2 = (N : ℝ) * (N+1) * (2*N+1) / 6 := by
  rw [color_sum hf (fun i => (i : ℝ)^2),hn,Nat.add_sub_cancel]
  have h := range_second (N+1)
  rw [sum_range_succ',Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Nat.cast_succ] at h
  rw [h]
  ring

theorem centered_second (hn : Fintype.card V = N+1) (f : Label V) (b : ℝ) :
    ∑ x, ((f x).val - b)^2 =
      (N : ℝ) * (N+1) * (N+2)/12 + (N+1)*(b - N/2)^2 := by
  rw [label_sum f (fun i => ((i : ℝ)-b)^2),hn]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    ← sum_mul,← mul_sum,range_first,range_second,Nat.cast_succ]
  ring

theorem range_cut {a n : ℕ} (h : a ≤ n) :
    (range n).filter (fun i => i < a) = range a := by
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem side_distance {j : ℕ} (hj : j+1 < Fintype.card V) (f : Label V) :
    ((Fintype.card V : ℝ))^2 / 4 ≤
      ∑ x, |((f x).val : ℝ) - ((j : ℝ)+1/2)| := by
  rw [label_sum f (fun i => |(i : ℝ) - ((j : ℝ)+1/2)|)]
  let b := (j : ℝ)+1/2
  have h (i : ℕ) : |(i : ℝ)-b| =
      (i : ℝ)-b + if i < j+1 then 2*(b-i) else 0 := by
    split
    next hi =>
      have : (i : ℝ) ≤ j := by exact_mod_cast (show i ≤ j by omega)
      rw [abs_of_nonpos (by unfold b; linarith : (i : ℝ) - b ≤ 0)]
      ring
    next hi =>
      have : (j : ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      rw [abs_of_nonneg (by unfold b; linarith : 0 ≤ (i : ℝ) - b)]
      ring
  change _ ≤ ∑ i ∈ range (Fintype.card V), |(i : ℝ)-b|
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter,range_cut hj.le,← mul_sum,sum_sub_distrib,
    sum_sub_distrib,range_first,range_first,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_succ]
  unfold b
  nlinarith [sq_nonneg ((Fintype.card V : ℝ)-2*((j : ℝ)+1))]

#print axioms color_second
#print axioms side_distance

end Cut.Count
