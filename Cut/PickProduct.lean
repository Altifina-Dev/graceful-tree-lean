import Cut.Spread
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
For independent objects with linearly decreasing availability,
the leading loss is the sum of the individual losses. The error
counts pairs, uniformly even at very small probabilities.
-/

namespace Cut.Pick

open Finset

variable {V : Type*} [DecidableEq V]

def unit (q : V → ℝ) := ∀ x, 0 ≤ q x ∧ q x ≤ 1

omit [DecidableEq V] in
theorem unit.prod {q : V → ℝ} (h : unit q) (S : Finset V) :
    0 ≤ ∏ x ∈ S, q x ∧ ∏ x ∈ S, q x ≤ 1 := by
  refine ⟨prod_nonneg (fun x _ => (h x).1),?_⟩
  exact prod_le_one (fun x _ => (h x).1) (fun x _ => (h x).2)

noncomputable def loss (q d : V → ℝ) (S : Finset V) :=
  ∑ x ∈ S, d x * ∏ y ∈ S.erase x, q y

private theorem loss_bounds {q d : V → ℝ} (u : unit q) (l : unit d) (S : Finset V) :
    0 ≤ loss q d S ∧ loss q d S ≤ (S.card : ℝ) := by
  refine ⟨sum_nonneg (fun x _ => mul_nonneg (l x).1 (u.prod _).1),?_⟩
  calc
    _ ≤ ∑ _x ∈ S, (1 : ℝ) := by
      exact sum_le_sum (fun x _ => mul_le_one₀ (l x).2 (u.prod _).1 (u.prod _).2)
    _ = _ := by simp

private theorem loss_insert (q d : V → ℝ) {S : Finset V} {x : V} (hx : x ∉ S) :
    loss q d (insert x S) = d x * (∏ y ∈ S, q y) + q x * loss q d S := by
  rw [loss,sum_insert hx,erase_insert hx,loss,mul_sum]
  congr 1
  apply sum_congr rfl
  intro y hy
  have ne : y ≠ x := fun he => hx (he ▸ hy)
  rw [erase_insert_of_ne ne.symm,prod_insert (fun h => hx (mem_of_mem_erase h))]
  ring

theorem loss_error {q q' d : V → ℝ} (u : unit q) (v : unit q') (l : unit d)
    {m : ℝ} (pos : 0 < m) (step : ∀ x, m * (q x - q' x) = d x) (S : Finset V) :
    |m * ((∏ x ∈ S, q x) - ∏ x ∈ S, q' x) - loss q d S| ≤
      (1 / m) * S.card ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [loss]
  | @insert x S hx ih =>
    let e := m * ((∏ y ∈ S, q y) - ∏ y ∈ S, q' y) - loss q d S
    have one : |q' x * e| ≤ (1/m)*S.card^2 := by
      rw [abs_mul,abs_of_nonneg (v x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (v x).2).trans ih
    have diff : q x - q' x = d x / m := (eq_div_iff pos.ne').mpr (by rw [mul_comm,step])
    have two : |(q x-q' x)*loss q d S| ≤ (1/m)*S.card := by
      rw [diff,abs_of_nonneg (mul_nonneg (div_nonneg (l x).1 pos.le) (loss_bounds u l S).1)]
      exact mul_le_mul (div_le_div_of_nonneg_right (l x).2 pos.le) (loss_bounds u l S).2
        (loss_bounds u l S).1 (by positivity)
    rw [prod_insert hx,prod_insert hx,loss_insert _ _ hx,card_insert_of_notMem hx,Nat.cast_add,
      Nat.cast_one,show m * (q x * (∏ y ∈ S, q y) - q' x * ∏ y ∈ S, q' y) -
        (d x * (∏ y ∈ S, q y) + q x * loss q d S) =
        q' x * e - (q x-q' x) * loss q d S by unfold e; rw [← step x]; ring]
    apply (abs_sub _ _).trans
    apply (add_le_add one two).trans
    have : 0 ≤ (1/m)*((S.card : ℝ)+1) := by positivity
    linarith only [this]

end Cut.Pick
