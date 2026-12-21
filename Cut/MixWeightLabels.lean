import Cut.MixWeightFinal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The split is a stochastic transition at every old rank. On
combining the two supplies the labels remain exactly uniform.
Independent additive offsets bound the conditional mass of each
tuple even if the earlier ranks had arbitrary dependence.
-/

noncomputable section
namespace Cut.MixWeight
open Finset

variable {H R x : ℤ}

namespace Trade

def kernel (A : Trade) (H : ℤ) (i : Bool) (r : ℝ) (x y : ℤ) :=
  (H : ℝ) * A.joint H i r x y

theorem stochastic (A : Trade) (h : 0 < H) (i : Bool) {r : ℝ} (a : 0 ≤ r) (b : 8*r ≤ 1)
    (hx : x ∈ ranks H) :
    (∀ y, 0 ≤ A.kernel H i r x y) ∧ (∑ y ∈ ranks H, A.kernel H i r x y) = 1 ∧
    ∀ y, 1/(H : ℝ) * A.kernel H i r x y = A.joint H i r x y := by
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  refine ⟨fun y => mul_nonneg pos.le (A.joint_nonneg _ h a b x y),?_,?_⟩
  · rw [show (∑ y ∈ ranks H, A.kernel H i r x y) =
        H * ∑ y ∈ ranks H, A.joint H i r x y by simp only [kernel,mul_sum],joint_row _ _ r hx]
    field_simp
  · intro y
    unfold kernel
    field_simp

end Trade

namespace Deal

def labels (D : Deal) (H : ℤ) (m : ℝ) (n t : ℕ) (y : ℤ) :=
  n * (∑ x ∈ ranks H, D.trade.joint H false (intensity m n) x y) +
  t * (∑ x ∈ ranks H, D.trade.joint H true (intensity m t) x y)

end Deal

namespace Scheme

def labels (p : Scheme) (H : ℤ) (others : ℕ) (y : ℤ) :=
  others/(H : ℝ) + p.T.I.labels H (p.T.massI p.s) p.n p.t y +
    p.T.II.labels H (p.T.massII p.s) p.u p.v y

def vertices (p : Scheme) (others : ℕ) := others+p.n+p.t+p.u+p.v

theorem Valid.balanced {p : Scheme} (v : p.Valid) (others : ℕ) (hx : x ∈ ranks H) :
    p.labels H others x = p.vertices others/(H : ℝ) := by
  rw [labels,Deal.labels,Deal.labels,p.T.I.label_balance hx v.first v.second,
    p.T.II.label_balance hx v.third v.fourth,vertices]
  push_cast
  ring

theorem Valid.after_noise {p : Scheme} (v : p.Valid) (h : 0 < H) (r : 0 ≤ R)
    (others : ℕ) (j : ℤ) :
    shifted H R (p.labels H others) j ≤ p.vertices others/(H : ℝ) := by
  have b : Point H (p.labels H others) (p.vertices others/(H : ℝ)) := by
    intro x hx
    rw [v.balanced others hx]
    exact ⟨by positivity,le_rfl⟩
  exact (b.shifted_bounds (by positivity) r j).2

end Scheme

def conditional (R e z y : ℤ) := mean R (fun t => hit y (z+t-e))

theorem conditional_bounds (r : 0 ≤ R) (e z y : ℤ) :
    0 ≤ conditional R e z y ∧ conditional R e z y ≤ 1/span R := by
  have eq (t : ℤ) : hit y (z+t-e) = if t = y+e-z then 1 else 0 := by
    simp only [hit,show z+t-e = y ↔ t = y+e-z by omega]
  have pos := span_pos r
  simp only [conditional,mean,eq,sum_ite_eq']
  split <;> exact ⟨by positivity,div_le_div_of_nonneg_right (by norm_num) pos.le⟩

theorem tuple_bound {I Ω : Type*} (r : 0 ≤ R) (e : ℤ) (s : Finset I) (y : I → ℤ)
    (d : Finset Ω) (z : Ω → I → ℤ) (w : Ω → ℝ)
    (a : ∀ o ∈ d, 0 ≤ w o) (b : ∑ o ∈ d, w o = 1) :
    (∑ o ∈ d, w o * ∏ i ∈ s, conditional R e (z o i) (y i)) ≤
      (1/span R)^s.card := by
  have step (o : Ω) (ho : o ∈ d) :=
    mul_le_mul_of_nonneg_left (prod_le_prod (s := s)
      (fun i _ => (conditional_bounds r e (z o i) (y i)).1)
      (fun i _ => (conditional_bounds r e (z o i) (y i)).2)) (a o ho)
  have := sum_le_sum step
  rwa [prod_const,← sum_mul,b,one_mul] at this

#print axioms Trade.stochastic
#print axioms Scheme.Valid.after_noise
#print axioms tuple_bound

end Cut.MixWeight
