import Cut.PickFlow

/-!
The expected score gained per trial is the original weighted
score divided by the clock size, up to the survival error.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [DecidableEq V] {P : Table V R}
    {start : Law (State V R)} {p : ℕ → Law (Option R)}
    {r : ℕ → R → ℝ} {M L stop b d : ℕ} {C δ η A : ℝ} {q : ℕ → V → ℝ}
    {a : R → ℝ}

def total (P : Table V R) (a : R → ℝ) := ∑ e ∈ P.rows, P.w e * a e

def weight (P : Table V R) := ∑ e ∈ P.rows, P.w e

structure Test (P : Table V R) (a : R → ℝ) (A : ℝ) : Prop where
  bound : ∀ e ∈ P.rows, |a e| ≤ A
  nonneg : 0 ≤ A

omit [DecidableEq V] in
theorem Test.total_bound (h : P.Test a A) : |P.total a| ≤ A * P.weight := by
  rw [total,weight,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he
  rw [abs_mul,abs_of_nonneg (P.nonneg _ he),mul_comm]
  exact mul_le_mul_of_nonneg_right (h.bound _ he) (P.nonneg _ he)

theorem Plan.mean (t : P.Plan q r p (L*M) stop C) (sp : P.Sparse b d η)
    (wide : 3*(C*3^b+1) ≤ (L : ℝ)) (m : 0 < M) (run : stop ≤ L*M)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (tiny : C*d*η+1/((L*M : ℕ) : ℝ) ≤ δ^(2^L : ℕ))
    (init : ∀ S, P.apart S → start.avg (alive S) = ∏ x ∈ S, q 0 x)
    (zero : start.avg (score a) = 0) (test : P.Test a A) :
    |((L*M : ℕ) : ℝ)*(P.run start p stop).avg (score a) - stop*P.total a| ≤
      stop*(C*A*(δ*2^b)*P.weight) := by
  let m' : ℝ := ((L*M : ℕ) : ℝ)
  let F (i : ℕ) := (P.run start p i).avg (score a)
  let K := C*A*(δ*2^b)*P.weight
  have one (i : ℕ) (hi : i < stop) :
      |m'*(F (i+1)-F i) - P.total a| ≤ K := by
    unfold F m' total K weight
    rw [update (t.draw i hi),← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro e he
    have rate := t.rate i hi
    have err := (t.flight init).track sp wide m run d0 d1 tiny i hi.le
      (P.row e) (P.separate e he)
    have err' := err.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (sp.width e he)) d0)
    have pos := rate.pos _ he
    have s := mul_le_mul (rate.cap _ he) (test.bound _ he) (abs_nonneg _) (pos.trans (rate.cap _ he))
    have rhs := mul_le_mul s err' (abs_nonneg _)
      (mul_nonneg (pos.trans (rate.cap _ he)) test.nonneg)
    have id : r i e * (a e * P.survival start p i (P.row e)) - P.w e * a e =
        r i e * a e * (P.survival start p i (P.row e) - ∏ x ∈ P.row e, q i x) := by
      rw [← rate.pay _ he]
      ring
    simp_rw [gain]
    rw [Law.avg_const_mul,← survival,id,abs_mul,abs_mul,abs_of_nonneg pos]
    exact rhs.trans_eq (by ring)
  have many (i : ℕ) (hi : i ≤ stop) : |m'*F i - i*P.total a| ≤ i*K := by
    induction i with
    | zero => simp [F,Table.run,zero]
    | succ i ih =>
      rw [Nat.cast_succ,show m'*F (i+1) - (i+1)*P.total a =
        m'*F i - i*P.total a + (m'*(F (i+1)-F i)-P.total a) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (ih (by omega)) (one _ hi)).trans_eq (by ring))
  exact many _ le_rfl

#print axioms Plan.mean

end
end Cut.Pick.Table
