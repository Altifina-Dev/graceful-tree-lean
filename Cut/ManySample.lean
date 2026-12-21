import Cut.PickFinal

/-! Independent sampling of rows. Rescale each sampled mass to keep its
mean. A second moment estimate controls the total change of the loads. -/

namespace Cut.Many
open Finset Pick
noncomputable section

structure Rate where
  p : ℝ
  pos : 0 < p
  le : p ≤ 1

namespace Rate
variable (q : Rate) {R : Type} [DecidableEq R] [Fintype R]

def flip : Law Bool where
  mass b := if b then q.p else 1-q.p
  supp := {true,false}
  nonneg b _ := by split <;> linarith [q.pos,q.le]
  norm := by simp

def toss (R : Type) (_ : R) := q.flip

def draw (R : Type) [DecidableEq R] [Fintype R] := menus (q.toss R)

def take (w : R → ℝ) (s : R → Bool) (e : R) : ℝ := if s e then w e/q.p else 0

def centered (w : R → ℝ) (e : R) (s : R → Bool) := q.take w s e - w e

theorem single (e : R) (f : Bool → ℝ) :
    (q.draw R).avg (fun s => f (s e)) = q.p*f true + (1-q.p)*f false := by
  rw [draw,menus_single]
  simp [Law.avg,toss,flip]

theorem mean (w : R → ℝ) (e : R) : (q.draw R).avg (q.centered w e) = 0 := by
  have h := q.pos.ne'
  refine (q.single e (fun b => (if b then w e/q.p else 0) - w e)).trans ?_
  simp only [if_true,Bool.false_eq_true,if_false]
  field_simp
  ring

theorem variance (w : R → ℝ) (e : R) :
    (q.draw R).avg (fun s => q.centered w e s ^ 2) ≤ (w e/q.p)*w e := by
  refine (q.single e (fun b => ((if b then w e/q.p else 0) - w e)^2)).trans_le ?_
  simp only [if_true,Bool.false_eq_true,if_false]
  have h := q.pos
  field_simp
  nlinarith [mul_nonneg h.le (sq_nonneg (w e))]

theorem depends (w : R → ℝ) (e : R) :
    Depends (q.toss R) {e} (q.centered w e) := by
  intro s _ t _ he
  simp only [centered,take,he e (mem_singleton_self _)]

theorem uncorrelated (w : R → ℝ) {e f : R} (ne : e ≠ f) :
    (q.draw R).avg (fun s => q.centered w e s * q.centered w f s) = 0 := by
  have d : Disjoint ({e} : Finset R) {f} := by simp [Ne.symm ne]
  exact (menus_mul _ (q.depends w e) (q.depends w f) d).trans (by
    change (q.draw R).avg _ * (q.draw R).avg _ = _
    rw [mean,zero_mul])

theorem sum_variance (w : R → ℝ) (S : Finset R) :
    (q.draw R).avg (fun s => (∑ e ∈ S, q.centered w e s)^2) ≤
      ∑ e ∈ S, w e/q.p*w e := by
  simp_rw [sq,sum_mul,mul_sum]
  rw [Law.avg_sum]
  refine sum_le_sum fun e he => ?_
  rw [Law.avg_sum,sum_eq_single_of_mem e he (fun _ _ hn => q.uncorrelated w hn.symm)]
  simpa only [sq] using q.variance w e

theorem load_error {w : R → ℝ} {a : ℝ} (S : Finset R) (unit : ∑ e ∈ S, w e = 1)
    (nn : ∀ e, 0 ≤ w e) (pos : 0 < a) (small : ∀ e, w e / q.p ≤ a^2) :
    (q.draw R).avg (fun s => |(∑ e ∈ S, q.take w s e) - 1|) ≤ a := by
  have hv := (q.sum_variance w S).trans
    (sum_le_sum (s := S) (fun e _ => mul_le_mul_of_nonneg_right (small e) (nn e)))
  simp only [centered,sum_sub_distrib,unit,← mul_sum,mul_one] at hv
  have bound (z : ℝ) : 2*a*|z| ≤ z^2+a^2 := by nlinarith [sq_abs z,sq_nonneg (|z|-a)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*a by positivity)
  rw [← Law.avg_const_mul]
  refine ((q.draw R).avg_mono (fun _ _ => bound _)).trans ?_
  rw [Law.avg_add,Law.avg_const]
  linarith

def hit (T : Finset R) (s : R → Bool) : ℝ := ∏ e ∈ T, if s e then (1:ℝ) else 0

omit [DecidableEq R] [Fintype R] in
theorem hit_nonneg (T : Finset R) (s : R → Bool) : 0 ≤ hit T s :=
  prod_nonneg (fun _ _ => by split <;> norm_num)

theorem chance (T : Finset R) : (q.draw R).avg (hit T) = q.p^T.card := by
  let f (e : R) (s : R → Bool) := if s e then (1:ℝ) else 0
  have d (e : R) (_ : e ∈ T) : Depends (q.toss R) {e} (f e) := by
    intro x _ y _ h
    simp [f,h e (mem_singleton_self _)]
  have g (e : R) (_ : e ∈ T) (j : R) (_ : j ∈ T) (n : e ≠ j) :
      Disjoint ({e} : Finset R) {j} := by simp [Ne.symm n]
  have m (e : R) : (q.draw R).avg (f e) = q.p := by
    simpa only [if_true,Bool.false_eq_true,if_false,mul_one,mul_zero,add_zero]
      using q.single e (fun b => if b then 1 else 0)
  refine (menus_prod (q.toss R) T (fun e => {e}) f d g).trans ?_
  change ∏ e ∈ T, (q.draw R).avg (f e) = _
  simp [m]

end Rate

#print axioms Rate.load_error
#print axioms Rate.chance
end
end Cut.Many
