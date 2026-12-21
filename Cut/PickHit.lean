import Cut.PickCouple
import Cut.PickConcExp

/-!
The expected spread per step is a bounded multiple of the
current discrepancy divided by the clock size.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [DecidableEq V] {P : Table V R}
    {s t : State V R} {a r : R → ℝ} {C A K η : ℝ} {b d m : ℕ} {e : R}
    {p : Law (Option R)} {q : V → ℝ} {U : Finset V}

theorem Draw.hit (h : P.Draw r m p) (rate : P.Rates q r C)
    (sp : P.Sparse b d η) (U : Finset V) :
    m*p.avg (P.touch U) ≤ C*U.card := by
  have eq := h.calc_avg (P.touch U)
  rw [touch,sub_zero] at eq
  rw [eq]
  calc
    _ ≤ ∑ e ∈ P.rows, ∑ x ∈ U, if x ∈ P.row e then r e else 0 := by
      apply sum_le_sum
      intro e he
      have pos := rate.pos _ he
      have ge (x : V) (_ : x ∈ U) : 0 ≤ if x ∈ P.row e then r e else 0 := by
        split <;> linarith
      rw [touch,sub_zero]
      split
      · rw [mul_zero]
        exact sum_nonneg ge
      next h =>
        obtain ⟨x,hx,hxe⟩ := not_disjoint_iff.mp h
        rw [mul_one]
        exact (if_pos hxe : (if x ∈ P.row e then r e else 0) = _).symm.le.trans
          (single_le_sum ge hx)
    _ ≤ ∑ _x ∈ U, C := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← sum_filter]
      have hp := le_trans zero_le_one rate.scale
      have t : ∑ e ∈ P.through x, r e ≤ C * P.demand x := by
        rw [demand,mul_sum]
        exact sum_le_sum (fun e he => rate.cap _ (mem_through.mp he).1)
      exact t.trans (mul_le_of_le_one_right hp (sp.load x).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem Smooth.step {f : State V R → ℝ} (smooth : Smooth f a A K)
    (test : P.Test a A) (hk : 0 ≤ K) (hm : 0 < m)
    (draw : P.Draw r m p) (rate : P.Rates q r C) (sp : P.Sparse b d η) :
    Smooth (fun s => (P.step p s).avg f) a A (K * Real.exp ((b+1)*C/m)) := by
  intro s t U agree
  have pos := le_trans zero_le_one rate.scale
  have nn := test.nonneg
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  let g := gap a A s t U
  have gn : 0 ≤ g := gap_nonneg a nn s t U
  simp only [Table.step,Law.avg_map]
  rw [← Law.avg_sub]
  have bd : ∀ o ∈ p.supp, |f (P.act s o) - f (P.act t o)| ≤
      K*g + K*A*(b+1)*P.touch U o := by
    intro o ho
    cases o with
    | none => simpa [act,touch,g] using smooth s t U agree
    | some e => exact smooth.row test hk agree (draw.allowed e ho) (sp.width e (draw.allowed e ho))
  have avg := p.avg_mono bd
  have absavg (u : Option R → ℝ) : |p.avg u| ≤ p.avg (fun x => |u x|) := by
    rw [Law.avg,Law.avg]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun x hx =>
      by rw [abs_mul,abs_of_nonneg (p.nonneg _ hx)]))
  apply (absavg _).trans
  apply avg.trans
  rw [Law.avg_add,Law.avg_const,Law.avg_const_mul]
  have bound : p.avg (P.touch U) ≤ C*U.card/m := by
    rw [le_div_iff₀ mp,mul_comm]
    exact draw.hit rate sp U
  have fg : A*U.card ≤ g := le_add_of_nonneg_left (abs_nonneg _)
  have e := Real.add_one_le_exp ((b+1)*C/m)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left bound (by positivity))).trans ?_
  calc
    _ = K*g + (K*((b+1)*C/m))*(A*U.card) := by ring
    _ ≤ K*g + (K*((b+1)*C/m))*g :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left fg (by positivity))
    _ = K * ((b+1)*C/m+1)*g := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hk) gn

end
end Cut.Pick.Table
