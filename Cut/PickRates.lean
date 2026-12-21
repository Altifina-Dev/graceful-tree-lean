import Cut.PickHazard

/-!
Comparison with the independent product. A proposed row meeting
a test set at one point usually brings in only new objects with
independent initial menus. Only pair loads enter the error.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical

variable {V R : Type*} [DecidableEq V] {P : Table V R}
    {q : V → ℝ} {C η z : ℝ} {r : R → ℝ} {H : Finset V → ℝ}
    {S : Finset V} {x : V} {e : R} {b d : ℕ}

private theorem coarse (t : P.Rates q r C) (prob : unit H)
    (he : e ∈ P.through x) (hx : x ∈ S) :
    |P.share r H S e - P.w e * ∏ y ∈ S.erase x, q y| ≤ C * P.w e := by
  have hr := (mem_through.mp he).1
  have pos := t.pos _ hr
  have card : (1 : ℝ) ≤ (S ∩ P.row e).card := by
    exact_mod_cast card_pos.mpr (show (S ∩ P.row e).Nonempty from
      ⟨x,mem_inter.mpr ⟨hx,(mem_through.mp he).2⟩⟩)
  have nn := P.nonneg e hr
  have l := t.good.prod (S.erase x)
  have pf := prob (S ∪ P.row e)
  have a : 0 ≤ P.share r H S e := div_nonneg (mul_nonneg pos pf.1) (by positivity)
  have ac : P.share r H S e ≤ C * P.w e :=
    (div_le_self (mul_nonneg pos pf.1) card).trans
      ((mul_le_of_le_one_right pos pf.2).trans (t.cap _ hr))
  have bc := (mul_le_of_le_one_right nn l.2).trans (le_mul_of_one_le_left nn t.scale)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (mul_nonneg nn l.1)).trans ac,(sub_le_self _ a).trans bc⟩

private theorem local_error (t : P.Rates q r C) (prob : unit H)
    (s : P.Sparse b d η) (sep : P.apart S) (hx : x ∈ S) (hz : 0 ≤ z)
    (err : ∀ T, P.apart T → T.card ≤ S.card+b → |H T - ∏ y ∈ T, q y| ≤ z) :
    |(∑ e ∈ P.through x, P.share r H S e) - P.demand x * ∏ y ∈ S.erase x, q y| ≤
      C*z + C*(S.card*d*η) := by
  have cp : 0 ≤ C := le_trans zero_le_one t.scale
  rw [demand,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show (∑ e ∈ P.through x, (C*z*P.w e +
      C*(if ¬P.free S x e then P.w e else 0))) ≤ C*z + C*(S.card*d*η) from ?_)
  · apply sum_le_sum
    intro e he
    have mem := (mem_through.mp he).1
    have := P.nonneg e mem
    by_cases h : P.free S x e
    · rw [if_neg (not_not.mpr h),mul_zero,add_zero]
      exact t.simple he hx h (err _ (combined sep he hx h)
        ((card_union_le _ _).trans (Nat.add_le_add_left (s.width _ mem) _)))
    rw [if_pos h]
    exact (coarse t prob he hx).trans (le_add_of_nonneg_left (by positivity))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter]
  exact add_le_add (mul_le_of_le_one_right (mul_nonneg cp hz) (s.load x).2)
    (mul_le_mul_of_nonneg_left (s.exceptional S x) cp)

theorem discrepancy (t : P.Rates q r C) (prob : unit H)
    (s : P.Sparse b d η) (sep : P.apart S) (hz : 0 ≤ z)
    (err : ∀ T, P.apart T → T.card ≤ S.card+b → |H T - ∏ y ∈ T, q y| ≤ z) :
    |P.hazard r H S - loss q P.demand S| ≤ C*S.card*z + (C*d*η)*S.card^2 := by
  rw [by_object,loss,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x hx => local_error t prob s sep hx hz err)).trans
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Cut.Pick.Table
