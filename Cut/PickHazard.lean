import Cut.PickTable

/-!
One row is proposed at each step. If several objects of S occur
in that row, charge them equal shares of its contribution to the
loss of survival of S.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical

variable {V R : Type*} [DecidableEq V] (P : Table V R)

noncomputable def share (r : R → ℝ) (H : Finset V → ℝ)
    (S : Finset V) (e : R) :=
  r e * H (S ∪ P.row e) / ((S ∩ P.row e).card : ℝ)

noncomputable def hazard (r : R → ℝ) (H : Finset V → ℝ) (S : Finset V) :=
  ∑ e ∈ P.rows, if Disjoint S (P.row e) then 0 else r e * H (S ∪ P.row e)

theorem by_object (r : R → ℝ) (H : Finset V → ℝ) (S : Finset V) :
    P.hazard r H S = ∑ x ∈ S, ∑ e ∈ P.through x, P.share r H S e := by
  simp only [hazard,through,sum_filter]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter,show S.filter (fun x => x ∈ P.row e) = S ∩ P.row e by ext; simp]
  by_cases h : Disjoint S (P.row e)
  · rw [if_pos h,disjoint_iff_inter_eq_empty.mp h,sum_empty]
  rw [if_neg h,sum_const,nsmul_eq_mul,share]
  have pos : 0 < (S ∩ P.row e).card :=
    card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
  exact (mul_div_cancel₀ _ (show ((S ∩ P.row e).card : ℝ) ≠ 0 by positivity)).symm

variable {P} {q : V → ℝ} {C : ℝ} {r : R → ℝ} {H : Finset V → ℝ}
    {S : Finset V} {x : V} {e : R}

structure Rates (P : Table V R) (q : V → ℝ) (r : R → ℝ) (C : ℝ) : Prop where
  good : unit q
  scale : 1 ≤ C
  pos : ∀ e ∈ P.rows, 0 ≤ r e
  cap : ∀ e ∈ P.rows, r e ≤ C * P.w e
  pay : ∀ e ∈ P.rows, r e * ∏ x ∈ P.row e, q x = P.w e

theorem Rates.simple (t : P.Rates q r C) (he : e ∈ P.through x)
    (hx : x ∈ S) (f : P.free S x e) {z : ℝ}
    (err : |H (S ∪ P.row e) - ∏ y ∈ S ∪ P.row e, q y| ≤ z) :
    |P.share r H S e - P.w e * ∏ y ∈ S.erase x, q y| ≤ C * z * P.w e := by
  have meet := meet he hx f
  have dis : Disjoint (P.row e) (S.erase x) := by
    apply disjoint_left.mpr
    intro y hy hz
    have := mem_inter.mpr ⟨mem_of_mem_erase hz,hy⟩
    rw [meet,mem_singleton] at this
    exact (mem_erase.mp hz).1 this
  have eq : S ∪ P.row e = P.row e ∪ S.erase x := by
    ext y
    simp only [mem_union,mem_erase]
    by_cases h : y = x
    · simp [h,(mem_through.mp he).2]
    simp [h,or_comm]
  have hr := (mem_through.mp he).1
  have id : r e * (∏ y ∈ S ∪ P.row e, q y) = P.w e * ∏ y ∈ S.erase x, q y := by
    rw [eq,prod_union dis,← mul_assoc,t.pay e hr]
  rw [share,meet,card_singleton,Nat.cast_one,div_one,← id,← mul_sub,abs_mul,
    abs_of_nonneg (t.pos e hr),mul_right_comm C z]
  exact mul_le_mul (t.cap e hr) err (abs_nonneg _) ((t.pos e hr).trans (t.cap e hr))

end Cut.Pick.Table
