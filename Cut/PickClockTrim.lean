import Cut.PickClock

/-!
Give zero rate to any row using a rare object. The initial menu
distribution and all incidence data are unchanged.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [DecidableEq V] {P : Table V R}
    {A : V → ℝ} {ε η : ℝ} {b d m stop : ℕ}

def trim (P : Table V R) (A : V → ℝ) (ε : ℝ) : Table V R where
  rows := P.rows
  row := P.row
  near := P.near
  w e := if ∀ x ∈ P.row e, ε ≤ A x then P.w e else 0
  self := P.self
  symm := P.symm
  nonneg e he := by split <;> first | exact le_rfl | exact P.nonneg _ he
  nonempty := P.nonempty
  separate := P.separate

omit [DecidableEq V] in
theorem trim_le (P : Table V R) (A : V → ℝ) (ε : ℝ) (e : R) (he : e ∈ P.rows) :
    (P.trim A ε).w e ≤ P.w e := by
  simp only [trim]
  split
  · exact le_rfl
  exact P.nonneg _ he

omit [DecidableEq V] in
theorem trim_weight (P : Table V R) (A : V → ℝ) (ε : ℝ) :
    (P.trim A ε).weight ≤ P.weight :=
  sum_le_sum (P.trim_le A ε)

theorem trim_demand (P : Table V R) (A : V → ℝ) (ε : ℝ) (x : V) :
    (P.trim A ε).demand x ≤ P.demand x :=
  sum_le_sum (fun e he => P.trim_le A ε e (mem_through.mp he).1)

theorem Sparse.trim (sp : P.Sparse b d η) (A : V → ℝ) (ε : ℝ) :
    (P.trim A ε).Sparse b d η := by
  refine ⟨sp.width,sp.radius,fun x => ⟨?_,(P.trim_demand A ε x).trans (sp.load x).2⟩,
    ?_,sp.small⟩
  · exact sum_nonneg fun e he => (P.trim A ε).nonneg e (mem_through.mp he).1
  intro x y ne
  exact (sum_le_sum (fun e he => P.trim_le A ε e
    (mem_through.mp (mem_filter.mp he).1).1)).trans (sp.pair x y ne)

theorem plan_trim (sp : P.Sparse b d η) (unitA : unit A)
    (leA : ∀ x, P.demand x ≤ A x)
    (hε : 0 < ε) (hε' : ε < 1) (hm : 0 < m)
    (budget : (ε^2)⁻¹ ^ b * P.weight ≤ m) (run : (stop:ℝ) ≤ (1-ε)*m) :
    ∃ q r p, (P.trim A ε).Plan q r p m stop ((ε^2)⁻¹ ^ b) ∧ q 0 = A := by
  apply plan_active (sp.trim A ε) unitA
    (fun x => (P.trim_demand A ε x).trans (leA x)) _ hε hε' hm _ run
  · intro e _ he
    by_contra! h
    obtain ⟨x,hx,ht⟩ := h
    have no : ¬ ∀ y ∈ P.row e, ε ≤ A y := fun h => (not_le_of_gt ht) (h x hx)
    simp [trim,no] at he
  exact (mul_le_mul_of_nonneg_left (P.trim_weight A ε) (by positivity)).trans budget

#print axioms plan_trim

omit [DecidableEq V] in
theorem weight_nonneg (P : Table V R) : 0 ≤ P.weight := sum_nonneg P.nonneg

variable [Fintype V]

private theorem charge_rows (hε : 0 ≤ ε) (g : R → ℝ)
    (bound : ∀ e ∈ P.rows, g e ≤ P.w e)
    (hit : ∀ e ∈ P.rows, 0 < g e → ∃ x ∈ P.row e, P.demand x ≤ ε) :
    ∑ e ∈ P.rows, g e ≤ (Fintype.card V:ℝ) * ε := by
  let c (e : R) (x : V) := if P.demand x ≤ ε then
    (if x ∈ P.row e then P.w e else 0) else 0
  calc
    _ ≤ ∑ e ∈ P.rows, ∑ x, c e x := by
      apply sum_le_sum
      intro e he
      have nn (x : V) (_ : x ∈ univ) : 0 ≤ c e x := by
        unfold c
        split_ifs <;> first | exact le_rfl | exact P.nonneg _ he
      rcases le_or_gt (g e) 0 with h|h
      · exact h.trans (sum_nonneg nn)
      obtain ⟨x,hx,small⟩ := hit e he h
      exact (bound _ he).trans (by simpa [c,hx,small] using single_le_sum nn (mem_univ x))
    _ ≤ ∑ _x : V, ε := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      by_cases h : P.demand x ≤ ε
      · simp only [c,if_pos h,← sum_filter]
        exact h
      simpa [c,h] using hε
    _ = _ := by simp

theorem Sparse.weight_le_card (sp : P.Sparse b d η) :
    P.weight ≤ (Fintype.card V:ℝ) := by
  rw [← mul_one (Fintype.card V:ℝ)]
  apply charge_rows (P := P) zero_le_one _ (fun _ _ => le_rfl)
  intro e he _
  obtain ⟨x,hx⟩ := P.nonempty _ he
  exact ⟨x,hx,(sp.load x).2⟩

theorem trim_loss (leA : ∀ x, P.demand x ≤ A x) (hε : 0 < ε) :
    P.weight - (P.trim A ε).weight ≤ (Fintype.card V:ℝ) * ε := by
  change (∑ e ∈ P.rows, P.w e) - (∑ e ∈ P.rows, (P.trim A ε).w e) ≤ _
  rw [← sum_sub_distrib]
  apply charge_rows (P := P) hε.le _ (fun e he => sub_le_self _ ((P.trim A ε).nonneg e he))
  intro e _ hp
  have bad : ¬ ∀ x ∈ P.row e, ε ≤ A x := by
    intro h
    have eq : (P.trim A ε).w e = P.w e := if_pos h
    rw [eq,sub_self] at hp
    exact lt_irrefl _ hp
  push Not at bad
  obtain ⟨x,hx,small⟩ := bad
  exact ⟨x,hx,(leA x).trans small.le⟩

theorem trim_total {a : R → ℝ} {B : ℝ} (leA : ∀ x, P.demand x ≤ A x)
    (hε : 0 < ε) (test : P.Test a B) :
    |P.total a - (P.trim A ε).total a| ≤ (Fintype.card V:ℝ)*B*ε := by
  calc
    _ ≤ (P.weight - (P.trim A ε).weight)*B := by
      change |(∑ e ∈ P.rows, P.w e * a e) - (∑ e ∈ P.rows, (P.trim A ε).w e * a e)| ≤
        ((∑ e ∈ P.rows, P.w e) - (∑ e ∈ P.rows, (P.trim A ε).w e))*B
      rw [← sum_sub_distrib,← sum_sub_distrib,sum_mul]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro e he
      have nn := sub_nonneg.mpr (P.trim_le A ε e he)
      rw [← sub_mul,abs_mul,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (test.bound _ he) nn
    _ ≤ _ := (mul_le_mul_of_nonneg_right (trim_loss leA hε) test.nonneg).trans_eq (by ring)

#print axioms trim_total

end
end Cut.Pick.Table
