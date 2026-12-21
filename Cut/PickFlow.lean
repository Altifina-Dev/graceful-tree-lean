import Cut.PickStep
import Cut.PickControl

/-!
The actual row selection process satisfies the survival recurrence.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [DecidableEq V] (P : Table V R)

theorem one_survival (S : Finset V) (s : State V R) (e : R) :
    alive S s - alive S (P.takeRow s e) =
      if Disjoint S (P.row e) then 0 else alive (S ∪ P.row e) s := by
  by_cases h : P.row e ⊆ s.1
  · have eq : S ⊆ s.1 \ P.row e ↔ S ⊆ s.1 ∧ Disjoint S (P.row e) := by
      exact ⟨fun a => ⟨a.trans sdiff_subset,sdiff_disjoint.mono_left a⟩,
        fun a x hx => mem_sdiff.mpr ⟨a.1 hx,disjoint_left.mp a.2 hx⟩⟩
    rw [takeRow,if_pos h]
    simp only [alive,eq,union_subset_iff,h,and_true]
    by_cases ok : Disjoint S (P.row e) <;> simp [ok]
  simp [alive,takeRow,h,union_subset_iff]

def run (start : Law (State V R)) (p : ℕ → Law (Option R)) : ℕ → Law (State V R)
  | 0 => start
  | i+1 => (run start p i).bind (P.step (p i))

def survival (start : Law (State V R)) (p : ℕ → Law (Option R)) (i : ℕ) (S : Finset V) :=
  (P.run start p i).avg (alive S)

variable {P} {start : Law (State V R)} {p : ℕ → Law (Option R)}
    {r : ℕ → R → ℝ} {m stop : ℕ} {C : ℝ} {q : ℕ → V → ℝ}

theorem update (h : P.Draw (r i) m (p i)) (start : Law (State V R)) (f : State V R → ℝ) :
    m*((P.run start p (i+1)).avg f - (P.run start p i).avg f) =
      ∑ e ∈ P.rows, r i e * (P.run start p i).avg (fun s => f (P.takeRow s e) - f s) := by
  rw [run,Law.avg_bind,← Law.avg_sub,← Law.avg_const_mul]
  simp_rw [h.transition]
  rw [Law.avg_sum]
  exact sum_congr rfl fun e _ => Law.avg_const_mul _ _ _

structure Plan (P : Table V R) (q : ℕ → V → ℝ) (r : ℕ → R → ℝ) (p : ℕ → Law (Option R))
    (m stop : ℕ) (C : ℝ) : Prop where
  scale : 1 ≤ C
  pos : 0 < m
  rate : ∀ i < stop, P.Rates (q i) (r i) C
  room : ∀ i ≤ stop, unit (q i)
  step : ∀ i < stop, ∀ x, m*(q i x-q (i+1) x) = P.demand x
  draw : ∀ i < stop, P.Draw (r i) m (p i)

theorem Plan.flight (t : P.Plan q r p m stop C)
    (init : ∀ S, P.apart S → start.avg (alive S) = ∏ x ∈ S, q 0 x) :
    P.Flight q r (P.survival start p) m stop C := by
  refine ⟨t.scale,t.pos,t.rate,t.room,?_,init,t.step,?_⟩
  · intro i _ S
    refine ⟨Law.avg_nonneg _ ?_,Law.avg_le _ ?_⟩ <;> intro s _ <;>
      simp only [alive] <;> split <;> norm_num
  intro i hi S
  unfold survival
  have eq := update (t.draw i hi) start (alive S)
  rw [← neg_sub,mul_neg,eq,← sum_neg_distrib,hazard]
  apply sum_congr rfl
  intro e _
  rw [← mul_neg,← neg_one_mul,← Law.avg_const_mul]
  simp_rw [neg_one_mul,neg_sub,one_survival]
  by_cases d : Disjoint S (P.row e) <;> simp [d]

end
end Cut.Pick.Table
