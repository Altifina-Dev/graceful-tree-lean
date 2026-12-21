import Cut.MixWeightPending

/-! Marginals of a corrected window. Pending anchors are visible
to retained positions. Ordinary entries and internal edges count
only on complete tuples. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {path : Bool} {d : Draw} {D : Reserve path} {n : ℕ}

namespace Outcome

def atPos (H : ℤ) (i : Pos path) : Outcome path → ℤ
  | .inl z => z i
  | .inr a => Reserve.endAt H a i

def full (f : Tuple path → ℝ) : Outcome path → ℝ
  | .inl z => f z
  | .inr _ => 0

def pending (f : ℤ → ℝ) : Outcome path → ℝ
  | .inl _ => 0
  | .inr a => f a

end Outcome

theorem Reserve.rows_zero (D : Reserve path) : D.rows (fun _ => 0) = 0 := by
  have t (l : List MixRepair.Row) : (l.map (fun _ => (0 : ℝ))).sum = 0 := by
    induction l <;> simp_all
  rw [Reserve.rows,t,t]
  ring

namespace Correction
variable (K : Correction d D n)

theorem full (e : ℤ) (f : Tuple path → ℝ) :
    (K.law e).avg (Outcome.full f) =
      (d.window path e).avg f - scale d.R n e * D.weight d.H f := by
  simp only [K.avg,Outcome.full,Reserve.rows_zero,mul_zero,add_zero]

theorem pending (e : ℤ) (f : ℤ → ℝ) :
    (K.law e).avg (Outcome.pending f) = scale d.R n e * D.rows (fun u => f u.a) := by
  simp [K.avg,Outcome.pending,Reserve.weight]

theorem retain (e : ℤ) {i : Pos path} (r : retained i) (f : ℤ → ℝ) :
    (K.law e).avg (fun y => f (Outcome.atPos d.H i y)) = (d.entry e).avg f := by
  simp only [K.avg,Outcome.atPos,D.retained_sum K.valid r f,sub_add_cancel]
  exact Pick.menus_single _ i f

theorem full_label (e : ℤ) (i : Pos path) (f : ℤ → ℝ) :
    (K.law e).avg (Outcome.full (fun z => f (z i))) =
      (d.entry e).avg f - scale d.R n e * D.rows (fun u => f (tuple path u i)) := by
  rw [K.full,K.valid.position i f,Draw.window,Pick.menus_single]

theorem full_step (e : ℤ) (i j : Pos path) (h : j.val = i.val+1) (f : ℤ → ℝ) :
    (K.law e).avg (Outcome.full (fun z => f (z j-z i))) =
      (d.entry e).avg (fun a => (d.entry e).avg (fun b => f (b-a))) -
      scale d.R n e * D.rows (fun u => f (tuple path u j-tuple path u i)) := by
  have ne : i ≠ j := by intro n; subst j; omega
  rw [K.full,K.valid.step i j h f,Draw.window,read_pair _ ne (fun a b => f (b-a))]

theorem full_le (e : ℤ) (f : Tuple path → ℝ)
    (b : ∀ z ∈ (d.window path e).supp, 0 ≤ f z) :
    (K.law e).avg (Outcome.full f) ≤ 3/2*(d.window path e).avg f := by
  simp only [Pick.Law.avg,law,support,sum_disjSum,Outcome.full,mul_zero,
    sum_const_zero,add_zero,mul_sum,← mul_assoc]
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (K.tuple_bounds hz).2 (b z hz)

#print axioms retain
#print axioms full_step
#print axioms full_le
end Correction

end Cut.MixWeight
