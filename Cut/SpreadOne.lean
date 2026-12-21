import Cut.Spread

/-! The first averaging operation converts a bound on a one-dimensional
load into a bound at a point in all coordinates. -/
namespace Cut.Spread

open Finset
variable {V : Type*} [AddCommGroup V] [DecidableEq V]

noncomputable def mass (D : Finset V) (w : V → ℝ) : Mass V :=
  fun f => ∑ x ∈ D, w x * f x

def Load (D : Finset V) (w : V → ℝ) (a : Rule V) (θ : ℝ) :=
  ∀ c, (∑ x ∈ D, if a.form x = c then w x else 0) ≤ θ

theorem point_energy (D : Finset V) (w : V → ℝ) (a : Rule V) (y : V) :
    avg a.shifts (mass D w) (atPoint y) =
      (∑ x ∈ D, if y-x ∈ a.shifts then w x else 0) / a.shifts.card := by
  unfold avg mass
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  simp [atPoint,← eq_sub_iff_add_eq',mul_ite]

theorem spread_one (D : Finset V) (w : V → ℝ) (hn : ∀ x ∈ D, 0 ≤ w x)
    {a : Rule V} {θ B : ℝ} (load : Load D w a θ) (size : θ ≤ B*a.shifts.card) :
    Bounded (avg a.shifts (mass D w)) B := by
  intro y
  have hp : (0:ℝ) < a.shifts.card := by exact_mod_cast a.has.card_pos
  rw [point_energy,abs_of_nonneg,div_le_iff₀ hp]
  · apply le_trans _ ((load (a.form y)).trans size)
    apply sum_le_sum
    intro x hx
    by_cases h : y-x ∈ a.shifts
    · have he := a.ker _ h
      rw [map_sub,sub_eq_zero] at he
      simp [h,he]
    · rw [if_neg h]
      split <;> first | exact hn x hx | exact le_rfl
  · apply div_nonneg _ hp.le
    exact sum_nonneg (fun x hx => by split <;> first | exact hn x hx | exact le_rfl)

end Cut.Spread

#print axioms Cut.Spread.spread_one
