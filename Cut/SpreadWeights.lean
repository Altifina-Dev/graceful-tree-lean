import Cut.SpreadArray

/-! Marginal correction for the interval and window weights. -/

namespace Cut.Spread
open Finset

/-- Each translation set stays in the corresponding kernel. The interval
or window domain R must contain sums of the initial support and at most
one shift for each rule. -/
theorem correct {V : Type*} [AddCommGroup V] [DecidableEq V]
    (D R : Finset V) (w : V → ℝ) (as : List (Rule V)) (θ B : ℝ)
    (hn : ∀ x ∈ D, 0 ≤ w x) (loads : ∀ a ∈ as, Load D w a θ)
    (size : ∀ a ∈ as, θ ≤ B*a.shifts.card) (fits : cover D as ⊆ R) :
    ∃ z : V → ℝ, (∀ x, |z x| ≤ (2^as.length-1)*B) ∧
      ∀ a ∈ as, ∀ g : ℤ → ℝ, (∑ x ∈ R, z x * g (a.form x)) =
        ∑ x ∈ D, w x * g (a.form x) := by
  let ν := mass D w
  refine ⟨fun x => smooth ν as (atPoint x),?_,?_⟩
  · exact point_bound ν B as (fun a ha => spread_one D w hn (loads a ha) (size a ha))
  · intro a ha g
    exact (on_smooth (on_mass D w) as R fits (g ∘ a.form)).symm.trans (marginals ν as a ha g)

end Cut.Spread

#print axioms Cut.Spread.correct
