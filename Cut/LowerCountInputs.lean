import Cut.Routing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The matching input to the lower count. Separation is required on
the actual p positions, so no extensions outside that range are
counted as choices.
-/

namespace Cut.Count

def Many : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ p r : ℕ, p = 2*r+1 → n₀ ≤ p →
    ∃ S : Finset (ℕ → ℕ), S.Nonempty ∧
      (∀ w ∈ S, Exchange.Admissible p r w) ∧
      (∀ f ∈ S, ∀ g ∈ S, (∀ i < p, f i = g i) → f = g) ∧
      (1-ε)*p*Real.log p ≤ Real.log S.card

end Cut.Count
