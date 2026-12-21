import Cut.WidthPrepared
import Cut.RestJoin

/-!
Both strip constructions at the selected scale, with no external
hypotheses on the placement, widths, or strip decompositions.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}

variable {D T : ℕ}

open Opening.Prepare.Schedule

universe u

theorem both (c : Conditions J B h W Q n R)
    (big : 10000000000000000*(B*B)*(n*n) ≤ h) (size : Schedule.Size n D)
    (gap : 1000000*n*n ≤ g) (hb : 100000000*h ≤ b)
    (bound : 2*b+14+8*(3*h+131*h+3) ≤ T) :
    Strips I.u false D R T (d.used false) ∧ Strips I.u true D R T (d.used true) := by
  refine ⟨?_,inner d c size gap hb bound⟩
  exact scheduled_rest (h := h) (prepared d c size gap hb false) (by omega) bound
    (lengths d c) (funding d c big hb) (exact_weight d false)

theorem prescribe : Prescribe.{u} := by
  apply prescribe_of_fixed
  intro D R m K J B E h g N W Q n p L I d cfg
  exact both d cfg.conditions cfg.big cfg.size cfg.gap le_rfl
    (limit (by have := d.parameters.bands.large_height; omega))

#check prescribe
#print axioms both
#print axioms prescribe

end Cut.Join.Grid.Width
