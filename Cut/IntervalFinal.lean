import Cut.FiberSpares
import Cut.FiberUnion
import Cut.TileEnd

/-!
A deterministic proof of matching three nearly complete intervals.
The bound is absolute. It is not intended to give useful constants.
-/
namespace Cut.Fibers

theorem interval_principle : Exchange.IntervalPrinciple := by
  apply conclude
  intro m big
  obtain ⟨T,stock⟩ := supply big
  exact join_clear big stock.distinct stock.location stock.full (spares big stock)

end Cut.Fibers

#check Cut.Fibers.interval_principle
#print axioms Cut.Fibers.interval_principle
