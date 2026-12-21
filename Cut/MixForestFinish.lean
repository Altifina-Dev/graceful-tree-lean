import Cut.MixForestApply
import Cut.MixOpenRealize

/-!
Separated pairs of leaves and their parents give the windows.
The other leaves and the branches can therefore supply all four
of the exchange roles on disjoint vertices.
-/

namespace Cut.MixForest
open MixSupply MixOpen Finset

universe v

theorem realize : Realize.{v} := by
  intro T B A E C D d g low dis sep sp far good deg a₁ a₂ a₃ H p L K F W f n
    regular h old lab count
  exact forest_layouts regular h old lab low dis sep sp far good deg
    (by omega) (count.trans a₂) (count.trans a₃)

theorem byForest (T : Family.{v}) (B : Sets T)
    (x : Mixed T) (h : Hubs T B) (y : Forest T B) : Solved T :=
  forest_of realize T B x h y

#print axioms byForest

end Cut.MixForest
