import Cut.MixInputRosterPathSupply
import Cut.MixOpenRealize

/-! The path case of the positive-fractions argument. -/

namespace Cut.MixInput
open MixSupply

universe v

theorem byPaths (T : Family.{v}) (x : Mixed T) (y : Paths T) : Solved T :=
  paths_of (@MixOpen.path_layouts) T x y

#print axioms byPaths

end Cut.MixInput
