import Cut.MixCopiesEventually
import Cut.MixOpenRealize

/-! The copies alternative of the mixed-density proof. The
supplier may be a single hub or a family with uniformly
sublinear multiplicities. -/
namespace Cut.MixCopies
open MixSupply

universe v

theorem solved {T : Family.{v}} {B : Sets T}
    (x : Mixed T) (h : Hubs T B) (s : Copies T B) : Solved T :=
  copies_of (@MixOpen.copy_layouts) x h s

#print axioms solved

end Cut.MixCopies
