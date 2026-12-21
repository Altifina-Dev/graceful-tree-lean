import Cut.SliceEdges
import Cut.ScaleHighBase

/-!
Lengths at the two ends of the interval. A low result denotes a
short length. A high result records a deficit. Both are measured
in half-units, as are the two exterior positions.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh

def cost (r s : Slot) : Slot :=
  if r.high = s.high then ⟨false,|r.depth-s.depth|⟩ else ⟨true,r.depth+s.depth⟩

theorem cost_comm (r s : Slot) : cost r s = cost s r := by
  unfold cost
  cases r.high <;> cases s.high <;> simp [abs_sub_comm,add_comm]

variable {V : Type*}

def edgeCost (R : Rooting V) (f : V → Slot) (v : V) := cost (f v) (f (R.parent v))

theorem edge_child {R : Rooting V} {x y : V} (e : R.graph.Adj x y) (f : V → Slot) :
    edgeCost R f (child R x y) = cost (f x) (f y) := by
  unfold edgeCost
  rcases child_choice e with ⟨p,h⟩|⟨p,h⟩
  · rw [p,h]
  rw [p,h,cost_comm]

end Cut.Slice
