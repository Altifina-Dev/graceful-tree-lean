import Cut.WidthUniform
import Cut.JoinStemProfile

/-!
The selected vertices and edges of both placed forests satisfy the
strip scheduling profile with a common length bound.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}

variable {D T : ℕ}

open Opening.Prepare.Schedule

variable (c : Conditions J B h W Q n R)
    (size : Schedule.Size n D) (gap : 1000000*n*n ≤ g) (hb : 100000000*h ≤ b)
include c size gap hb

theorem prepared (s : Bool) : Prepared d s b D R n :=
  ⟨d.placed s,d.bottom s,d.top s _ _,d.spacing s,size,gap,ready_long (I := I) c s,
    ready_space d c s,ready_width d c s hb (d.used_tracks s).nd (d.used_payments s),
    ready_finish d c s⟩

theorem inner (bound : 2*b+14+8*(3*h+131*h+3) ≤ T) :
    Strips I.u true D R T (d.used true) :=
  (inner_direct d (prepared d c size gap hb true) c hb bound).strips

#print axioms prepared
#print axioms inner

end Cut.Join.Grid.Width
