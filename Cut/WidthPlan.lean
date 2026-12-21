import Cut.WidthReserve
import Cut.JoinStemSpacing
import Cut.ScheduleJoin
import Cut.RestRoute

/-!
The scheduling criteria at the two placements. Both openings use
the same length budget and the same terminal width parameter.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}

variable {D T : ℕ}

open Opening.Prepare.Schedule

abbrev Prepared (s : Bool) (b D R n : ℕ) :=
  Profile (I.u.U s) (I.u.V s) (2*I.k-1) I.k b D R (I.dropped s) (I.initialL s)
    (I.finalRank s) (I.k-I.components s) g n (imbalance I.side I.color I.parent s)
    (I.components s) (d.used s).x (d.used s).y (d.used s).marks (d.used s).edges

theorem inner_direct (pr : Prepared d true b D R n)
    (c : Conditions J B h W Q n R)
    (hb : 100000000*h ≤ b) (bound : 2*b+14+8*(3*h+131*h+3) ≤ T) :
    Direct I.u true D R T (d.used true) := by
  apply scheduled_direct (d := I.d) (l := I.l) (H := 131*h) (Z := I.k) pr
  · have := I.inner.high
    omega
  · omega
  · have := I.wide
    omega
  · exact inner_span d
  · exact inner_many d c
  · exact exact_weight d true

theorem lengths (c : Conditions J B h W Q n R) :
    Rest.Lengths (square d false) (h*h) (I.finalRank false) h I.top I.k
      (131*h) (upper h B m) := by
  have hh := d.parameters.bands.large_height
  have hk := I.wide
  refine ⟨rfl,by omega,by omega,?_,?_,?_,?_⟩
  · exact (late_span d false).trans_eq (by ring)
  · intro t lo hi
    exact (outer_direct d c lo hi).1
  · intro t twice early high fin
    exact (outer_direct d c (show h*h ≤ t by omega) fin).2.1 twice high early
  · intro t lo hi
    exact (outer_direct d c lo hi).2.2

#print axioms inner_direct
#print axioms lengths

end Cut.Join.Grid.Width
