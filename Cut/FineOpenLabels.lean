import Cut.FineOpenBalance
import Cut.FineOpenFill
import Cut.WidePayment

/-!
The actual exceptional edge of a prescribed auxiliary path survives
the shift to the final order. Its two alternating extensions give no
further exceptional edge.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g M W Q G N A : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g M} (d : I.Placement W Q)
    (size : I.n₁ + 2*A*(2*I.k-1) + (I.n₂ + 2*0*(2*I.k-1)) = N+1)

local notation "v" => I.u.resize size
local notation "b" => I.u.changePaths size d.auxiliary

theorem planted_edge {i : Fin m} (hi : i ∈ I.extras) :
    (piece b (true,d.record i)).filter (missed (v).cut) = [I.planted v i] := by
  have eq : missed I.u.cut (leg I.u (I.special i false,I.special i true)) = true := by
    rw [legal_missed (d.special_legal hi)]
    simp [sameColor,special]
  change ((piece d.auxiliary (true,d.record i)).map (I.u.changeEdge size)).filter _ = _
  rw [I.u.relabel_filter size,d.aux_lookup hi,auxSteps,drawSteps,map_append,map_append,
    filter_append,filter_append,
    show (map (leg I.u) (reverseSteps _)).filter _ = [] from
      (d.extra_route hi false).rev.missed_none,
    show (map (leg I.u) (d.extension _ _ _)).filter _ = [] from
      (d.extra_route hi true).missed_none]
  simp only [map_cons,map_nil,filter_cons_of_pos eq,filter_nil,nil_append,append_nil]
  have ok := d.special_legal hi
  change [((I.u.relabel size ((I.special i false).label I.u)),
    I.u.relabel size ((I.special i true).label I.u))] = _
  rw [I.u.relabel_vertex size (x := I.special i false) ok.start,
    I.u.relabel_vertex size (x := I.special i true) ok.finish]
  rfl

theorem fine : Fine (v).cut I.d d.records b := by
  have legal : ∀ i ∈ I.extras, Legal v (I.special i false,I.special i true) := by
    intro i hi
    have old := d.special_legal hi
    exact ⟨old.start,old.finish,old.same,old.exception⟩
  have eq : ((d.records.flatMap fun y => piece b (true,y)).filter (missed (v).cut)) =
      I.extras.map (I.planted v) := by
    rw [records,flatMap_map,filter_flatMap]
    have lift := flatMap_congr (fun i (hi : i ∈ I.extras) => d.planted_edge size hi)
    exact lift.trans ((flatMap_map (I.planted v) (fun x => [x]) I.extras).symm.trans
      (flatMap_singleton' _))
  refine ⟨?_,by rw [eq]; exact I.planted_length v legal,by rw [eq]; exact I.planted_balance v legal,
    by rw [eq]; exact I.planted_matching v legal d.parameters.gap⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
  rw [d.planted_edge size hi]
  simp

include size in
theorem fine_admits {ps qs : List Exchange.Path}
    (ho : Fills I.u false (128*G*h) (d.used false) ps)
    (hi : Fills I.u true (128*G*h) (d.used true) qs)
    (fit : Scale.Fits G B m N h) (large : 10^7 ≤ G)
    (small : I.n₁ + I.n₂ ≤ 12000*(h*(h+B*m))) :
    FineAdmits L p 2 (128*G) K N h I.k I.d (12000*(h*(h+B*m))) := by
  have hh := d.parameters.bands.large_height
  obtain ⟨bound,free,lower⟩ := scale_bounds fit large (by omega) I.lower I.upper
  rw [Nat.mul_assoc 4] at free
  have pre := I.u.relabel_prescribed size (d.prescribed (by omega)) ho hi (d.resized_payments size)
  exact pre.fine_admits (I.u.relabel_fills size ho) (I.u.relabel_fills size hi) I.pieces
    bound (by omega) small (d.fine size)

#print axioms fine
#print axioms fine_admits

end Cut.Join.Grid.Initial.Placement
