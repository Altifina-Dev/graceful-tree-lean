import Cut.MixRepairRare

/-!
The perturbation line meets at most eleven forbidden equalities.
When a signed path length is fixed, the two other lengths add to
the gap minus that length. The excluded gap value is precisely what
prevents an identity in their absolute values.
-/

namespace Cut.MixRepair
open Rotation Finset

variable {path : Bool} {M K : ℤ} {z : Port}

theorem leaf_exceptions (a : eligible false M z) :
    Except 3 (fun s => Apart false (candidate false M z s)) := by
  obtain ⟨e,d⟩ := z
  obtain ⟨edge,_,_,ok,_⟩ := a
  change e ∈ [anchorEdge,first,leafEdge] at edge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at edge
  rcases edge with rfl|rfl|rfl <;>
    simp [actual,decode,Asset.Allowed,signedCenter,anchorEdge,first,leafEdge,abs_eq_max_neg] at ok <;>
    apply proper_leaf <;> intro i j hi hj <;>
    simp [candidate,realize,origin,offset,Rotation.read,col,anchorEdge,first,leafEdge,
      xEdge,yEdge,middle,last] at hi hj <;> omega

set_option maxHeartbeats 850000 in
theorem path_exceptions (a : eligible true M z) :
    Except 11 (fun s => Apart true (candidate true M z s)) := by
  obtain ⟨e,d⟩ := z
  obtain ⟨edge,_,_,ok,away⟩ := a
  change e ∈ [anchorEdge,xEdge,yEdge,first,middle,last] at edge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at edge
  rcases edge with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [actual,decode,Asset.Allowed,signedCenter,lengths,anchorEdge,first,middle,last,
      xEdge,yEdge,abs_eq_max_neg,gap] at ok away <;>
    apply proper_path <;> intro i j hi hj <;>
    simp [candidate,realize,origin,offset,Rotation.read,col,anchorEdge,first,leafEdge,
      xEdge,yEdge,middle,last] at hi hj <;> omega

theorem seeds_count (hk : 100000 ≤ K) (a : z ∈ tags path M) :
    K.toNat ≤ 2000*(seeds path M K z).card := by
  have b : Except 11 (fun s => Apart path (candidate path M z s)) := by
    cases path
    · exact (leaf_exceptions (mem_tags.mp a)).relax (by decide)
    · exact path_exceptions (mem_tags.mp a)
  have size := b.count (Icc 1 (K/1000))
  rw [Int.card_Icc] at size
  unfold seeds
  omega

#print axioms seeds_count

end Cut.MixRepair
