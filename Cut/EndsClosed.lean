import Cut.EndsClosedRange

/-!
Insert the zero sentinel for the root and separate short lengths
from high deficits. Both lists are in outer half-units. The first
two edges of the path account for the two omitted deficits.
-/

namespace Cut.Slice
open G57 ScaleHigh List
open scoped Classical

variable {V : Type*} {R : Rooting V} {w x : V} {A H : Finset V} {χ : V → Bool}
  {S : ℤ} {final : Bool} {f : V → Slot} {v u : V}

theorem Placed.clean_with_root (p : Placed S R w x A χ final H f) :
    (((insert R.root (arcs R H)).toList.map (edgeCost R f))).Nodup := by
  apply (Finset.nodup_toList _).map_on
  intro u hu v hv e
  rw [Finset.mem_toList,Finset.mem_insert] at hu hv
  rcases hu with rfl|a <;> rcases hv with rfl|b
  · rfl
  · exact (p.no_zero b (e.symm.trans (root_zero _ _))).elim
  · exact (p.no_zero a (e.trans (root_zero _ _))).elim
  · exact p.lengths a b e

private theorem split_costs (us : List Slot) :
    ∃ ys ds : List ℤ,
      us.Perm (ys.map Boundary.short ++ ds.map (fun d => ⟨true,d⟩)) := by
  let low := us.filter (fun z => !z.high)
  let high := us.filter (fun z => z.high)
  have cut : (high ++ low).Perm us := filter_append_perm _ _
  refine ⟨low.map Slot.depth,high.map Slot.depth,
    (cut.symm.trans perm_append_comm).trans (Perm.of_eq ?_)⟩
  rw [map_map,map_map]
  symm
  congr 1
  · refine (map_congr_left (g := id) (fun z hz => ?_)).trans (map_id _)
    have h := (mem_filter.mp hz).2
    cases z
    simp [Boundary.short] at h ⊢
    exact h
  · refine (map_congr_left (g := id) (fun z hz => ?_)).trans (map_id _)
    have h := (mem_filter.mp hz).2
    cases z
    simp at h ⊢
    exact h

theorem Placed.boundary (p : Placed S R w x A χ final H f)
    (z : Path R w x χ) (a : Large S) :
    ∃ ys ds : List ℤ, Boundary.Closed S (H.toList.map f) ys ds ∧
      ((insert R.root (arcs R H)).toList.map (edgeCost R f)).Perm
        (ys.map Boundary.short ++ ds.map (fun d => ⟨true,d⟩)) ∧
      (H.toList.map f).length = H.card ∧ ys.length+ds.length = (arcs R H).card+1 := by
  let us := (insert R.root (arcs R H)).toList.map (edgeCost R f)
  obtain ⟨ys,ds,perm⟩ := split_costs us
  have nd := nodup_append.mp (perm.nodup p.clean_with_root)
  have yn : ys.Nodup := Nodup.of_map _ nd.1
  have dn : ds.Nodup := Nodup.of_map _ nd.2.1
  have range (r : Slot) (hr : r ∈ ys.map Boundary.short ++ ds.map (fun d => ⟨true,d⟩)) :
      InRange S r := by
    obtain ⟨v,hv,rfl⟩ := mem_map.mp (perm.symm.subset hr)
    rw [Finset.mem_toList,Finset.mem_insert] at hv
    rcases hv with rfl|m
    · rw [root_zero]
      have := a.room
      simp only [InRange,zero,Bool.false_eq_true,↓reduceIte]
      omega
    · exact p.cost_range z a m
  have low (j : ℤ) (hj : j ∈ ys) : j%2 = 0 ∧ 0 ≤ j ∧ j ≤ 2*ScaleHigh.R S := by
    exact range (Boundary.short j) (mem_append.mpr (.inl (mem_map_of_mem hj)))
  have high (j : ℤ) (hj : j ∈ ds) : j%2 = 0 ∧ 0 ≤ j ∧ j ≤ 3*T S := by
    exact range ⟨true,j⟩ (mem_append.mpr (.inr (mem_map_of_mem hj)))
  have on_path (v : V) (hv : v ∈ insert R.root (arcs R H)) :
      edgeCost R f v ∈ ys.map Boundary.short ++ ds.map (fun d => ⟨true,d⟩) :=
    perm.subset (mem_map_of_mem (Finset.mem_toList.mpr hv))
  have root := on_path R.root (Finset.mem_insert_self _ _)
  have first := on_path w (Finset.mem_insert_of_mem
    (mem_arcs.mpr ⟨p.top.1,z.apart.1,z.first.symm ▸ p.start.1⟩))
  have second := on_path x (Finset.mem_insert_of_mem
    (mem_arcs.mpr ⟨p.endpt.1,z.apart.2.2,z.second.symm ▸ p.top.1⟩))
  rw [root_zero] at root
  simp [Boundary.short,zero] at root
  simp [edgeCost,cost,z.first,p.start.2,p.top.2,zero,Boundary.short] at first
  simp [edgeCost,cost,z.second,p.top.2,p.endpt.2,Boundary.short] at second
  have realized : Realized S ds :=
    ⟨dn,first,second,fun j hj => (high j hj).2,fun j hj => (high j hj).1⟩
  have fresh : R.root ∉ arcs R H := fun m => (mem_arcs.mp m).2.1 rfl
  have size := perm.length_eq
  rw [length_append,length_map,length_map] at size
  simp only [length_map,Finset.length_toList,Finset.card_insert_of_notMem fresh] at size
  refine ⟨ys,ds,⟨realized,?_,?_,?_,yn,root,fun j hj => (low j hj).2,fun j hj => (low j hj).1⟩,
    perm,by simp,size.symm⟩
  · exact (Finset.nodup_toList _).map_on (fun _ hu _ hv eq =>
      p.labels (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv) eq)
  · intro r hr
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hr
    exact (p.outer_even a (Finset.mem_toList.mp hv)).1
  · intro r hr
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hr
    exact (p.outer_even a (Finset.mem_toList.mp hv)).2

#print axioms Placed.boundary

end Cut.Slice
