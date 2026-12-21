import Cut.JoinStemTwigs

/-!
Each exceptional path joins two marks through its planted edge.
It has exactly one edge with both ends on the same side of the cut.
-/

namespace Cut.Join.Grid.Initial

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

theorem mem_extras {i : Fin m} : i ∈ I.extras ↔ i.val < I.d := by
  simp [extras]

theorem extras_nodup : I.extras.Nodup := Finset.nodup_toList _

theorem extras_range : (I.extras.map Fin.val).Perm (range I.d) := by
  apply (perm_ext_iff_of_nodup (I.extras_nodup.map Fin.val_injective) nodup_range).mpr
  intro j
  rw [mem_map,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact I.mem_extras.mp hi
  · intro hj
    exact ⟨⟨j,hj.trans_le I.inner.copies.small⟩,I.mem_extras.mpr hj,rfl⟩

theorem extras_count : I.extras.length = I.d := by
  simpa using I.extras_range.length_eq

theorem extras_perm : (I.extras.map I.ex).Perm I.es := by
  have hh := I.extras_range.map (fun j => (I.es[j]?).getD (0,0))
  rw [map_map] at hh
  refine hh.trans (Perm.of_eq ?_)
  apply List.ext_getElem
  · simp [I.exception_count]
  · intro j _ hj
    simp [getElem?_eq_getElem hj]

theorem special_paid {i : Fin m} (_hi : i ∈ I.extras) :
    paidEdge (I.special i false,I.special i true) = asEdge (b₀ I.d I.l) (I.ex i) := by
  simp [special,paidEdge,asEdge,exRank]

namespace Placement

variable {I} (d : I.Placement W Q)

theorem extra_target {i : Fin m} (hi : i ∈ I.extras) (b : Bool) :
    extra (i,b) ∈ I.targets Q true :=
  I.mem_target.mpr ⟨I.mem_extra.mpr ⟨rfl,I.mem_extras.mp hi⟩,show (2 : Fin 3) ≠ 0 by decide⟩

theorem special_bound {i : Fin m} (hi : i ∈ I.extras) (b : Bool) :
    I.exRank (i,b) < I.lastBand true :=
  (I.ex_band (z := (i,b)) (I.mem_extras.mp hi)).2.trans_le
    ((Nat.le_add_right _ _).trans (I.boundary_room true))

include d in
theorem special_legal {i : Fin m} (hi : i ∈ I.extras) :
    Legal I.u (I.special i false,I.special i true) := by
  refine ⟨d.fits (special_bound hi false) _,d.fits (special_bound hi true) _,rfl,?_⟩
  obtain ⟨_,pl⟩ := I.inner.exceptions
  have pos := (pl.lengths_pos (I.ex_mem (I.mem_extras.mp hi))).1
  simp [special,exRank]
  omega

theorem extra_route {i : Fin m} (hi : i ∈ I.extras) (b : Bool) :
    Route I.u (I.special i b) (d.finish true (extra (i,b)))
      (d.extension true (I.exColor i) (extra (i,b))) := by
  refine d.extension_route (extra_target hi b) (special_bound hi b) ?_
  apply alternate_eq
  simpa only [Nat.zero_add] using (extend_spec h 0 (I.exColor i) true).2

theorem aux_walk {i : Fin m} (hi : i ∈ I.extras) :
    Walk ((d.finish true (extra (i,false))).label I.u)
      ((d.finish true (extra (i,true))).label I.u) (drawSteps I.u (d.auxSteps i)) := by
  rw [auxSteps,drawSteps,map_append,map_append]
  exact (((d.extra_route hi false).rev.walk).append (Walk.one _ _)).append
    (d.extra_route hi true).walk

theorem aux_legal {i : Fin m} (hi : i ∈ I.extras) : ∀ e ∈ d.auxSteps i, Legal I.u e := by
  intro e he
  rcases mem_append.mp he with h | h
  · rcases mem_append.mp h with h | h
    · exact (d.extra_route hi false).rev.legal _ h
    · rw [mem_singleton.mp h]
      exact d.special_legal hi
  · exact (d.extra_route hi true).legal _ h

theorem aux_vertices {i : Fin m} (hi : i ∈ I.extras) :
    (d.auxSteps i).map Prod.fst ++ [d.finish true (extra (i,true))] =
      d.finish true (extra (i,false)) :: (d.auxSteps i).map Prod.snd :=
  walk_vertices (d.finish_fits (extra_target hi false)) (d.finish_fits (extra_target hi true))
    (d.aux_walk hi) (d.aux_legal hi)

theorem legal_steps : ∀ e ∈ d.steps, Legal I.u e := by
  intro e he
  rcases mem_append.mp he with h | h
  · obtain ⟨i,hi,h⟩ := mem_flatMap.mp h
    exact (d.directed_spec hi).1.legal _ h
  rcases mem_append.mp h with h | h
  · obtain ⟨j,hj,h⟩ := mem_flatMap.mp h
    exact (mem_append.mp h).elim ((d.twig_route (mem_range.mp hj) false).legal _)
      ((d.twig_route (mem_range.mp hj) true).legal _)
  · obtain ⟨i,hi,h⟩ := mem_flatMap.mp h
    exact d.aux_legal hi _ h

#print axioms aux_vertices
#print axioms legal_steps

end Placement

end Cut.Join.Grid.Initial
