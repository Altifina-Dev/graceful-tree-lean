import Cut.JoinStemTargets

/-!
Every listed mark occurs on the local X side. At most one mark can
occur at each position because the full list of positions is simple.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

private theorem parts {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ i ∈ xs, (f i).Sublist (g i)) : (xs.flatMap f).Sublist (xs.flatMap g) := by
  induction xs with
  | nil => exact Sublist.refl _
  | cons i xs ih =>
    obtain ⟨hi,h⟩ := forall_mem_cons.mp h
    exact hi.append (ih h)

private theorem ends {x y : Vertex} {es : List Step} (he : es.map Prod.fst ++ [y] = x :: es.map Prod.snd)
    (hn : 0 < es.length) : x ∈ es.map Prod.fst ∧ y ∈ es.map Prod.snd := by
  cases es with
  | nil => simp at hn
  | cons u us =>
    rw [map_cons,cons_append] at he
    obtain ⟨e,eq⟩ := cons.inj he
    exact ⟨by rw [map_cons,e]; exact mem_cons_self,by rw [← eq]; simp⟩

private theorem twig_mark (s : Bool) {j : ℕ} (hj : j < I.n) (b : Bool) :
    (if I.side (I.endpoint j b) = s then [d.endRank s (I.endTask j b)] else []).Sublist
      ((((d.twigSteps j b).map Prod.snd).filter
        (fun x => x.side == s && x.color == s)).map Vertex.rank) := by
  split
  · subst s
    exact singleton_sublist.mpr (mem_map.mpr ⟨d.finish _ (I.endTask j b),
      mem_filter.mpr ⟨(ends (d.twig_vertices hj b) (d.twig_length hj b).1).2,
        by simp [finish]⟩,rfl⟩)
  · exact nil_sublist _

theorem marks_sublist (s : Bool) : (d.used s).marks.Sublist (d.used s).x := by
  simp only [used,markIndices,points,filter_append,map_append,filter_flatMap,map_flatMap]
  apply Sublist.append
  · apply Sublist.trans _ (sublist_append_right _ _)
    apply parts
    intro j hj
    exact (d.twig_mark s (mem_range.mp hj) false).append (d.twig_mark s (mem_range.mp hj) true)
  split
  · subst s
    apply parts
    intro i hi
    have pos : 0 < (d.auxSteps i).length := by simp [auxSteps]
    have hm := (ends (d.aux_vertices hi) pos).1
    have hs : [d.endRank true (extra (i,false))].Sublist
        ((((d.auxSteps i).map Prod.fst).filter
          (fun x => x.side == true && x.color == true)).map Vertex.rank) :=
      singleton_sublist.mpr (mem_map.mpr ⟨d.finish true (extra (i,false)),
        mem_filter.mpr ⟨hm,rfl⟩,rfl⟩)
    exact hs.append (Sublist.refl [d.endRank true (extra (i,true))])
  · exact nil_sublist _

theorem marks_exact (s : Bool) : (d.used s).marks.length + 1 = 2*I.components s := by
  have := (I.sizes s).some
  change (d.markIndices s).length+1 = _
  rw [d.marks_count]
  cases s <;> simp [components] at * <;> omega

theorem used_y_limit (s : Bool) {x : ℕ} (hx : x ∈ (d.used s).y) : x < I.u.V s := by
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
  have hb : v.rank < I.lastBand s := by
    have h := (d.positions s).subset (mem_append_right _ (mem_map_of_mem hv))
    rw [book] at h
    rcases mem_append.mp h with h | h
    · rcases mem_append.mp h with h | h
      · exact ((d.trunk_bounds s).1 _ h).2
      · have mark : v.rank ∈ (d.used s).marks := d.marked_all s h
        exact ((nodup_append.mp (d.used_tracks s).nd).2.2 _ ((d.marks_sublist s).subset mark)
          _ (mem_map_of_mem hv) rfl).elim
    · simp at h
  have := (I.old_space d.parameters s).2.2.1
  omega

#print axioms marks_sublist
#print axioms used_y_limit

end Cut.Join.Grid.Initial.Placement
