import Cut.JoinStemRecords

/-!
The chosen ranks, with the two tables read by mark, give a
prescription for the joining lemma.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

theorem labels_perm : (d.points.map (Vertex.label I.u)).Perm
    ((d.used false).labels I.u false ++ (d.used true).labels I.u true) := by
  rw [perm_iff_count]
  intro z
  simp only [Used.labels,used,count_append]
  generalize d.points = vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨s,c,x⟩ := v
    cases s <;> cases c <;>
      simp [Vertex.label,count_cons,-map_map] at ih ⊢ <;> omega

theorem paid_perm : ((drawSteps I.u d.steps).map gap).Perm
    ((d.used false).paid N false ++ (d.used true).paid N true) := by
  rw [perm_iff_count]
  intro z
  have hh := d.legal_steps
  simp only [Used.paid,used,count_append]
  generalize d.steps = es at *
  induction es with
  | nil => simp [drawSteps]
  | cons e es ih =>
    obtain ⟨he,h⟩ := forall_mem_cons.mp hh
    specialize ih h
    unfold drawSteps at *
    cases hs : e.1.side <;> simp [count_cons,legal_gap he,hs,-map_map] at ih ⊢ <;> omega

theorem miss_count : ((drawSteps I.u d.steps).filter (missed I.u.cut)).length = I.d := by
  have add {α : Type} (xs : List α) (f : α → List Step) (n : ℕ)
      (hf : ∀ i ∈ xs, ((drawSteps I.u (f i)).filter (missed I.u.cut)).length = n) :
      ((drawSteps I.u (xs.flatMap f)).filter (missed I.u.cut)).length = xs.length*n := by
    induction xs with
    | nil => simp [drawSteps]
    | cons i xs ih =>
      obtain ⟨hi,h⟩ := forall_mem_cons.mp hf
      specialize ih h
      unfold drawSteps at *
      rw [flatMap_cons,map_append,filter_append,length_append,hi,ih,length_cons,Nat.succ_mul,
        Nat.add_comm]

  have lo := add I.short d.directed 0 (fun _ hi => by rw [(d.directed_spec hi).1.missed_none]; rfl)
  have st := add (range I.n) (fun j => d.twigSteps j false ++ d.twigSteps j true) 0 (by
    intro j hj
    change ((drawSteps _ (_ ++ _)).filter _).length = _
    have a := (d.twig_route (mem_range.mp hj) false).missed_none
    have b := (d.twig_route (mem_range.mp hj) true).missed_none
    unfold drawSteps at *
    rw [map_append,filter_append,a,b]
    rfl)
  have ex := add I.extras d.auxSteps 1 (fun _ => d.piece_miss)
  unfold drawSteps at *
  rw [steps,map_append,map_append,filter_append,filter_append,length_append,length_append,
    lo,st,ex,I.extras_count]
  omega

theorem prescribed {D : ℕ} (hD : 5 ≤ D) :
    Prescribed I.u (d.used false) (d.used true) L p K D h I.d d.connections []
      d.records I.primary I.short I.name d.paths d.stems d.auxiliary := by
  refine Selection.prescribe d.keys d.stems I.selected rfl d.shade_primary (d.stems_spec hD)
    ?_ ?_ (fun _ => d.aux_original) (Perm.of_eq (d.available_eq false))
    (Perm.of_eq (d.available_eq true)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [paths,drawSteps,length_map]
    exact (d.directed_spec hi).2
  · intro i hi
    exact (d.directed_spec hi).1.walk
  · rw [d.labels_eq]
    exact d.labels_perm
  · rw [d.steps_eq]
    exact d.paid_perm
  · rw [d.steps_eq]
    exact d.miss_count
  · simp
  · intro x hx
    exact d.aux_bound hD (by simpa using hx)

#print axioms prescribed

end Cut.Join.Grid.Initial.Placement
