import Cut.JoinStemKeys

/-!
Compare the lists in the joining lemma with the lists of vertices,
steps and marks of the two openings.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

theorem available_eq (s : Bool) :
    available d.connections (if s then d.records else []) s = offsets I.u s (d.used s) := by
  simp only [available,connections,links,offsets,used,markIndices,map_append,map_flatMap,flatMap_map]
  apply congrArg₂ (· ++ ·)
  · apply flatMap_congr
    intro j _
    simp only [Link.marks,Incidence.marks,makeLink,catchAt,keys,endpoint,attached,Bool.false_eq_true,
      if_false,if_true,apply_ite (List.map _)]
    split_ifs <;> simp_all only [map_nil,map_cons,key,lastKey,endRank]
  · cases s <;> simp [records,Aux.marks,record,key,lastKey,endRank,flatMap_map,map_flatMap]

theorem marks_count (s : Bool) : (d.markIndices s).length =
    if s then 1+2*I.d else 2*I.n-1 := by
  have hh := congrArg List.length (d.available_eq s)
  have hc := I.selected.mark_count d.keys d.stems
  have he : (d.records.flatMap Aux.marks).length = 2*I.d := by
    rw [← I.extras_count]
    unfold records
    generalize I.extras = xs
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [map_cons,flatMap_cons,length_append,ih,length_cons]; simp [Aux.marks]; omega
  rw [available,length_append,offsets,length_map] at hh
  cases s
  · simpa only [connections,hc.2,Bool.false_eq_true,if_false,flatMap_nil,length_nil,Nat.add_zero,
      used] using hh.symm
  · simpa only [connections,hc.1,if_true,he,used] using hh.symm

theorem marks_length (s : Bool) : (d.markIndices s).length ≤ 3*m := by
  have hn := I.selected.split.length_eq
  rw [length_append,length_map,length_range,length_finRange] at hn
  have := I.inner.copies.small
  have := d.parameters.size
  rw [d.marks_count]
  split <;> omega

theorem steps_eq : I.short.flatMap d.paths ++ oldEdges d.stems d.auxiliary d.connections []
    d.records = drawSteps I.u d.steps := by
  simp only [drawSteps,steps,map_append,map_flatMap,oldEdges,connections,links,stock,tagged,
    records,map_nil,nil_append,flatMap_map]
  apply congrArg (fun z => _ ++ z)
  apply congrArg₂ (· ++ ·)
  · apply flatMap_congr
    intro j hj
    exact congrArg₂ (· ++ ·) (d.stems_lookup (mem_range.mp hj) false)
      (d.stems_lookup (mem_range.mp hj) true)
  · apply flatMap_congr
    intro i hi
    exact d.aux_lookup hi

theorem labels_eq :
    principals I.primary ++ interiors d.paths I.short ++
      d.connections.flatMap (stemVertices d.stems) ++
      (stock [] d.records).flatMap (Join.points I.u d.auxiliary) =
      d.points.map (Vertex.label I.u) := by
  simp only [points,map_append,map_flatMap,connections,links,stock,tagged,records,map_nil,nil_append,
    flatMap_map]
  apply congrArg₂ (· ++ ·)
  · apply congrArg₂ (· ++ ·)
    · apply congrArg₂ (· ++ ·)
      · simp only [principals,map_cons,map_map]
        rfl
      · apply flatMap_congr
        intro i _
        simp only [paths,drawSteps,map_map,map_tail]
        rfl
    · apply flatMap_congr
      intro j hj
      have hh (b) := congrArg (List.map Prod.snd) (d.stems_lookup (mem_range.mp hj) b)
      simp only [drawSteps,map_map] at hh
      simp only [map_map]
      exact congrArg₂ (· ++ ·) (hh false) (hh true)
  · apply flatMap_congr
    intro i hi
    rw [Join.points,d.aux_lookup hi,drawSteps,map_map,map_map,map_cons,map_nil,
      d.finish_label (extra_target hi true)]
    rfl

#print axioms marks_length
#print axioms labels_eq
#print axioms steps_eq

end Cut.Join.Grid.Initial.Placement
