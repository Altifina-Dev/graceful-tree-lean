import Cut.FineGraphColor

/-!
Count the two kinds of exceptional edges and the two vertex classes
on each concrete skeleton chain, including its terminal vertex.
-/

namespace Cut.Count

open List Join G57

variable {m N c r : ℕ} {tip : Option (Fin m) → ℕ} {w : Fin m → List Edge}
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain) {f : Label V}

private theorem fin_range (n : ℕ) : (finRange n).map Fin.val = range n := by
  apply ext_getElem (by simp)
  intro i _ _
  rw [getElem_map,getElem_finRange,getElem_range]
  rfl

theorem chain_map (h : Words (S.lengths e) (S.shape e) N c r tip w)
    (val : ∀ z, (f (S.vertices e z)).val = h.value z) (i : Fin m) :
    (chainEdges S e i).map (fun z => ((f z.1).val,(f z.2).val)) = w i := by
  rw [chainEdges,map_map]
  apply ext_getElem (by rw [length_map,length_finRange,h.size])
  intro j _ hj
  rw [getElem_map,getElem_finRange]
  simp only [Function.comp_def,val,h.next_value]
  rfl

theorem chain_exception_counts (h : Words (S.lengths e) (S.shape e) N c r tip w)
    (val : ∀ z, (f (S.vertices e z)).val = h.value z)
    (bal : ∀ i, balance c (w i) = 0) (i : Fin m) :
    ((chainEdges S e i).filter fun z => lower f c z.1 && lower f c z.2).length =
      ((chainEdges S e i).filter fun z => !lower f c z.1 && !lower f c z.2).length := by
  have he := equal_exceptions (bal i)
  rw [← chain_map S e h val,filter_map,filter_map,length_map,length_map] at he
  exact he

theorem chain_initial_counts (h : Words (S.lengths e) (S.shape e) N c r tip w)
    (val : ∀ z, (f (S.vertices e z)).val = h.value z)
    (bal : ∀ i, balance c (w i) = 0) (i : Fin m) (b : Bool) :
    (((chainEdges S e i).map Prod.fst).filter fun x => chainColor S e tip c x == b).length =
      (((chainEdges S e i).map Prod.fst).filter fun x => lower f c x == b).length := by
  have he := (balanced_chain (h.walk i) (bal i)).2 b
  rw [h.size,← fin_range,filter_map,length_map,← chain_map S e h val i,
    filter_map,length_map] at he
  rw [filter_map,filter_map,length_map,length_map]
  refine Eq.trans ?_ he
  rw [chainEdges,filter_map,length_map]
  simp only [Function.comp_def,chainColor_slot,alternatingColor]

theorem chain_vertex_counts (h : Words (S.lengths e) (S.shape e) N c r tip w)
    (val : ∀ z, (f (S.vertices e z)).val = h.value z)
    (bal : ∀ i, balance c (w i) = 0) (i : Fin m) (b : Bool) :
    ((chainVertices S e i).filter fun x => chainColor S e tip c x == b).length =
      ((chainVertices S e i).filter fun x => lower f c x == b).length := by
  have ht (a) : chainColor S e tip c (S.vertices e ((S.lengths e).tip a)) =
      lower f c (S.vertices e ((S.lengths e).tip a)) := by
    rw [chainColor_slot,color_tip,lower,val,h.tip_value]
    rfl
  rw [chainVertices,filter_append,filter_append,length_append,length_append,
    chain_initial_counts S e h val bal]
  simp only [filter_cons,ht,filter_nil]

#print axioms chain_vertex_counts
#print axioms chain_exception_counts

end Cut.Count
