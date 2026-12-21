import Cut.FineGraphCounts

/-!
The initial vertices of all oriented edges partition the non-root
vertices. Sum their side counts over the chains and add the root to
obtain the two cardinalities on the whole graph.
-/

namespace Cut.Count

open List Join G57

variable {m N c r : ℕ} {tip : Option (Fin m) → ℕ} {w : Fin m → List Edge}
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain) {f : Label V}

private theorem length_filter_flat {α β : Type*} (l : List α) (g : α → List β)
    {p q : β → Bool} (he : ∀ i, ((g i).filter p).length = ((g i).filter q).length) :
    ((l.flatMap g).filter p).length = ((l.flatMap g).filter q).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [flatMap_cons,filter_append,filter_append,length_append,length_append,he,ih]

private theorem filter_card (l : List V) (nd : l.Nodup) (all : ∀ x, x ∈ l)
    (color : V → Bool) (b : Bool) :
    (Finset.univ.filter fun x => color x = b).card =
      (l.filter fun x => color x == b).length := by
  classical
  rw [← toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext x
  simp [all]

theorem total_vertex_counts (h : Words (S.lengths e) (S.shape e) N c r tip w)
    (val : ∀ z, (f (S.vertices e z)).val = h.value z)
    (bal : ∀ i, balance c (w i) = 0) (b : Bool) :
    (Finset.univ.filter fun x => chainColor S e tip c x = b).card =
      (Finset.univ.filter fun x => lower f c x = b).card := by
  classical
  let L := S.lengths e
  let vs := (positions L).map (S.vertices e)
  have every (x) : x ∈ vs := by
    obtain ⟨z,rfl⟩ := (S.vertices e).surjective x
    exact mem_map.mpr ⟨z,all_positions L z,rfl⟩
  have nd : vs.Nodup := by
    have perm : ((positions (S.lengths e)).map h.value).Perm (range (N+1)) := by
      have ht := h.labels
      rw [← h.edge_list] at ht
      rw [positions,map_cons,map_map]
      rw [map_map] at ht
      exact ht
    exact (Nodup.of_map _ (perm.symm.nodup nodup_range)).map (S.vertices e).injective
  let starts := fun i => (chainEdges S e i).map Prod.fst
  have decomp : vs = S.vertices e none :: (finRange m).flatMap starts := by
    simp only [vs,L,positions,slots,starts,chainEdges,map_cons,map_flatMap,map_map]
    rfl
  have hr : chainColor S e tip c (S.vertices e none) = lower f c (S.vertices e none) := by
    rw [chainColor_slot,lower,val]
    rfl
  rw [filter_card vs nd every,filter_card vs nd every,decomp,filter_cons,filter_cons,hr]
  have sub := length_filter_flat (finRange m) starts
    (p := fun x => chainColor S e tip c x == b) (q := fun x => lower f c x == b)
    (fun i => chain_initial_counts S e h val bal i b)
  split <;> simp only [length_cons,sub]

#print axioms total_vertex_counts

end Cut.Count
