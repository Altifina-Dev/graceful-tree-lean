import Cut.MixOpenLeafPart

/-!
Earlier neighbors away from the layers. In the forest, at most
one comes from each closed set and one from the rooted order.
For copies, every exposed nonsite has its parent already placed.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open scoped Classical
noncomputable section

variable {T : Tree} {H P J Y U : Finset T.V} {x y : T.V}
    {S Δ : ℕ} {A : ℕ → Finset T.V}

theorem depth_before (e : T.R.graph.Adj x y) (le : T.R.depth y ≤ T.R.depth x) :
    y = T.R.parent x := by
  rcases (T.R.adj_iff.mp e).2 with a|a
  · exact a.symm
  have fall := T.R.fall y (T.R.ne_root e.ne.symm a)
  rw [a] at fall
  omega

theorem mem_any {x : T.V} (h : x ∈ allOffers S A) :
    ∃ j ≤ S/10, x ∈ A j := by
  obtain ⟨j,hj,m⟩ := mem_biUnion.mp h
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),m⟩

theorem forest_layer (c : Closed T.R H) (a : H ⊆ P) (b : P ⊆ H ∪ J)
    (j : Closed T.R J) (e : ∀ x ∈ J, T.Clear H Δ 2 x)
    (g : Guard T H P J S A) : Layer T H P J (J \ P) S Δ A := by
  refine ⟨Subset.rfl,fun _ m => (e _ (mem_sdiff.mp m).1).here.2,?_,?_⟩
  · intro x hx n out
    exact (out (mem_sdiff.mpr ⟨hx,n⟩)).elim
  intro x hx n
  have one := c x (fun e => hx (a e))
  have two := j x (fun e => n (mem_sdiff.mpr ⟨e,hx⟩))
  apply le_trans _ ((card_union_le (near T.R H x ∪ near T.R J x)
    {T.R.parent x}).trans (by have := card_union_le (near T.R H x) (near T.R J x); simp; omega))
  apply card_le_card
  intro y m
  obtain ⟨l,d⟩ := mem_near.mp m
  rcases mem_union.mp l with old|early
  · have site : y ∈ H ∪ J := by
      rcases mem_union.mp old with p|p
      · rcases mem_union.mp p with m|m
        · exact b m
        exact mem_union_right _ (mem_sdiff.mp m).1
      obtain ⟨j,hj,m⟩ := mem_any p
      exact mem_union_right _ (g.offers j hj m)
    apply mem_union_left
    exact mem_union.mpr ((mem_union.mp site).imp (fun h => mem_near.mpr ⟨h,d⟩)
      (fun h => mem_near.mpr ⟨h,d⟩))
  exact mem_union_right _ (mem_singleton.mpr (depth_before d (mem_filter.mp early).2))

theorem below_neighbor (root : T.R.root ∈ U) (good : Y ⊆ T.copies U)
    (here : x ∈ Y.biUnion T.subtree) (e : T.G.Adj x y) :
    y ∈ Y.biUnion T.subtree ∨ y ∈ U := by
  obtain ⟨v,hv,m⟩ := mem_biUnion.mp here
  rcases (T.neighbors.mp e).2 with p|p
  · by_cases s : x = v
    · subst v
      exact .inr (p ▸ (T.mem_roots.mp (T.mem_copies.mp (good hv)).1).2.2)
    exact .inl (mem_biUnion.mpr ⟨_,hv,p ▸ T.mem_subtree.mpr ((T.mem_subtree.mp m).up s)⟩)
  exact .inl (mem_biUnion.mpr ⟨_,hv,child_under root (good hv) (p.symm ▸ m)⟩)

theorem copy_layer (root : T.R.root ∈ U) (good : Y ⊆ T.copies U)
    (u : U ⊆ H) (c : Closed T.R H) (a : H ⊆ P) (r : Chosen T H P Y S A) :
    let J := Y.biUnion T.subtree
    P ⊆ H ∪ J ∧ Guard T H P J S A ∧ Layer T H P J ∅ S Δ A := by
  intro J
  have down (x) (hx : T.R.parent x ∈ Y) : x ∈ J :=
    mem_biUnion.mpr ⟨_,hx,child_under root (good hx) (T.mem_subtree.mpr .self)⟩
  have incl (x) (hx : x ∈ P) (n : x ∉ H) : x ∈ J ∧ T.R.parent x ∈ P := by
    rcases (r.placed x hx).resolve_left n with p|p
    · exact ⟨mem_biUnion.mpr ⟨_,p,T.mem_subtree.mpr .self⟩,
        a (u (T.mem_roots.mp (T.mem_copies.mp (good p)).1).2.2)⟩
    exact ⟨down _ p,r.roots p⟩
  have near (x) (hx : x ∈ J) (y) (e : T.G.Adj x y) : y ∈ J ∨ y ∈ H :=
    (below_neighbor root good hx e).imp_right (fun m => u m)
  have link (x) (hx : x ∈ J) (y) (e : T.G.Adj x y) : y ∈ P ∨ y ∈ J :=
    (near x hx y e).symm.imp_left (fun m => a m)
  refine ⟨?_,⟨fun x hx n => link x (incl x hx n).1,fun j hj _ m => down _ (r.spare j hj _ m),
    fun j hj x m => link x (down _ (r.spare j hj _ m))⟩,
    ⟨empty_subset _,by simp,fun x hx _ _ => near x hx,?_⟩⟩
  · intro x hx
    by_cases h : x ∈ H
    · exact mem_union_left _ h
    exact mem_union_right _ (incl _ hx h).1
  intro x hx _
  have one := c x (fun e => hx (a e))
  apply le_trans _ ((card_union_le (Slice.near T.R H x) {T.R.parent x}).trans (by simp; omega))
  apply card_le_card
  intro y m
  obtain ⟨l,e⟩ := mem_near.mp m
  by_cases hy : y ∈ H
  · exact mem_union_left _ (mem_near.mpr ⟨hy,e⟩)
  apply mem_union_right
  apply mem_singleton.mpr
  rcases mem_union.mp l with old|early
  · have pay : T.R.parent y ∈ P := by
      rcases mem_union.mp old with p|p
      · exact (incl _ (by simpa using p) hy).2
      obtain ⟨j,hj,m⟩ := mem_any p
      exact r.roots (r.spare _ hj _ m)
    rcases (T.R.adj_iff.mp e).2 with p|p
    · exact p.symm
    exact (hx (p ▸ pay)).elim
  exact depth_before e (mem_filter.mp early).2

#print axioms forest_layer
#print axioms copy_layer

end
end Cut.MixOpen
