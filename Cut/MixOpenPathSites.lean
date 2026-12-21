import Cut.MixOpenPriority

/-!
For path windows a forced insertion can occur only in a run
of length one. Longer runs remain available for the opening
and for the regular four-vertex windows.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset Filter
open scoped Classical

noncomputable def fence (T : Tree) :=
  T.sites ∪ T.lane.filter (fun y => ∀ z, T.G.Adj y z → z ∈ T.sites)

variable {T : Tree}

theorem sites_in_fence : T.sites ⊆ fence T := subset_union_left

theorem fence_core : fence T ⊆ T.core := by
  intro v hv
  rcases mem_union.mp hv with h|h
  · exact T.sites_core h
  exact (mem_sdiff.mp (mem_filter.mp h).1).1

theorem fence_closed (T : Tree) : Closed T.R (fence T) := by
  intro x no
  have sub : near T.R (fence T) x ⊆ T.G.neighborFinset x := by
    intro y h
    rw [SimpleGraph.mem_neighborFinset,← T.based.graph]
    exact (mem_near.mp h).2
  by_contra! h
  have enough := h.trans_le (card_le_card sub)
  rw [T.G.card_neighborFinset_eq_degree] at enough
  have inLane : x ∈ T.lane :=
    mem_sdiff.mpr ⟨T.mem_core.mpr (by omega),fun e => no (sites_in_fence e)⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [T.G.card_neighborFinset_eq_degree,(T.path_degree inLane).1]
    exact h)
  apply no
  apply mem_union_right
  refine mem_filter.mpr ⟨inLane,?_⟩
  intro y adj
  have e : y ∈ near T.R (fence T) x := by
    rw [eq,SimpleGraph.mem_neighborFinset]
    exact adj
  rcases mem_union.mp (mem_near.mp e).1 with hy|hy
  · exact hy
  exact (no (sites_in_fence ((mem_filter.mp hy).2 x adj.symm))).elim

theorem long_free {x : T.V} {i : ℕ} (long : 2 ≤ T.run x) (hi : i < T.run x) :
    T.up x (i+1) ∉ fence T := by
  intro h
  have lane := T.active x i hi
  have a := (mem_filter.mp ((mem_union.mp h).resolve_left (mem_sdiff.mp lane).2)).2
  by_cases zero : i = 0
  · subst i
    exact (mem_sdiff.mp (T.active x 1 long)).2
      (a _ ((T.internal 0 hi).mpr (.inr rfl)))
  cases i with
  | zero => contradiction
  | succ i =>
    exact (mem_sdiff.mp (T.active x i (by omega))).2
      (a _ ((T.internal (i+1) hi).mpr (.inl rfl)))

noncomputable def pileSize (T : Tree) (x : T.V) := (pile T.G x).card

structure PathSites (T : Tree) (L k : ℕ) (H : Finset T.V) (p : T.V → ℤ) : Prop
    extends Sites T L H p where
  lower : T.sites ⊆ H
  upper : H ⊆ fence T
  first : ∃ v ∈ T.suppliers k, p v = 0
  ranked : Priority (T.suppliers k) (pileSize T) L p
  high : Priority T.parents (pileSize T) L p
  few : H.card ≤ 6*T.sites.card+2

theorem path_sites {L k : ℕ} (l : 0 < L) (supply : (T.suppliers k).Nonempty) :
    ∃ H p, PathSites T L k H p := by
  obtain ⟨x,hx⟩ := supply
  have sub : T.suppliers k ⊆ T.parents := filter_subset _ _
  have ok := T.parents_sites.trans sites_in_fence
  obtain ⟨H,p,v,z,_,_,s,r,a⟩ :=
    place l (fence_closed T) (sub.trans ok) ok (pileSize T) (pileSize T) hx
      sites_in_fence
  refine ⟨H,p,v.toSites,s,v.inside,⟨x,hx,z⟩,r,a,?_⟩
  have := v.budget.size
  have := card_le_card sub
  have := card_le_card T.parents_sites
  omega

theorem path_start {T : Family} (a : Mixed T) (b : Paths T) {L : ℕ} (l : 0 < L) :
    ∃ k : ℕ → ℕ, Grows k ∧ ∀ᶠ i in U, ∃ H p, PathSites (T i) L (k i) H p ∧
      (T i).leaf.card ≤ 3*(T i).stock (k i) := by
  obtain ⟨k,g,u⟩ := b.supply
  refine ⟨k,g,(u.and (a.leaves.grows a.grows 1)).mono ?_⟩
  rintro i ⟨h,pos⟩
  have plenty : ((T i).suppliers (k i)).Nonempty := by
    by_contra no
    rw [Tree.stock,not_nonempty_iff_eq_empty.mp no,sum_empty] at h
    omega
  obtain ⟨H,p,s⟩ := path_sites l plenty
  exact ⟨_,_,s,h⟩

#print axioms long_free
#print axioms path_start

end Cut.MixOpen
