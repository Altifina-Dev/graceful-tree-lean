import G57.Skeleton
import G57.SkeletonDegree

/-! Section 1. Every nontrivial finite tree is the subdivision of its
skeleton. Orient the tree toward a leaf and retain precisely the vertices
whose degree differs from two. -/

namespace G57

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

theorem Rooting.unique_child_of_degree_two (R : Rooting V) (ht : R.graph = T)
    (x : V) (hx : x ≠ R.root) (hd : T.degree x = 2) :
    ∃! y, R.parent y = x := by
  classical
  have hp : R.parent x ∈ T.neighborFinset x := by
    rw [SimpleGraph.mem_neighborFinset, ← ht]
    exact R.adj_parent hx
  have hc : ((T.neighborFinset x).erase (R.parent x)).card = 1 := by
    rw [Finset.card_erase_of_mem hp, SimpleGraph.card_neighborFinset_eq_degree, hd]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc
  have hmem : y ∈ (T.neighborFinset x).erase (R.parent x) := hy.symm ▸ Finset.mem_singleton_self _
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, ← ht, R.adj_iff] at hmem
  refine ⟨y, hmem.2.2.resolve_left (Ne.symm hmem.1), ?_⟩
  intro z hz
  have hzr : z ≠ R.root := by
    rintro rfl
    exact hx (hz.symm.trans R.fixed)
  have hne : z ≠ R.parent x := by
    have hz' := R.fall z hzr
    rw [hz] at hz'
    intro he
    rw [he] at hz'
    exact lt_asymm hz' (R.fall x hx)
  apply Finset.mem_singleton.mp
  rw [← hy, Finset.mem_erase, SimpleGraph.mem_neighborFinset, ← ht, ← hz]
  exact ⟨by rw [hz]; exact hne, (R.adj_parent hzr).symm⟩

/-- The choice of a leaf and an orientation of the given tree towards it.
All subdivision data below are determined by these choices. -/
structure TreeSkeleton (T : SimpleGraph V) [DecidableRel T.Adj] where
  orient : Rooting V
  original : orient.graph = T
  leaf : T.degree orient.root = 1

namespace TreeSkeleton

theorem exists_at (ht : T.IsTree) {r : V} (hr : T.degree r = 1) :
    ∃ S : TreeSkeleton T, S.orient.root = r := by
  obtain ⟨R, he, hT⟩ := Rooting.exists_graph ht r
  exact ⟨⟨R, hT, he.symm ▸ hr⟩, he⟩

theorem exists_of_tree (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    Nonempty (TreeSkeleton T) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨_, hr⟩ := ht.exists_vert_degree_one_of_nontrivial
  exact ⟨(exists_at ht hr).choose⟩

variable (S : TreeSkeleton T)

abbrev chains : Suppression S.orient where
  keep x := T.degree x ≠ 2
  base := by rw [S.leaf]; decide
  child x hx := by
    have hd : T.degree x = 2 := not_not.mp hx
    apply S.orient.unique_child_of_degree_two S.original x _ hd
    exact fun h => by rw [h, S.leaf] at hd; contradiction

noncomputable abbrev tree := S.chains.reduced.graph

theorem isTree : S.tree.IsTree := S.chains.reduced_tree

theorem order : Fintype.card S.chains.Kept = skeletonEdges T + 1 := by
  have hcard : Fintype.card S.chains.Kept =
      (Finset.univ.filter fun v => T.degree v ≠ 2).card :=
    Fintype.card_subtype (fun v => T.degree v ≠ 2)
  letI : Nonempty S.chains.Kept := ⟨S.chains.baseVertex⟩
  have := Fintype.card_pos (α := S.chains.Kept)
  unfold skeletonEdges
  omega

theorem chain_count [Fintype S.chains.Chain] :
    Fintype.card S.chains.Chain = skeletonEdges T := by
  rw [S.chains.reduced.card_index, S.order, Nat.add_sub_cancel]

theorem edge_count : Nat.card S.tree.edgeSet = skeletonEdges T := by
  classical
  rw [← Nat.card_congr S.chains.reduced.edgeEquiv, Nat.card_eq_fintype_card, S.chain_count]

theorem degree_eq [DecidableRel S.tree.Adj] (x : S.chains.Kept) :
    S.tree.degree x = T.degree x.val := by
  classical
  have h : S.orient.graph.incidenceSet x.val = T.incidenceSet x.val := by rw [S.original]
  rw [← SimpleGraph.card_incidenceSet_eq_degree, ← SimpleGraph.card_incidenceSet_eq_degree]
  exact Fintype.card_congr ((S.chains.incidenceEquiv x).symm.trans (Equiv.setCongr h))

theorem no_degree_two [DecidableRel S.tree.Adj] (x : S.chains.Kept) :
    S.tree.degree x ≠ 2 := by rw [S.degree_eq]; exact x.property

theorem leaves_eq [DecidableRel S.tree.Adj] : leaves S.tree = leaves T := by
  unfold leaves
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    simpa [S.degree_eq] using hx
  · intro x _ y _ he
    exact Subtype.ext he
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    let y : S.chains.Kept := ⟨x, by change T.degree x ≠ 2; rw [h]; decide⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.degree_eq y).trans h⟩, rfl⟩

theorem interior_degree (i : S.chains.Chain) {k : ℕ} (hk : 0 < k)
    (hk' : k < S.chains.length i) : T.degree (S.chains.vertex i k) = 2 :=
  not_not.mp (S.chains.interior i hk hk')

theorem vertex_depth (i : S.chains.Chain) {k l : ℕ} (h : k < l)
    (hl : l ≤ S.chains.length i) :
    S.orient.depth (S.chains.vertex i l) < S.orient.depth (S.chains.vertex i k) := by
  have ht := S.orient.depth_lt (S.chains.vertex_ne_root i (lt_of_lt_of_le h hl))
    (Nat.sub_pos_of_lt h)
  unfold Suppression.vertex at ht ⊢
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le] at ht
  exact ht

theorem simple_path (i : S.chains.Chain) :
    Function.Injective (fun k : Fin (S.chains.length i + 1) => S.chains.vertex i k) := by
  intro k l he
  have h := congrArg S.orient.depth he
  apply Fin.ext
  rcases lt_trichotomy k.val l.val with hlt | hkl | hgt
  · exact False.elim ((S.vertex_depth i hlt (Nat.le_of_lt_succ l.isLt)).ne h.symm)
  · exact hkl
  · exact False.elim ((S.vertex_depth i hgt (Nat.le_of_lt_succ k.isLt)).ne h)

/-- Original edges are indexed by a chain and an offset, starting at zero. -/
noncomputable def edgeEquiv : S.chains.Slot ≃ T.edgeSet :=
  S.chains.edgeEquiv.trans (Equiv.setCongr (congrArg (·.edgeSet) S.original))

theorem edge_value (i : S.chains.Chain) (k : Fin (S.chains.length i)) :
    (S.edgeEquiv ⟨i, k⟩).val =
      s(S.chains.vertex i k, S.chains.vertex i (k.val + 1)) :=
  S.chains.edge_value i k

theorem length_sum [Fintype S.chains.Chain] :
    ∑ i, S.chains.length i = Fintype.card V - 1 := S.chains.length_sum

end TreeSkeleton

end G57
