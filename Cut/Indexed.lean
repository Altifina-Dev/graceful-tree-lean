import Cut.Subdivision

/-! Working directly on the positions of a subdivision. For every choice of
chain numbering, this preserves the exact set of possible exception counts. -/

namespace Cut
open G57

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ}

def broken (L : ChainLengths m) (p : SkeletonShape m) {n : ℕ}
    (f : L.Position ≃ Fin n) (j : ℕ) (z : L.Slot) : Prop :=
  (f (some z)).val ≤ j ↔ (f (L.next p z)).val ≤ j

noncomputable def count (L : ChainLengths m) (p : SkeletonShape m) {n : ℕ}
    (f : L.Position ≃ Fin n) (j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (broken L p f j)).card

def Indexed (L : ChainLengths m) (p : SkeletonShape m) (n r : ℕ) : Prop :=
  ∃ (f : L.Position ≃ Fin n) (d : L.Slot ≃ Fin (n-1)) (j : ℕ),
    (∀ z, (((f (some z)).val : ℤ) - (f (L.next p z)).val).natAbs = (d z).val + 1) ∧
    j+1 < n ∧ count L p f j = r

variable (S : TreeSkeleton G) (e : Fin m ≃ S.chains.Chain)

theorem count_eq (f : Label V) (j : ℕ) :
    count (S.lengths e) (S.shape e) ((S.vertices e).trans f) j = misses G f j := by
  classical
  unfold count misses
  apply Finset.card_bij (fun z _ => (S.edges e z).val)
  · intro z hz
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (S.edges e z).property, ?_⟩
    rw [S.edges_apply e]
    exact (Finset.mem_filter.mp hz).2
  · intro z _ z' _ he
    exact (S.edges e).injective (Subtype.ext he)
  · intro w hw
    obtain ⟨he,hj⟩ := Finset.mem_filter.mp hw
    obtain ⟨z,hz⟩ := (S.edges e).surjective ⟨w,SimpleGraph.mem_edgeFinset.mp he⟩
    have hz' : (S.edges e z).val = w := congrArg Subtype.val hz
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz'⟩
    rw [← hz', S.edges_apply e] at hj
    exact hj

theorem indexed_iff (r : ℕ) :
    Attains G r ↔ Indexed (S.lengths e) (S.shape e) (Fintype.card V) r := by
  constructor
  · rintro ⟨f, j, ⟨d,hd⟩, hj, hr⟩
    refine ⟨(S.vertices e).trans f, (S.edges e).trans d, j, ?_, hj,
      (count_eq S e f j).trans hr⟩
    intro z
    have hz := S.edges_apply e z
    have ha := (S.edges e z).property
    rw [hz] at ha
    have he : (⟨_, ha⟩ : G.edgeSet) = S.edges e z := Subtype.ext hz.symm
    have h' := hd _ _ (G.mem_edgeSet.mp ha)
    rw [he] at h'
    exact h'
  · rintro ⟨f,d,j,hd,hj,hr⟩
    let g := (S.vertices e).symm.trans f
    let b := (S.edges e).symm.trans d
    have H (t : G.edgeSet) : edgeLength g t.val = (b t).val + 1 := by
      obtain ⟨z, rfl⟩ := (S.edges e).surjective t
      rw [S.edges_apply e, edgeLength_mk]
      simp only [g, b, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hd z
    refine ⟨g, j, ⟨b, fun x y hxy => H ⟨s(x,y), G.mem_edgeSet.mpr hxy⟩⟩, hj, ?_⟩
    rw [← count_eq S e]
    have h : (S.vertices e).trans g = f := by ext; simp [g]
    rw [h, hr]

/-- The order and all attainable r are recorded simultaneously. -/
theorem encode (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) (hm : skeletonEdges G = m) :
    ∃ (L : ChainLengths m) (p : SkeletonShape m), SkeletonShape.Rooted p ∧
      L.order = Fintype.card V ∧ (∀ r, Attains G r ↔ Indexed L p L.order r) := by
  classical
  obtain ⟨T⟩ := TreeSkeleton.exists_of_tree ht hn
  let a := (Fintype.equivFinOfCardEq (T.chain_count.trans hm)).symm
  exact ⟨T.lengths a, T.shape a, T.rooted a, T.order_eq a, fun r => by
    rw [T.order_eq a]
    exact indexed_iff T a r⟩

end Cut

#print axioms Cut.indexed_iff
#print axioms Cut.encode
