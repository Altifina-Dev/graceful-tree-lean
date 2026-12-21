import Cut.MixOpenPathPools

/-!
Select a common leaf position in the prescribed rooted shapes.
The parent of that position is either the copy root throughout
or an interior vertex throughout. The alternatives determine
whether the windows can have any contacts.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {C U m : Finset T.V} {k d : ℕ}
    {p : Fin k × (Fin k → Fin k)} {x y : T.V}

theorem deepest (root : T.R.root ∈ U) (good : x ∈ T.copies U) :
    ∃ z ∈ T.subtree x, z ∈ T.leaf := by
  obtain ⟨z,hz,top⟩ := exists_max_image (T.subtree x) T.R.depth
    ⟨x,T.mem_subtree.mpr .self⟩
  have nr (y) (here : y ∈ T.subtree x) : y ≠ T.R.root :=
    fun e => (T.mem_copies.mp good).2 _ (T.mem_subtree.mp here) (e.symm ▸ root)
  have no : T.down univ z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    have eq := (T.mem_down.mp hw).2
    have inside := child_under root good (y := w) (eq.symm ▸ hz)
    have fall := T.R.fall w (nr _ inside)
    rw [eq] at fall
    exact fall.not_ge (top _ inside)
  exact ⟨z,hz,T.mem_leaf.mpr (by rw [T.degree_children (nr _ hz),no,card_empty])⟩

def rootCount (p : Fin k × (Fin k → Fin k)) := (offspring p p.1).card

theorem root_val (root : T.R.root ∈ U) (good : x ∈ T.copies U) (a : T.shape x p) :
    T.G.degree x = rootCount p + 1 ∧ 1 ≤ rootCount p := by
  obtain ⟨e,h⟩ := a
  have eq := Render.degree (e := e) (p := p) root good h p.1
  rw [h.1] at eq
  have := T.mem_core.mp (T.mem_roots.mp (T.mem_copies.mp good).1).1
  exact ⟨eq,by unfold rootCount; omega⟩

theorem leaf_code (root : T.R.root ∈ U) (good : x ∈ T.copies U) (a : T.shape x p) :
    ∃ i, i ≠ p.1 ∧ (offspring p i).card = 0 := by
  obtain ⟨z,hz,leaf⟩ := deepest root good
  obtain ⟨e,h⟩ := a
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
  have val : (e i).val = z := congrArg Subtype.val hi
  have eq := Render.degree (e := e) (p := p) root good h i
  rw [val,T.mem_leaf.mp leaf] at eq
  refine ⟨i,?_,by omega⟩
  intro r
  have same := h.1.symm.trans (r ▸ val)
  exact T.mem_core.mp (same ▸ (T.mem_roots.mp (T.mem_copies.mp good).1).1)
    (T.mem_leaf.mp leaf)

structure Leaves (T : Tree) (C : Finset T.V) (v : T.V → T.V) : Prop where
  inside : ∀ x ∈ C, v x ∈ T.subtree x
  leaf : ∀ x ∈ C, v x ∈ T.leaf
  parent : ∀ x ∈ C, T.R.parent (v x) ∈ T.subtree x
  uniform : (∀ x ∈ C, T.R.parent (v x) = x) ∨ ∀ x ∈ C, T.R.parent (v x) ≠ x

theorem common_leaf (root : T.R.root ∈ U) (good : C ⊆ T.copies U)
    (sh : ∀ y ∈ C, T.shape y p) (pos : C.Nonempty) :
    ∃ v, Leaves T C v := by
  obtain ⟨x,hx⟩ := pos
  obtain ⟨i,ne,zero⟩ := leaf_code root (good hx) (sh x hx)
  have pick (y) (hy : y ∈ C) :
      ∃ z ∈ T.subtree y, z ∈ T.leaf ∧ T.R.parent z ∈ T.subtree y ∧
        (T.R.parent z = y ↔ p.2 i = p.1) := by
    obtain ⟨e,h⟩ := sh y hy
    refine ⟨_,(e i).property,?_,?_,?_⟩
    · exact T.mem_leaf.mpr (by rw [Render.degree (e := e) (p := p) root (good hy) h,zero])
    · rw [h.2 i ne]
      exact (e _).property
    rw [h.2 i ne]
    exact ⟨fun f => e.injective (Subtype.ext (f.trans h.1.symm)),
      fun f => by rw [f,h.1]⟩
  letI : Nonempty T.V := ⟨x⟩
  choose! v mem leaf par eq using pick
  refine ⟨v,mem,leaf,par,?_⟩
  by_cases h : p.2 i = p.1
  · exact .inl fun y hy => (eq y hy).mpr h
  exact .inr fun y hy e => h ((eq y hy).mp e)

#print axioms common_leaf

end
end Cut.MixOpen
