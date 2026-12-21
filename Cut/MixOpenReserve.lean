import Cut.MixOpenShape

/-!
Each chosen subtree survives all deliberate and forced site
insertions. Its only neighboring site is at its root.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {U C : Finset T.V} {K : ℕ}

theorem outside {v : T.V} : v ∉ reserve T C ↔ ∃ x ∈ C, Below T.R x v := by
  rw [mem_reserve]
  push Not
  rfl

theorem copy_blocks (root : T.R.root ∈ U) (good : C ⊆ T.copies U)
    (bound : ∀ x ∈ C, (T.subtree x).card ≤ K) :
    ∃ f, Blocks T.R (reserve T C)ᶜ K f := by
  let F := (reserve T C)ᶜ
  letI : Nonempty T.V := ⟨T.R.root⟩
  have pick (v) (hv : v ∈ F) : ∃ x ∈ C, Below T.R x v :=
    outside.mp (mem_compl.mp hv)
  choose! f hit under using pick
  refine ⟨f,?_,?_,?_⟩
  · intro v hv
    exact mem_compl.mpr (outside.mpr ⟨_,hit _ hv,.self⟩)
  · intro z
    by_cases hz : z ∈ C
    · apply (card_le_card ?_).trans (bound z hz)
      intro v hv
      obtain ⟨m,e⟩ := mem_filter.mp hv
      exact T.mem_subtree.mpr (e ▸ under _ m)
    have empty : batch F f z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨m,e⟩ := mem_filter.mp hv
      exact hz (e ▸ hit _ m)
    change (batch F f z).card ≤ K
    rw [empty,card_empty]
    omega
  intro v hv hp
  apply T.unique_copy (good (hit _ hp)) (good (hit _ hv)) _ (under _ hv)
  exact T.mem_subtree.mp (child_under root (good (hit _ hp)) (T.mem_subtree.mpr (under _ hp)))

theorem copies_protected (root : T.R.root ∈ U) (good : C ⊆ T.copies U)
    (bound : ∀ x ∈ C, (T.subtree x).card < K) : Protected T U (reserve T C) K := by
  have clear (v) (hv : v ∈ U) : v ∈ reserve T C :=
    mem_reserve.mpr fun x hx b => (T.mem_copies.mp (good hx)).2 _ b hv
  refine ⟨fun _ h => clear _ h,?_,?_,copy_blocks root good (fun x hx => (bound x hx).le),?_⟩
  · intro v hv
    apply mem_reserve.mpr
    intro x hx b
    exact mem_reserve.mp hv x hx (T.mem_subtree.mp
      (child_under root (good hx) (T.mem_subtree.mpr b)))
  · intro v hv m
    obtain ⟨x,hx,b⟩ := outside.mp hv
    have e : v = x := by
      by_contra no
      exact mem_reserve.mp m x hx (b.up no)
    rw [e]
    exact (T.mem_roots.mp (T.mem_copies.mp (good hx)).1).2.2
  intro v hv
  obtain ⟨x,hx,b⟩ := outside.mp hv
  have nr : v ≠ T.R.root := fun g => hv (g.symm ▸ clear _ root)
  have sub : T.down univ v ⊆ T.subtree x := by
    intro y hy
    apply child_under root (good hx)
    rw [(T.mem_down.mp hy).2]
    exact T.mem_subtree.mpr b
  rw [T.degree_children nr]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (card_le_card sub) (bound x hx))

#print axioms copies_protected

end Cut.MixOpen
