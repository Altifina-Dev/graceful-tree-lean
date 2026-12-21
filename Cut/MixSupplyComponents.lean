import Cut.MixSupplyChildren

/-!
Each nonleaf outside the hubs whose parent is a hub is the root
of one candidate component. A candidate containing a further hub
can charge it to the first such hub in its descendant tree.
-/

namespace Cut.MixSupply
open G57 Slice Finset Filter
open scoped Classical

private theorem comparable {V : Type*} {R : Rooting V} {x y z : V}
    (a : Below R x z) (b : Below R y z) : Below R x y ∨ Below R y x := by
  induction a with
  | self => exact .inr b
  | @step v _ prev ih =>
    by_cases e : v = y
    · subst v
      exact .inl (.step ‹_› prev)
    exact ih (b.up e)

namespace Tree
variable (T : Tree)

noncomputable def roots (H : Finset T.V) :=
  (T.core \ H).filter (fun x => T.R.parent x ∈ H)

noncomputable def copies (H : Finset T.V) :=
  (T.roots H).filter (fun x => ∀ y, Below T.R x y → y ∉ H)

noncomputable def subtree (x : T.V) := branch T.R univ x

theorem mem_subtree {x y : T.V} : y ∈ T.subtree x ↔ Below T.R x y := by
  rw [subtree,mem_branch,and_iff_right (mem_univ _)]

variable {H : Finset T.V} {x y z : T.V}

theorem mem_roots : x ∈ T.roots H ↔ x ∈ T.core ∧ x ∉ H ∧ T.R.parent x ∈ H := by
  rw [roots,mem_filter,mem_sdiff,and_assoc]

theorem mem_copies :
    x ∈ T.copies H ↔ x ∈ T.roots H ∧ ∀ y, Below T.R x y → y ∉ H := mem_filter

theorem unique_copy (hx : x ∈ T.copies H) (hy : y ∈ T.copies H)
    (a : Below T.R x z) (b : Below T.R y z) : x = y := by
  obtain ⟨rx,fx⟩ := T.mem_copies.mp hx
  obtain ⟨ry,fy⟩ := T.mem_copies.mp hy
  by_contra ne
  rcases comparable a b with e|e
  · exact fx _ (e.up (Ne.symm ne)) (T.mem_roots.mp ry).2.2
  exact fy _ (e.up ne) (T.mem_roots.mp rx).2.2

theorem packed (H : Finset T.V) :
    ∑ x ∈ T.copies H, (T.subtree x).card ≤ T.size := by
  have dis : (T.copies H : Set T.V).PairwiseDisjoint T.subtree := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun _ a b => ne
      (T.unique_copy hx hy (T.mem_subtree.mp a) (T.mem_subtree.mp b))
  rw [← card_biUnion dis]
  exact card_le_univ _

theorem copy_nontrivial (hx : x ∈ T.copies H) : 2 ≤ (T.subtree x).card := by
  obtain ⟨core,out,inside⟩ := T.mem_roots.mp (T.mem_copies.mp hx).1
  have nr : x ≠ T.R.root := by
    intro e
    rw [e,T.R.fixed] at inside
    exact out (e.symm ▸ inside)
  have := T.degree_children nr
  have := T.mem_core.mp core
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T.down univ x).card by omega)
  have eq := (T.mem_down.mp hy).2
  have diff : y ≠ T.R.root := by
    intro e
    rw [e,T.R.fixed] at eq
    exact nr eq.symm
  have ne : y ≠ x := fun h => (T.R.adj_parent diff).ne (h.trans eq.symm)
  have both : ({y,x} : Finset T.V) ⊆ T.subtree x := by
    refine insert_subset (T.mem_subtree.mpr (.step diff ?_)) (singleton_subset_iff.mpr
      (T.mem_subtree.mpr .self))
    rw [eq]
    exact .self
  have cmp := card_le_card both
  rwa [card_pair ne] at cmp

theorem dirty (H : Finset T.V) :
    (T.roots H \ T.copies H).card ≤ H.card := by
  let s := T.roots H \ T.copies H
  have pick (x : T.V) (hx : x ∈ s) :
      ∃ z ∈ H, Below T.R x z ∧ ∀ y ∈ H, Below T.R x y → T.R.depth z ≤ T.R.depth y := by
    obtain ⟨rx,no⟩ := mem_sdiff.mp hx
    have nonempty : (branch T.R H x).Nonempty := by
      by_contra e
      exact no (T.mem_copies.mpr ⟨rx,fun y hy m => e ⟨y,mem_branch.mpr ⟨m,hy⟩⟩⟩)
    obtain ⟨z,hz,low⟩ := exists_min_image _ T.R.depth nonempty
    obtain ⟨m,b⟩ := mem_branch.mp hz
    exact ⟨z,m,b,fun y hy a => low y (mem_branch.mpr ⟨hy,a⟩)⟩
  letI : Nonempty T.V := ⟨T.R.root⟩
  choose! g hit under low using pick
  have unique (x y : T.V) (hx : x ∈ s) (hy : y ∈ s) (e : g x = g y)
      (b : Below T.R x y) : x = y := by
    by_contra ne
    obtain ⟨_,out,high⟩ := T.mem_roots.mp (mem_sdiff.mp hy).1
    have nr : y ≠ T.R.root := by
      intro r
      rw [r,T.R.fixed] at high
      exact out (r.symm ▸ high)
    have bound := low x hx _ high (b.up (Ne.symm ne))
    rw [e] at bound
    exact (T.R.fall y nr).not_ge ((under y hy).lower.trans bound)
  apply card_le_card_of_injOn g (fun x hx => hit x hx)
  intro x hx y hy e
  have b := under x hx
  rw [e] at b
  rcases comparable b (under y hy) with h|h
  · exact unique _ _ hx hy e h
  exact (unique _ _ hy hx e.symm h).symm

#print axioms dirty
#print axioms packed

end Tree
end Cut.MixSupply
