import Cut.MixSupplyHubs

/-!
Count children as fibers of the parent map, including the root
in its own fiber. Away from the root, subtracting the single parent
edge recovers exactly the child count.
-/

namespace Cut.MixSupply.Tree
open G57 Piles Finset
open scoped Classical

variable (T : Tree)

noncomputable def down (s : Finset T.V) (x : T.V) :=
  s.filter (fun v => T.R.parent v = x)

theorem mem_down {s : Finset T.V} {x y : T.V} :
    y ∈ T.down s x ↔ y ∈ s ∧ T.R.parent y = x := mem_filter

theorem down_total {s t : Finset T.V} (h : ∀ x ∈ s, T.R.parent x ∈ t) :
    (∑ x ∈ t, (T.down s x).card) = s.card := by
  rw [show (∑ x ∈ t, (T.down s x).card) = _ from
    sum_card_fiberwise_eq_card_filter s t T.R.parent,filter_true_of_mem h]

theorem degree_children {x : T.V} (hx : x ≠ T.R.root) :
    T.G.degree x = (T.down univ x).card + 1 := by
  have outside : T.R.parent x ∉ T.down univ x := by
    intro h
    have e := (T.mem_down.mp h).2
    have low := T.R.fall x hx
    by_cases root : T.R.parent x = T.R.root
    · rw [root,T.R.fixed] at e
      exact hx e.symm
    have high := T.R.fall _ root
    rw [e] at high
    omega
  have eq : T.G.neighborFinset x = insert (T.R.parent x) (T.down univ x) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset,T.neighbors,mem_insert,T.mem_down]
    constructor
    · exact fun h => h.2.imp Eq.symm (fun e => ⟨mem_univ _,e⟩)
    rintro (rfl | ⟨_,e⟩)
    · exact ⟨(T.R.adj_parent hx).ne,.inl rfl⟩
    refine ⟨?_,.inr e⟩
    rintro rfl
    exact (T.R.adj_parent hx).ne e.symm
  rw [← T.G.card_neighborFinset_eq_degree,eq,card_insert_of_notMem outside]

theorem children_core {x : T.V} (hx : x ∉ T.parents) :
    T.down univ x = T.down T.core x := by
  ext y
  rw [T.mem_down,T.mem_down,T.mem_core]
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨mem_univ _,h.2⟩⟩
  intro leaf
  exact hx (mem_image.mpr ⟨y,T.mem_leaf.mpr leaf,h.2⟩)

theorem one_child {x : T.V} (hx : x ≠ T.R.root) (hc : x ∈ T.core)
    (low : T.G.degree x ≤ 2) : (T.down univ x).card = 1 := by
  have := T.degree_children hx
  have := T.mem_core.mp hc
  omega

theorem down_unique {x y z : T.V} (hx : x ≠ T.R.root) (small : T.G.degree x ≤ 2)
    (hy : T.R.parent y = x) (hz : T.R.parent z = x) : y = z := by
  have bound : (T.down univ x).card ≤ 1 := by
    have := T.degree_children hx
    omega
  exact card_le_one.mp bound y (T.mem_down.mpr ⟨mem_univ _,hy⟩) z
    (T.mem_down.mpr ⟨mem_univ _,hz⟩)

#print axioms degree_children
#print axioms down_unique

end Cut.MixSupply.Tree
