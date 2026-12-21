import Cut.MixSupplyChildren

/-!
When distinct leaf parents are scarce, use all of them as sites.
Add the root and every branching vertex of the core. The core
pays for all edges incident to these sites with at most twice
the number of sites.
-/

namespace Cut.MixSupply.Tree
open G57 Piles Finset
open scoped Classical

variable (T : Tree)

noncomputable def base := insert T.R.root T.parents

noncomputable def sites :=
  T.base ∪ T.core.filter (fun v => 2 ≤ (T.down T.core v).card)

theorem base_sites : T.base ⊆ T.sites := subset_union_left

theorem parents_sites : T.parents ⊆ T.sites :=
  (subset_insert _ _).trans T.base_sites

theorem sites_core : T.sites ⊆ T.core :=
  union_subset (insert_subset (T.mem_core.mpr T.based.root) T.parents_core)
    (filter_subset _ _)

theorem path_degree {x : T.V} (hx : x ∈ T.core \ T.sites) :
    T.G.degree x = 2 ∧ (T.down T.core x).card = 1 := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hx
  have nr : x ≠ T.R.root := fun e => hs (T.base_sites (mem_insert.mpr (.inl e)))
  have np : x ∉ T.parents := fun h => hs (T.parents_sites h)
  have low : ¬2 ≤ (T.down T.core x).card :=
    fun h => hs (mem_union_right _ (mem_filter.mpr ⟨hc,h⟩))
  have eq := T.degree_children nr
  rw [T.children_core np] at eq
  have := T.mem_core.mp hc
  omega

theorem paths_budget :
    (∑ x ∈ T.sites, (T.down T.core x).card) = T.sites.card := by
  have total := T.down_total (s := T.core) (t := T.core) (fun _ _ => T.parent_core)
  rw [← sum_sdiff T.sites_core] at total
  have one : (∑ x ∈ T.core \ T.sites, (T.down T.core x).card) =
      (T.core \ T.sites).card :=
    (sum_congr rfl (fun _ hx => (T.path_degree hx).2)).trans (card_eq_sum_ones _).symm
  rw [one,card_sdiff_of_subset T.sites_core] at total
  have := card_le_card T.sites_core
  omega

theorem sites_bound : T.sites.card ≤ 2*(T.parents.card+1) := by
  have lower : (∑ _x ∈ T.sites \ T.base, 2) ≤ ∑ x ∈ T.sites, (T.down T.core x).card := by
    refine le_trans ?_ (sum_le_sum_of_subset (sdiff_subset (t := T.base)))
    apply sum_le_sum
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact (mem_filter.mp ((mem_union.mp a).resolve_left b)).2
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset T.base_sites,T.paths_budget] at lower
  have cmp : T.base.card ≤ T.parents.card+1 := card_insert_le _ _
  omega

noncomputable def contacts :=
  T.sites.image T.R.parent ∪ T.core.filter (fun v => T.R.parent v ∈ T.sites)

theorem contact_mem {x y : T.V} (hx : x ∈ T.core) (hy : y ∈ T.sites)
    (edge : T.G.Adj x y) : x ∈ T.contacts := by
  rcases (T.neighbors.mp edge).2 with e|e
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,e.symm ▸ hy⟩)
  exact mem_union_left _ (mem_image.mpr ⟨y,hy,e⟩)

theorem contacts_bound : T.contacts.card ≤ 2*T.sites.card := by
  apply (card_union_le _ _).trans
  rw [← sum_card_fiberwise_eq_card_filter,show 2*T.sites.card = T.sites.card+T.sites.card
    by omega]
  exact Nat.add_le_add card_image_le T.paths_budget.le

#print axioms sites_bound
#print axioms contacts_bound

end Cut.MixSupply.Tree
