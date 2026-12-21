import Cut.MixOpenStretch

/-!
Select the two exchange pools in the path regime. The first
pool contains degree-two vertices with no site contacts, and
the second contains leaves with one contact and no mobile edges.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {m : Finset T.V} {w k n s : ℕ} {u : Fin s → ℕ → T.V}

theorem lane_no_leaf (site : T.sites ⊆ F.P) (off : Disjoint m F.P)
    {x y : T.V} (hx : x ∈ T.leaf) (hy : y ∈ m) : ¬ T.G.Adj x y := by
  intro e
  have eq := (leaf_adj hx).mp e
  exact disjoint_left.mp off hy (site (T.parents_sites (eq ▸ mem_image_of_mem T.R.parent hx)))

theorem path_pools (off : Disjoint m F.P) (site : T.sites ⊆ F.P)
    (long : 10*(w+4*k+(mᶜ).card+1+T.sites.card) ≤ T.lane.card)
    (many : 4*k+(mᶜ).card ≤ T.leaf.card) :
    ∃ a v, Template F m true w 2 n a ∧ Trades F m .path a k v := by
  obtain ⟨u,h⟩ := pieces (s := w+4*k) long
  have fit : w ≤ w+4*k := by omega
  let a := stretch T u fit
  let A := univ.image (fun i => u i 8)
  let B := T.leaf ∩ m
  have size : 4*k ≤ A.card := by
    have inj : Function.Injective (fun i => u i 8) :=
      fun _ _ e => (h.inj _ _ (by decide : 8 < 10) _ _ (by decide : 8 < 10) e).1
    unfold A
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    omega
  have count : 4*k ≤ B.card := by
    have low := le_card_sdiff mᶜ T.leaf
    rw [show T.leaf \ mᶜ = B by ext x; simp [B]] at low
    omega
  have ha := h.template (n := n) off fit
  have a_mem : A ⊆ m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (h.inside i 8 (by decide)).1
  have inM : A ∪ B ⊆ m := union_subset a_mem inter_subset_right
  have edge {x y} (hx : x ∈ B) (hy : y ∈ A ∪ B) :=
    lane_no_leaf site off (mem_inter.mp hx).1 (inM hy)
  have pick : Candidates F m .path a A B := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact Candidate.no_contact off (h.inside i 8 (by decide)).1
        (h.neighborhood _ _ (by decide : 0 < 8) (by decide)) (h.degree i 8 (by decide))
    · intro x hx
      obtain ⟨l,r⟩ := mem_inter.mp hx
      have par := site (T.parents_sites (mem_image_of_mem T.R.parent l))
      refine ⟨r,?_,T.mem_leaf.mp l,iff_of_true ⟨_,par,(leaf_adj l).mpr rfl⟩ rfl⟩
      intro y e
      exact .inr ((leaf_adj l).mp e ▸ par)
    · apply disjoint_left.mpr
      intro x hx m
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have := T.mem_leaf.mp (mem_inter.mp m).1
      have := h.degree i 8 (by decide)
      omega
    · intro x hx y hy e
      rcases mem_union.mp hx with g|g
      · rcases mem_union.mp hy with f|f
        · obtain ⟨i,_,rfl⟩ := mem_image.mp g
          obtain ⟨j,_,rfl⟩ := mem_image.mp f
          have := ((h.adjacent i 8 (by decide) (by decide) j 8 (by decide)).mp e).2
          exact (by unfold beside; omega : ¬ beside 8 8) this
        exact edge f hx e.symm
      exact edge g hy e
    intro x hx i j
    have low : j.val < 4 := j.isLt
    have upper : j.val+1 < 10 := by omega
    rcases mem_union.mp hx with p|p
    · obtain ⟨b,_,rfl⟩ := mem_image.mp p
      refine ⟨fun e => ?_,fun e => ?_⟩
      · have := (h.inj _ _ (by decide : 8 < 10) _ _ upper e).2
        omega
      have := ((h.adjacent b 8 (by decide) (by decide) _ _ upper).mp e).2
      unfold beside at this
      omega
    have l := (mem_inter.mp p).1
    refine ⟨?_,lane_no_leaf site off l (ha.mobile _ _)⟩
    intro e
    have low := T.mem_leaf.mp l
    have high : T.G.degree (a i j) = 2 := h.degree _ _ upper
    rw [e] at low
    omega
  obtain ⟨v,hv⟩ := pick.trades size count
  exact ⟨_,v,ha,hv⟩

#print axioms path_pools

end
end Cut.MixOpen
