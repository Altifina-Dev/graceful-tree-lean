import Cut.MixOpenRegular

/-!
Arbitrary component selections inherit the saved vertex and
grow order. The total number of ordinary missed vertices is
bounded by the initial omissions plus the mobile vertices missed.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open scoped Classical
noncomputable section

variable {T : Tree} {H m L V : Finset T.V} {F B : Board T}
    {X S Δ d K : ℕ} {path : Bool} {A : ℕ → Finset T.V}
    {f : T.V → T.V}

theorem saved_after (h : Saved F path X d V) (b : B.Extends F) : Saved B path X d V := by
  rcases h with ⟨eq,a,p⟩|u
  · refine .inl ⟨eq,a,?_⟩
    intro x hx
    obtain ⟨m,e⟩ := p _ hx
    exact ⟨b.1 m,by rw [b.2 m]; exact e⟩
  exact .inr u

theorem Later.plan (r : Later F path X S Δ d A m L V) (a : Regular F H m f path K)
    {Q : Finset T.V} {W : Finset (Window T)} (ext : B.Extends F)
    (placed : B.P ∪ holes path W = F.P ∪ chosen m f Q) :
    ∃ U, Plan B path W X S Δ d A L U V ∧
      U.card ≤ ((F.P ∪ m)ᶜ).card + (m \ chosen m f Q).card ∧
      ∀ j ≤ S/10, ∀ v ∈ A j, ∀ x ∈ B.P, T.G.Adj v x → x ∈ F.P := by
  let R := F.P ∪ chosen m f Q
  let U := (R ∪ L ∪ V)ᶜ
  have sm : R ⊆ F.P ∪ m := union_subset_union Subset.rfl (filter_subset _ _)
  have old : B.P ⊆ R := by rw [show R = B.P ∪ holes path W from placed.symm]; exact subset_union_left
  have off (x) (hx : x ∈ U) : x ∉ R ∧ x ∉ L ∧ x ∉ V := by
    simpa only [U,mem_compl,mem_union,not_or,and_assoc] using hx
  refine ⟨U,⟨?_,?_,?_,?_,?_,r.layer_empty,r.high,?_,saved_after r.saved ext⟩,?_,?_⟩
  · apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ R
    · change x ∈ F.P ∪ chosen m f Q at h
      rw [← placed] at h
      simp only [mem_union] at h ⊢
      tauto
    simp only [mem_union,U,mem_compl,h]
    tauto
  · rw [placed]
    apply disjoint_left.mpr
    intro x hx hr
    rcases mem_union.mp hx with g|g
    · rcases mem_union.mp g with e|e
      · exact disjoint_left.mp r.layer e (sm hr)
      exact (off x e).1 hr
    exact disjoint_left.mp r.parity g (mem_union_left _ (sm hr))
  · exact disjoint_right.mpr fun x hx => (off x hx).2.1
  · apply disjoint_left.mpr
    intro x hx hv
    rcases mem_union.mp hx with m|m
    · exact disjoint_left.mp r.parity hv (mem_union_right _ m)
    exact (off x m).2.2 hv
  · intro j hj x hx
    by_cases hl : x ∈ L
    · exact mem_union_left _ hl
    have no := disjoint_left.mp (r.offers j hj) hx
    refine mem_union_right _ (mem_compl.mpr ?_)
    intro yes
    rcases mem_union.mp yes with m|m
    · exact no (mem_union_left _ (sm ((mem_union.mp m).resolve_right hl)))
    exact no (mem_union_right _ m)
  · intro x hx
    obtain ⟨m,n,k⟩ := off x hx
    exact r.prior a old m n k U
  · apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    by_cases hm : x ∈ m
    · exact mem_union_right _ (mem_sdiff.mpr
        ⟨hm,fun h => (off x hx).1 (mem_union_right _ h)⟩)
    exact mem_union_left _ (mem_compl.mpr
      fun h => (off x hx).1 (mem_union_left _ ((mem_union.mp h).resolve_right hm)))
  intro j hj v hv x hx e
  exact (mem_union.mp (sm (old hx))).resolve_right (fun g => r.guard j hj v hv x g e)

#print axioms Later.plan

end
end Cut.MixOpen
