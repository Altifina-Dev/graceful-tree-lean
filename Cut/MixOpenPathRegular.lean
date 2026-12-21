import Cut.MixOpenLeafRegular

/-!
For path windows remove all nonleaves touching sites, a small
separator, and a single unused leaf. The remaining contacts
are at isolated leaves, and every remaining vertex has degree
at most two.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open scoped Classical
noncomputable section

variable {T : Tree} {H P J m : Finset T.V} {p q : T.V → ℤ}
    {X S M L Z K d k : ℕ} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}

theorem narrow_degree (h : T.sites ⊆ P) {x : T.V} (hx : x ∉ P) : T.G.degree x ≤ 2 := by
  by_cases a : T.G.degree x = 1
  · omega
  exact (T.path_degree (mem_sdiff.mpr ⟨T.mem_core.mpr a,fun e => hx (h e)⟩)).1.le

theorem clear_core (h : PathSites T L k H p) (site : H ⊆ P) (g : Guard T H P J S A)
    (out : Disjoint m (P ∪ J ∪ T.contacts)) {x : T.V} (hx : x ∈ m)
    (hc : x ∈ T.core) (y) (hy : y ∈ P) (e : T.G.Adj x y) : False := by
  have n := disjoint_left.mp out hx
  have old : y ∈ H := by
    by_contra no
    exact n (mem_union_left _ (mem_union.mpr (g.placed y hy no x e.symm)))
  rcases mem_union.mp (h.upper old) with u|u
  · exact n (mem_union_right _ (T.contact_mem hc u e))
  exact n (mem_union_left _ (mem_union_left _ (site (h.lower ((mem_filter.mp u).2 x e.symm)))))

theorem path_regular (h : PathSites T L k H p) (site : H ⊆ P)
    (g : Guard T H P J S A) (menu : Menu T P q M S Z A z)
    (sub : J ⊆ T.lane \ fence T) (half : 2*(P ∩ T.leaf).card ≤ T.leaf.card)
    (pos : 0 < T.leaf.card) (K X : ℕ) (pivot : 1 ≤ d) :
    ∃ m f V, Regular (⟨P,q⟩ : Board T) H m f true K ∧
      Later (⟨P,q⟩ : Board T) true X S 0 d A m ∅ V ∧
      Disjoint m (P ∪ J ∪ T.contacts) ∧
      let budget := J.card + T.contacts.card + T.size/(K+1) + 1
      Loss T P m budget (budget*2) := by
  have n : ¬ T.leaf ⊆ P := by
    intro e
    rw [inter_eq_right.mpr e] at half
    omega
  obtain ⟨v,hv,no⟩ := not_subset.mp n
  have clear : v ∉ J :=
    fun m => T.mem_core.mp (mem_sdiff.mp (mem_sdiff.mp (sub m)).1).1 (T.mem_leaf.mp hv)
  obtain ⟨B,f,small,parts⟩ := split_tree T.R K
  let m := (P ∪ J ∪ T.contacts ∪ B ∪ {v})ᶜ
  have apart (x) (hx : x ∈ m) : x ∉ P ∧ x ∉ J ∧ x ∉ T.contacts ∧ x ∉ B ∧ x ≠ v := by
    simpa only [m,mem_compl,mem_union,mem_singleton,not_or,and_assoc] using hx
  have out : Disjoint m (P ∪ J ∪ T.contacts) := by
    apply disjoint_left.mpr
    intro x hx u
    have := apart x hx
    simp only [mem_union] at u
    tauto
  have narrow (x) (hx : x ∉ P) := narrow_degree (h.lower.trans site) hx
  have far (x) (hx : x ∈ m) (e : x ∈ P ∨ x ∈ J) :=
    e.elim (apart x hx).1 (apart x hx).2.1
  refine ⟨m,f,{v},⟨site,h.closed,out.mono_right (subset_union_left.trans subset_union_left),
    parts.more ?_,?_,fun _ x hx => narrow x (apart x hx).1⟩,
    ⟨disjoint_empty_left _,?_,?_,?_,fun _ => rfl,by simp,?_,?_⟩,out,?_⟩
  · intro x hx
    exact mem_compl.mpr (fun hm => (apart x hm).2.2.2.1 hx)
  · intro x hx y hy e
    by_contra no
    exact far x hx (g.placed y hy no x e.symm)
  · rw [disjoint_singleton_left,union_empty,mem_union]
    exact not_or.mpr ⟨no,fun h => (apart v h).2.2.2.2 rfl⟩
  · intro j hj
    apply disjoint_left.mpr
    intro x hx m
    have hit := g.offers j hj hx
    rcases mem_union.mp m with u|u
    · exact (mem_union.mp u).elim (menu.free j hj x hx) fun k => (apart x k).2.1 hit
    exact clear (mem_singleton.mp u ▸ hit)
  · intro j hj x hx y hy e
    exact far y hy (g.free j hj x hx y e)
  · intro x hx _ _
    exact .inl ((narrow x hx).trans (by decide))
  · have eq := T.mem_leaf.mp hv
    exact .inr ⟨v,rfl,eq.le.trans pivot,by simp [factor,eq]⟩
  intro budget
  have few : (omitted T P m).card ≤ budget := by
    have incl : omitted T P m ⊆ J ∪ T.contacts ∪ B ∪ {v} := by
      intro x hx
      simp only [omitted,mem_compl,m,mem_union,mem_singleton] at hx ⊢
      tauto
    have c := card_union_le J T.contacts
    have c := card_union_le (J ∪ T.contacts) B
    have c := card_union_le (J ∪ T.contacts ∪ B) {v}
    rw [card_singleton] at c
    have := card_le_card incl
    have := Nat.le_div_iff_mul_le (by omega : 0 < K+1) |>.mpr small
    unfold budget Tree.size
    omega
  exact ⟨few,(T.mass_bound _ _ (fun x hx =>
    narrow x (fun p => mem_compl.mp hx (mem_union_left _ p)))).trans
      (Nat.mul_le_mul_right _ few)⟩

#print axioms path_regular
#print axioms clear_core

end
end Cut.MixOpen
