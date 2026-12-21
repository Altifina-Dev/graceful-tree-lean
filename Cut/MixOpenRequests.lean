import Cut.MixOpenInsert

/-!
Run the closure inside any allowed closed set. For the copy case
we will exclude whole descendant subtrees from that set.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure State (T : Tree) (L : ℕ) (F : Finset T.V) (k : ℕ)
    (H : Finset T.V) (p : T.V → ℤ) : Prop extends Sites T L H p where
  inside : H ⊆ F
  budget : Slice.Budget T.R H k

variable {T : Tree} {L k : ℕ} {H F J : Finset T.V} {p q : T.V → ℤ}

theorem steps_inside (a : Steps T.R 1 H J) (c : Closed T.R F) (s : H ⊆ F) : J ⊆ F := by
  induction a with
  | start => exact s
  | @next K x _ _ low _ ih =>
    refine insert_subset ?_ ih
    by_contra no
    have le : near T.R K x ⊆ near T.R F x := by
      intro y h
      exact mem_near.mpr ⟨ih (mem_near.mp h).1,(mem_near.mp h).2⟩
    exact (show ¬ 2 ≤ 1 by decide) (low.trans ((card_le_card le).trans (c x no)))

theorem start {x : T.V} (hx : x ∈ F) :
    State T L F 1 {x} (fun _ => 0) := by
  have only : ({x} : Finset T.V).card ≤ 1 := (card_singleton _).le
  refine ⟨⟨⟨?_,?_,?_⟩,?_,x,mem_singleton_self _,rfl⟩,singleton_subset_iff.mpr hx,?_⟩
  · intro y _
    have nonneg : 0 ≤ stride L := by unfold stride; positivity
    exact ⟨le_rfl,mul_nonneg (by positivity) nonneg,dvd_zero _⟩
  · exact fun y hy z hz _ => card_le_one.mp only y hy z hz
  · intro y hy z hz _
    exact card_le_one.mp only y (arcs_sub T.R _ hy) z (arcs_sub T.R _ hz)
  · intro v _
    exact (card_le_card (filter_subset _ _)).trans only
  unfold Slice.Budget
  omega

theorem State.relax (g : State T L F k H p) {m : ℕ} (a : k ≤ m) : State T L F m H p := by
  refine ⟨g.toSites,g.inside,?_⟩
  have b := g.budget
  unfold Slice.Budget at *
  omega

theorem State.ask (g : State T L F k H p) (l : 0 < L) (c : Closed T.R F)
    {x : T.V} (hx : x ∈ F) :
    ∃ J q, State T L F (k+1) J q ∧ H ⊆ J ∧ Set.EqOn q p H ∧ x ∈ J := by
  by_cases yes : x ∈ H
  · exact ⟨_,_,g.relax (by omega),Subset.rfl,fun _ _ => rfl,yes⟩
  obtain ⟨q,eq,grid⟩ := g.toSites.toGrid.add l x yes ((g.closed x yes).trans (by decide))
  obtain ⟨J,path,done⟩ := close_batch g.closed (subset_insert x H) (card_insert_le x H)
  obtain ⟨r,e,h⟩ := grid.close l path
  have sub := (subset_insert x H).trans path.sub
  have fixed : Set.EqOn r p H := fun _ a => (e (mem_insert_of_mem a)).trans (eq a)
  obtain ⟨z,hz,zero⟩ := g.zero
  have ok := steps_inside path c (insert_subset hx g.inside)
  refine ⟨_,_,⟨⟨h,done,z,sub hz,(fixed hz).trans zero⟩,ok,?_⟩,sub,fixed,
    path.sub (mem_insert_self _ _)⟩
  exact path.budget (g.budget.enlarge (subset_insert _ _) (card_insert_le x H))

theorem State.askAll (g : State T L F k H p) (l : 0 < L) (c : Closed T.R F)
    {A : Finset T.V} (allowed : A ⊆ F) :
    ∃ J q, State T L F (k+A.card) J q ∧ H ⊆ J ∧ Set.EqOn q p H ∧ A ⊆ J := by
  induction A using Finset.induction_on with
  | empty => exact ⟨_,_,g.relax (by omega),Subset.rfl,fun _ _ => rfl,empty_subset _⟩
  | @insert x B no ih =>
    rw [card_insert_of_notMem no,← Nat.add_assoc]
    obtain ⟨J,q,s,a,b,d⟩ := ih ((subset_insert _ _).trans allowed)
    obtain ⟨K,r,t,e,f,z⟩ := s.ask l c (allowed (mem_insert_self _ _))
    exact ⟨_,_,t,a.trans e,fun _ w => (f (a w)).trans (b w),insert_subset z (d.trans e)⟩

theorem State.bound (s : State T L F k H p) {x : T.V} (hx : x ∈ H) :
    p x ≤ (10*(k : ℤ))*stride L := by
  have := s.budget.size
  exact (s.range _ hx).2.1.trans
    (mul_le_mul_of_nonneg_right (by omega) (by unfold stride; positivity))

#print axioms State.askAll

end Cut.MixOpen
