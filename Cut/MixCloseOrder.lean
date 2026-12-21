import Cut.MixCloseGrow

/-!
A filled window has no neighbor among the vertices still to be
grown, except for its already placed ends. Thus the original
rooted order works unchanged after the long-edge repairs.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree} {B C D : Board T} {A : ℕ → Finset T.V} {path : Bool} {W F : Finset (Window T)}
  {X S M Δ d j n : ℕ} {marked : Finset Asset} {L U V : Finset T.V}

theorem Pending.protected (p : Pending B path W) {x y : T.V}
    (hy : y ∈ holes path W) (adj : T.G.Adj x y) : x ∈ B.P ∪ holes path W := by
  obtain ⟨w,hw,h⟩ := mem_holes.mp hy
  have a := p.waiting w hw
  have cases' : y = w.x ∨ path = true ∧ y = w.y := by
    cases path <;> simpa [Window.inside] using h
  rcases cases' with rfl|⟨rfl,rfl⟩
  · rcases (a.first _).mp adj.symm with rfl|⟨rfl,rfl⟩
    · exact mem_union_left _ a.left
    exact mem_union_right _ (mem_holes.mpr ⟨w,hw,by simp [Window.inside]⟩)
  rcases (a.last rfl _).mp adj.symm with rfl|rfl
  · exact mem_union_right _ (mem_holes.mpr ⟨w,hw,w.left_in _⟩)
  exact mem_union_left _ (a.right rfl).1

theorem Plan.all_offers (q : Plan B path W X S Δ d A L U V) : allOffers S A ⊆ L ∪ U := by
  intro x hx
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
  exact q.offers _ (mem_offerCases.mp hj) h

theorem Plan.away (q : Plan B path W X S Δ d A L U V) (j : ℕ) (hj : j ≤ S/10) :
    Disjoint (A j) B.P :=
  q.clear.mono ((q.offers _ hj).trans subset_union_left) subset_union_left

theorem Plan.off_holes (q : Plan B path W X S Δ d A L U V) :
    Disjoint (allOffers S A) (holes path W) :=
  q.clear.mono (q.all_offers.trans subset_union_left) subset_union_right

theorem Plan.high_order (q : Plan B path W X S Δ d A L U V) (C : Board T) :
    Earlier C L Δ := fun _ h => (near_degree _ _ _).trans (q.high _ h)

theorem Plan.order (q : Plan B path W X S Δ d A L U V) (p : Pending B path W)
    (a : Progress B C path W F M S j A marked) (g : Grown C D X S M L n) :
    Earlier D U 3 := by
  intro x hx
  have out := disjoint_left.mp q.clear (mem_union_left _ (mem_union_right _ hx))
  refine le_trans (card_le_card ?_) (q.earlier _ hx)
  intro y hy
  obtain ⟨m,e⟩ := mem_earlier.mp hy
  refine mem_earlier.mpr ⟨?_,e⟩
  rw [g.add] at m
  rcases mem_union.mp m with h|h
  · rcases mem_union.mp h with old|layer
    · rcases mem_union.mp (a.inside old) with b|offer
      · rcases mem_union.mp b with b|hole
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ b))
        exact (out (p.protected hole e)).elim
      exact mem_union_left _ (mem_union_right _ offer)
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ layer))
  exact mem_union_right _ h

theorem Plan.saved_free (q : Plan B path W X S Δ d A L U V)
    (a : Progress B C path W F M S j A marked) (g : Grown C D X S M (L ∪ U) n) :
    Disjoint V D.P := by
  rw [g.add,disjoint_union_right]
  refine ⟨Disjoint.mono_right a.inside ?_,q.last.symm⟩
  exact disjoint_union_right.mpr ⟨Disjoint.mono_left subset_union_right q.clear,
    Disjoint.mono_right q.all_offers q.last.symm⟩

theorem Plan.left (q : Plan B path W X S Δ d A L U V)
    (a : Progress B C path W F M S j A marked) (g : Grown C D X S M (L ∪ U ∪ V) n) :
    Pending D path F ∧ D.P ∪ holes path F = univ := by
  constructor
  · apply a.pending.grow g.old.1
    rw [g.add]
    exact disjoint_union_right.mpr ⟨a.pending.free,
      q.clear.symm.mono_left ((holes_sub a.sub _).trans subset_union_right)⟩
  apply eq_univ_of_forall
  intro x
  have full : x ∈ B.P ∪ L ∪ U ∪ V ∪ holes path W := q.cover.symm ▸ mem_univ x
  rw [g.add]
  have sub : x ∈ B.P ∪ holes path W → x ∈ C.P ∪ holes path F := fun m => a.cover m
  simp only [mem_union] at full sub ⊢
  tauto

#print axioms Plan.order
#print axioms Plan.left

end
end Cut.MixClose
