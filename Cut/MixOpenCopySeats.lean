import Cut.MixOpenSeats

/-!
The actual copy placement. Every gap edge uses a different
subtree. All other roots meet just their assigned site.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H C : Finset T.V} {p : T.V → ℤ}
    {L S D : ℕ} {u f : ℕ → ℕ} {r a : ℕ → T.V} {g : T.V → T.V}

theorem Market.member (s : Market T H C p L 0 S D u f r) {h : ℕ}
    (m : h ∈ gaps 0 S u) : r (spur L (f h)) ∈ C :=
  s.chosen (s.at_spur (s.repairs.good _ m).inside)

theorem Market.hub (s : Market T H C p L 0 S D u f r) {j : ℕ}
    (m : j ∈ range S) : slot 0 p (T.R.parent (r j)) = u j := by
  rw [slot,← s.cost _ (mem_range.mp m),Int.toNat_natCast,zero_add]

theorem CopyRow.left (e : CopyRow T H p L S u f r g a)
    (s : Market T H C p L 0 S D u f r) (y : Pairs T H C g) :
    Set.InjOn a (lhs L 0 S u f H p) := by
  intro i hi j hj eq
  rcases copy_cases hi with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ <;>
    rcases copy_cases hj with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
  · rw [e.old _ hx,e.old _ hz] at eq
    exact congrArg (slot 0 p) eq
  · rw [e.old _ hx,e.fill _ hz] at eq
    exact (disjoint_left.mp y.child hx (eq.symm ▸ mem_image_of_mem _ (s.member hz))).elim
  · rw [e.fill _ hx,e.old _ hz] at eq
    exact (disjoint_left.mp y.child hz (eq ▸ mem_image_of_mem _ (s.member hx))).elim
  rw [e.fill _ hx,e.fill _ hz] at eq
  have cmp := y.inj (s.member hx) (s.member hz) eq
  have lt := s.scale.big
  have same := (spur_strict (by omega : 16 ≤ L)).injective
    (s.ordered (s.at_spur (s.repairs.good _ hx).inside)
      (s.at_spur (s.repairs.good _ hz).inside) cmp)
  exact congrArg (fun h : ℕ => MixOpen.left L h (f h)) (s.repairs.used hx hz same)

theorem CopyRow.inside (e : CopyRow T H p L S u f r g a)
    (s : Market T H C p L 0 S D u f r) :
    (lhs L 0 S u f H p).image a ⊆ H ∪ C.image g := by
  intro z h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rcases copy_cases hi with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · rw [e.old _ hx]
    exact mem_union_left _ hx
  rw [e.fill _ hx]
  exact mem_union_right _ (mem_image_of_mem _ (s.member hx))

theorem CopyRow.edges (e : CopyRow T H p L S u f r g a)
    (s : Market T H C p L 0 S D u f r) (y : Pairs T H C g)
    {i j : ℕ} (hi : i ∈ lhs L 0 S u f H p) (hj : j ∈ range S) :
    T.G.Adj (a i) (r j) ↔ (i,j) ∈ paid L 0 S u f := by
  have ord := s.chosen hj
  rw [copy_paid hj]
  constructor
  · intro edge
    rcases copy_cases hi with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · rw [e.old _ hx] at edge
      exact .inl ((congrArg (slot 0 p) ((y.site hx ord).mp edge).symm).trans (s.hub hj))
    rw [e.fill _ hx] at edge
    exact .inr ⟨_,hx,rfl,s.ordered (s.at_spur (s.repairs.good _ hx).inside)
      hj ((y.child_edge (s.member hx) ord).mp edge)⟩
  rintro (eq|⟨x,hx,rfl,rfl⟩)
  · rw [eq,← s.hub hj,e.old _ (y.root _ ord)]
    exact (y.site (y.root _ ord) ord).mpr rfl
  rw [e.fill _ hx]
  exact (y.child_edge (s.member hx) ord).mpr rfl

theorem CopyRow.seating (e : CopyRow T H p L S u f r g a)
    (s : Market T H C p L 0 S D u f r) (y : Pairs T H C g) :
    Seating T H p 0 (lhs L 0 S u f H p) (range S) (paid L 0 S u f) a r := by
  have right : (range S).image r ⊆ C := image_subset_iff.mpr (fun _ h => s.chosen h)
  refine ⟨e.left s y,s.ordered,?_,s.left_sites e.old,?_,?_,fun _ m _ n => e.edges s y m n⟩
  · apply disjoint_left.mpr
    intro x h z
    rcases mem_union.mp (e.inside s h) with t|t
    · exact disjoint_left.mp y.outer t (right z)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp t
    exact y.above hv (right z)
  · intro x hx z hz edge
    have old {x z} (hx : x ∈ (lhs L 0 S u f H p).image a)
        (hz : z ∈ (lhs L 0 S u f H p).image a) (edge : T.G.Adj x z) : x ∈ H := by
      rcases mem_union.mp (e.inside s hx) with t|t
      · exact t
      obtain ⟨v,hv,rfl⟩ := mem_image.mp t
      exact (y.clear_child hv (e.inside s hz) edge).elim
    exact ⟨old hx hz edge,old hz hx edge.symm⟩
  exact fun _ hx _ hz => y.right (right hx) (right hz)

#print axioms CopyRow.seating

end Cut.MixOpen
