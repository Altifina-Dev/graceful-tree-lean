import Cut.MixOpenCopySeats

/-!
The unused children are the offers in the copy opening. Both
they and all new placements are contained in the subtrees of
the S scheduled roots.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H C : Finset T.V} {p : T.V → ℤ}
    {L S D M : ℕ} {u f : ℕ → ℕ} {r a : ℕ → T.V} {g : T.V → T.V}

theorem Market.lend_depth (s : Market T H C p L 0 S D u f r) {i : ℕ}
    (hi : i ∈ lenders L 0 S u f) : spur L i ∈ range S :=
  s.at_spur (lend_good (mem_sdiff.mp hi).1).1

theorem CopyRow.available (e : CopyRow T H p L S u f r g a)
    (s : Market T H C p L 0 S D u f r) (y : Pairs T H C g) :
    Available T (occupied T H p L 0 S u f a r) L 0 S u f r (fun i => g (r (spur L i))) := by
  have large := s.scale.big
  have inj := (spur_strict (by omega : 16 ≤ L)).injective
  have root (i) (hi : i ∈ lenders L 0 S u f) := s.chosen (s.lend_depth hi)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi j hj eq
    exact inj (s.ordered (s.lend_depth hi) (s.lend_depth hj) (y.inj (root _ hi) (root _ hj) eq))
  · intro i hi m
    rcases mem_union.mp m with t|t
    · obtain ⟨j,hj,b⟩ := mem_image.mp t
      rcases copy_cases hj with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
      · rw [e.old _ hx] at b
        exact disjoint_left.mp y.child hx (b.symm ▸ mem_image_of_mem _ (root _ hi))
      rw [e.fill _ hx] at b
      have same := inj (s.ordered (s.at_spur (s.repairs.good _ hx).inside)
        (s.lend_depth hi) (y.inj (s.member hx) (root _ hi) b))
      exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨_,hx,same⟩)
    obtain ⟨j,hj,b⟩ := mem_image.mp t
    exact y.above (root _ hi) (b ▸ s.chosen hj)
  · intro i hi j hj
    exact y.clear_child (root _ hi) (mem_union_right _ (mem_image_of_mem _ (root _ hj)))
  intro i hi
  refine ⟨mem_union_right _ (mem_image_of_mem _ (s.lend_depth hi)),
    (y.child_edge (root _ hi) (root _ hi)).mpr rfl,?_⟩
  intro z hz ed
  rcases mem_union.mp hz with m|m
  · exact (y.clear_child (root _ hi) (e.inside s m) ed).elim
  obtain ⟨j,hj,rfl⟩ := mem_image.mp m
  exact ((y.child_edge (root _ hi) (s.chosen hj)).mp ed).symm

structure Opening (T : Tree) (H P : Finset T.V) (p q : T.V → ℤ)
    (L X S M b : ℕ) (A : ℕ → Finset T.V) (z : ℕ → T.V → ℤ) : Prop where
  old : Set.EqOn q p H
  frame : Frame T H P q X S M
  strip : Sparse T P q M L b
  menu : Menu T P q M S L A z

def allowance (L S : ℕ) {V : Type*} (H : Finset V) :=
  H.card + S/(100000*L) + 5

theorem Sparse.weaken {P : Finset T.V} {b c : ℕ} (a : Sparse T P p M L b) (le : b ≤ c) :
    Sparse T P p M L c :=
  ⟨a.bills.trans le,fun t => (a.low t).trans (Nat.add_le_add_right le _),
    fun t => (a.high t).trans (Nat.add_le_add_right le _)⟩

structure Chosen (T : Tree) (H P Y : Finset T.V) (S : ℕ) (A : ℕ → Finset T.V) : Prop where
  size : Y.card = S
  roots : Y ⊆ P
  placed : ∀ x ∈ P, x ∈ H ∨ x ∈ Y ∨ T.R.parent x ∈ Y
  spare : ∀ j ≤ S/10, ∀ x ∈ A j, T.R.parent x ∈ Y

theorem Market.copies (s : Market T H C p L 0 S D u f r) (y : Pairs T H C g)
    (room : 6*S < M) :
    ∃ P q A z Y, Opening T H P p q L 0 S M (allowance L S H) A z ∧
      Y ⊆ C ∧ Chosen T H P Y S A := by
  obtain ⟨a,e⟩ := s.copy_row g
  obtain ⟨q,A,z,fixed,frame,sparse,menu,sub⟩ :=
    s.ready (e.seating s y) (e.available s y) room
  have le : burden 0 S u H ≤ allowance L S H :=
    by unfold burden allowance; have := s.scale.loss; omega
  let Y := (range S).image r
  refine ⟨_,q,A,z,Y,⟨fixed,frame,sparse.weaken le,menu⟩,
    image_subset_iff.mpr (fun _ m => s.chosen m),
    ⟨(card_image_of_injOn s.ordered).trans (card_range _),subset_union_right,?_,?_⟩⟩
  · intro x hx
    rcases mem_union.mp hx with l|t
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp l
      rcases copy_cases hi with ⟨w,hw,rfl⟩|⟨w,hw,rfl⟩
      · rw [e.old _ hw]
        exact .inl hw
      rw [e.fill _ hw,y.grow _ (s.member hw)]
      exact .inr (.inr (mem_image_of_mem _ (s.at_spur (s.repairs.good _ hw).inside)))
    exact .inr (.inl t)
  intro j hj x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub j hj hx)
  rw [y.grow _ (s.chosen (s.lend_depth hi))]
  exact mem_image_of_mem _ (s.lend_depth hi)

#print axioms Market.copies

end Cut.MixOpen
