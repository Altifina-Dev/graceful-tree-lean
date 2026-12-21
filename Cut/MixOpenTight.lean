import Cut.MixOpenCopies

/-!
Expose the error bound with an arbitrary D. The fixed lower
bound on D was only needed for feasibility of choosing the
repairs and the offers.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H C : Finset T.V} {p : T.V → ℤ}
    {L X S D M : ℕ} {u f : ℕ → ℕ} {r : ℕ → T.V} {g : T.V → T.V}

def error (D S : ℕ) {V : Type*} (H : Finset V) := H.card + S/D + 5

theorem Scale.tight (s : Scale L X S D u) :
    burden X S u H ≤ error D S H := by
  have large := s.big
  have slow := s.slow
  have le : (gaps X S u).card ≤ S/D := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D),Nat.mul_comm]
    exact s.total
  unfold burden error
  omega

theorem Market.copies_tight (s : Market T H C p L 0 S D u f r) (y : Pairs T H C g)
    (room : 6*S < M) :
    ∃ P q A z Y, Opening T H P p q L 0 S M (error D S H) A z ∧
      Y ⊆ C ∧ Chosen T H P Y S A := by
  obtain ⟨a,e⟩ := s.copy_row g
  obtain ⟨q,A,z,fixed,frame,sparse,menu,sub⟩ :=
    s.ready (e.seating s y) (e.available s y) room
  let Y := (range S).image r
  refine ⟨_,q,A,z,Y,⟨fixed,frame,sparse.weaken s.scale.tight,menu⟩,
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

#print axioms Market.copies_tight

end Cut.MixOpen
