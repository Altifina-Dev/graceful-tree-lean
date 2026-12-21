import Cut.MixOpenCenters

/-!
The actual path opening omits at most eighteen vertices per
fragment from the later regular placement. This includes every
unplaced neighbor of an offer, protecting the offered edge.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Guard (T : Tree) (H P J : Finset T.V) (S : ℕ) (A : ℕ → Finset T.V) : Prop where
  placed : ∀ x ∈ P, x ∉ H → ∀ y, T.G.Adj x y → y ∈ P ∨ y ∈ J
  offers : ∀ j ≤ S/10, A j ⊆ J
  free : ∀ j ≤ S/10, ∀ x ∈ A j, ∀ y, T.G.Adj x y → y ∈ P ∨ y ∈ J

noncomputable def shelter (T : Tree) (n : ℕ) (w : ℕ → ℕ → T.V) :=
  ((range (n+1)) ×ˢ range 18).image (fun t => w t.1 t.2)

variable {T : Tree} {H C : Finset T.V} {p : T.V → ℤ}
    {L S D M n : ℕ} {u f : ℕ → ℕ} {r a b : ℕ → T.V} {w : ℕ → ℕ → T.V}

theorem sheltered {i j : ℕ} (hi : i ≤ n) (hj : j < 18) :
    w i j ∈ shelter T n w :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr hj⟩,rfl⟩

theorem Fragments.neighbor (z : Fragments T n 18 w) {i j : ℕ} (hi : i ≤ n)
    (lo : 0 < j) (high : j+1 < 18) {v : T.V} (e : T.G.Adj (w i j) v) :
    v ∈ shelter T n w := by
  rcases (z.line _ hi _ lo high _).mp e with rfl|rfl
  · exact sheltered hi (by omega)
  exact sheltered hi high

theorem shelter_size : (shelter T n w).card ≤ 18*(n+1) := by
  apply card_image_le.trans
  rw [card_product,card_range,card_range,Nat.mul_comm]

theorem Host.paths (s : Host T H C p L S D u f r w) (room : 6*S < M) :
    ∃ P q A z J, Opening T H P p q L 2 S M (error D S H) A z ∧ Central T P q M ∧
      Guard T H P J S A ∧ J.card ≤ 18*(extent L S + 1) ∧
      J ⊆ T.lane \ fence T ∧ P ⊆ H ∪ J ∪ C ∧ P.card ≤ H.card + J.card + S := by
  obtain ⟨a,b,v⟩ := s.rows
  obtain ⟨q,A,z,o,central,sub⟩ := s.complete (v.seats s) (v.offers s) room
  let J := shelter T (extent L S) w
  have within : (lhs L 2 S u f H p).image a ⊆ H ∪ J := by
    intro x h
    rcases v.left_shape s h with m|⟨i,j,r,_,t,_,rfl⟩
    · exact mem_union_left _ m
    exact mem_union_right _ (sheltered r (by omega))
  have offer (j) (hj : j ≤ S/10) (x) (hx : x ∈ A j) :
      ∃ i ≤ extent L S, w i 13 = x := by
    obtain ⟨i,m,e⟩ := mem_image.mp (sub j hj hx)
    exact ⟨i,(mem_Icc.mp (lend_good (mem_sdiff.mp m).1).1).2,e⟩
  refine ⟨_,q,A,z,J,o,central,⟨?_,?_,?_⟩,shelter_size,?_,?_,?_⟩
  · intro x hx no y e
    rcases mem_union.mp hx with l|t
    · obtain ⟨i,j,h,lo,hi,_,rfl⟩ := (v.left_shape s l).resolve_left no
      exact .inr (s.runs.neighbor h (by omega : 0 < j) (by omega) e)
    rcases v.right_shape s t with m|⟨i,j,h,lo,hi,_,rfl⟩
    · have eq := (leaf_adj (s.leaves m)).mp e
      exact .inl (o.frame.old (eq ▸ s.owners _ m))
    exact .inr (s.runs.neighbor h (by omega : 0 < j) (by omega) e)
  · intro j hj x hx
    obtain ⟨i,h,rfl⟩ := offer _ hj _ hx
    exact sheltered h (by decide)
  · intro j hj x hx y e
    obtain ⟨i,h,rfl⟩ := offer _ hj _ hx
    exact .inr (s.runs.neighbor h (by decide : 0 < 13) (by decide) e)
  · intro x hx
    obtain ⟨⟨i,j⟩,m,rfl⟩ := mem_image.mp hx
    obtain ⟨m,k⟩ := mem_product.mp m
    exact s.runs.free _ (Nat.le_of_lt_succ (mem_range.mp m)) _ (mem_range.mp k)
  · intro x hx
    rcases mem_union.mp hx with l|t
    · exact mem_union_left _ (within l)
    rcases v.right_shape s t with m|⟨i,j,h,_,hi,_,rfl⟩
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_union_right _ (sheltered h (by omega)))
  apply (card_union_le _ _).trans
  exact Nat.add_le_add ((card_le_card within).trans (card_union_le _ _))
    (card_image_le.trans (card_range _).le)

#print axioms Host.paths

end Cut.MixOpen
