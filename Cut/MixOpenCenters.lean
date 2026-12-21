import Cut.MixOpenPathSeat

/-!
Expose the avoidance of the central interval used by path anchors.
The argument only needs that both opening depth sets lie in the
first two opening intervals.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H C P : Finset T.V} {p q : T.V → ℤ}
    {L X S D M : ℕ} {u f : ℕ → ℕ} {r a b : ℕ → T.V}

def Central (T : Tree) (P : Finset T.V) (p : T.V → ℤ) (M : ℕ) :=
  ∀ x : ℤ, 45*(M : ℤ) ≤ 100*x → 100*x ≤ 55*(M : ℤ) → x ∉ P.image p

theorem Coords.central {A B : Finset ℕ} {E : Finset (ℕ × ℕ)} (c : Coords T X S M A B a b q)
    (d : Diagram X S A B E) (room : 6*S < M) :
    Central T (A.image a ∪ B.image b) q M := by
  intro x low high hit
  obtain ⟨v,h,rfl⟩ := mem_image.mp hit
  have := d.lo
  rcases mem_union.mp h with l|t
  · obtain ⟨i,m,rfl⟩ := mem_image.mp l
    rw [c.left _ m,firstAt] at low
    have := d.left _ m
    omega
  obtain ⟨i,m,rfl⟩ := mem_image.mp t
  rw [c.right _ m,lastAt] at high
  have := d.right _ m
  omega

theorem Market.complete (s : Market T H C p L X S D u f r)
    (e : Seating T H p X (lhs L X S u f H p) (range S) (paid L X S u f) a b)
    {v : ℕ → T.V} (w : Available T (occupied T H p L X S u f a b) L X S u f b v)
    (room : 6*S < M) :
    ∃ q A z, Opening T H (occupied T H p L X S u f a b) p q L X S M (error D S H) A z ∧
      Central T (occupied T H p L X S u f a b) q M ∧
      ∀ j ≤ S/10, A j ⊆ (lenders L X S u f).image v := by
  obtain ⟨q,c,eq⟩ := e.coords S M
  have large := s.scale.big
  have early (i) (hi : i ∈ lenders L X S u f) : 5*spur L i < S :=
    (s.scale.head (lend_good (mem_sdiff.mp hi).1).1).2
  have free : Free T (occupied T H p L X S u f a b) q X S M
      (lenders L X S u f) v (spur L) := by
    refine ⟨w.indices,(spur_strict (by omega : 16 ≤ L)).injective.injOn,early,w.free,w.apart,?_⟩
    intro i hi
    obtain ⟨t,y,uniq⟩ := w.neighbor _ hi
    have := early i hi
    exact ⟨_,t,y,c.right _ (mem_range.mpr (by omega)),uniq⟩
  obtain ⟨A,z,m,sub⟩ := s.offers c room free
  exact ⟨q,A,z,⟨eq,c.frame e s.diagram room s.sites.lengths eq,
    (s.sparse c e room).weaken s.scale.tight,m⟩,c.central s.diagram room,sub⟩

theorem Frame.fixed_card (g : Frame T H P p X S M) :
    (fixed T P p M).card + S = P.card := by
  let L := Ico (-(X : ℤ)) 0
  let R := Ioc (M : ℤ) ((M : ℤ)+S-X)
  have eql : L.card = X := by
    unfold L
    rw [Int.card_Ico]
    omega
  have eqr : R.card = S-X := by
    unfold R
    rw [Int.card_Ioc]
    omega
  have shift := g.shift
  have same : P.image p = fixed T P p M ∪ (L ∪ R) := by
    ext x
    rw [mem_union,fixed,mem_filter,mem_union,mem_Ico,mem_Ioc]
    constructor
    · intro m
      have b : -(X : ℤ) ≤ x ∧ x ≤ (M : ℤ)+S-X := by
        obtain ⟨v,h,rfl⟩ := mem_image.mp m
        exact g.range v h
      by_cases yes : 0 ≤ x ∧ x ≤ M
      · exact .inl ⟨m,yes⟩
      exact .inr (by omega)
    rintro (⟨m,_⟩|⟨l,r⟩|⟨l,r⟩)
    · exact m
    · exact g.lower _ l r
    exact g.upper _ l r
  have apart : Disjoint L R := by
    apply disjoint_left.mpr
    intro x h z
    have := mem_Ico.mp h
    have := mem_Ioc.mp z
    omega
  have dis : Disjoint (fixed T P p M) (L ∪ R) := by
    apply disjoint_left.mpr
    intro x hx h
    have := (mem_filter.mp hx).2
    rw [mem_union,mem_Ico,mem_Ioc] at h
    omega
  have n := card_image_of_injOn g.labels
  rw [same,card_union_of_disjoint dis,card_union_of_disjoint apart,eql,eqr] at n
  omega

#print axioms Market.complete
#print axioms Frame.fixed_card

end Cut.MixOpen
