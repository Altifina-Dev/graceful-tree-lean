import Cut.MixOpenFree

/-!
Large proposed left depths can hit only site labels or earlier
gap targets. The numerical count therefore survives the passage
to actual vertices.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H C : Finset T.V} {p q : T.V → ℤ}
    {L X S D M : ℕ} {u f : ℕ → ℕ} {r : ℕ → T.V} {a b : ℕ → T.V}

def lenders (L X S : ℕ) (u f : ℕ → ℕ) :=
  lending L S \ (gaps X S u).image f

noncomputable def occupied (T : Tree) (H : Finset T.V) (p : T.V → ℤ)
    (L X S : ℕ) (u f : ℕ → ℕ) (a b : ℕ → T.V) :=
  (lhs L X S u f H p).image a ∪ (range S).image b

noncomputable def blocked (T : Tree) (H : Finset T.V) (p : T.V → ℤ)
    (L X S : ℕ) (u f : ℕ → ℕ) :=
  H.image (fun v => (p v).toNat) ∪ (targets L X S u f).image (fun x => x-X)

theorem Market.small_block (s : Market T H C p L X S D u f r) :
    (blocked T H p L X S u f).card ≤ 2*(S/(100000*L)) := by
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans s.few)
    (card_image_le.trans (card_image_le.trans s.scale.loss))

theorem Market.no_hit (s : Market T H C p L X S D u f r)
    (c : Coords T X S M (lhs L X S u f H p) (range S) a b q)
    (room : 6*S < M) {j i : ℕ} (hj : j ≤ S/10) (hi : i ∈ lending L S)
    (no : takeAt L X S j i ∉ blocked T H p L X S u f) :
    bid X S (spur L i) j ∉ (occupied T H p L X S u f a b).image q := by
  intro hit
  obtain ⟨z,m,e⟩ := mem_image.mp hit
  have cmp := s.scale.placeAt (j := j) (lend_good hi).1
  rcases mem_union.mp m with t|t
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp t
    rw [c.left _ hx,firstAt,bid] at e
    rcases mem_union.mp hx with g|g
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp g
      apply no
      exact mem_union_left _ (mem_image.mpr ⟨v,hv,by unfold slot at e; omega⟩)
    rcases (s.scale.extra_bound g).2 with low|paid
    · omega
    apply no
    exact mem_union_right _ (mem_image.mpr ⟨_,paid,by omega⟩)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp t
  rw [c.right _ hx,lastAt,bid] at e
  have := mem_range.mp hx
  omega

theorem Market.offers (s : Market T H C p L X S D u f r)
    (c : Coords T X S M (lhs L X S u f H p) (range S) a b q)
    (room : 6*S < M) {v : ℕ → T.V}
    (free : Free T (occupied T H p L X S u f a b) q X S M
      (lenders L X S u f) v (spur L)) :
    ∃ A z, Menu T (occupied T H p L X S u f a b) q M S L A z ∧
      ∀ j ≤ S/10, A j ⊆ (lenders L X S u f).image v := by
  choose J size sub ok using (s.scale.lend f s.small_block)
  have := s.scale.big
  have := s.scale.room
  have := s.scale.start
  apply free.menu (by omega) room J
  intro j hj
  refine ⟨size j,?_,?_⟩
  · intro i hi
    exact mem_sdiff.mpr ⟨sub j hi,(ok j i hi).1⟩
  intro i hi
  exact s.no_hit c room hj (sub j hi) (ok j i hi).2

structure Available (T : Tree) (P : Finset T.V) (L X S : ℕ) (u f : ℕ → ℕ)
    (b v : ℕ → T.V) : Prop where
  indices : Set.InjOn v (lenders L X S u f)
  free : ∀ i ∈ lenders L X S u f, v i ∉ P
  apart : ∀ i ∈ lenders L X S u f, ∀ j ∈ lenders L X S u f, ¬ T.G.Adj (v i) (v j)
  neighbor : ∀ i ∈ lenders L X S u f, b (spur L i) ∈ P ∧ T.G.Adj (v i) (b (spur L i)) ∧
    ∀ z ∈ P, T.G.Adj (v i) z → z = b (spur L i)

theorem Market.ready (s : Market T H C p L X S D u f r)
    (e : Seating T H p X (lhs L X S u f H p) (range S) (paid L X S u f) a b)
    {v : ℕ → T.V} (w : Available T (occupied T H p L X S u f a b) L X S u f b v)
    (room : 6*S < M) :
    ∃ q A z, Set.EqOn q p H ∧ Frame T H (occupied T H p L X S u f a b) q X S M ∧
      Sparse T (occupied T H p L X S u f a b) q M L (burden X S u H) ∧
      Menu T (occupied T H p L X S u f a b) q M S L A z ∧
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
  exact ⟨q,A,z,eq,c.frame e s.diagram room s.sites.lengths eq,s.sparse c e room,m,sub⟩

#print axioms Market.ready

end Cut.MixOpen
