import Cut.MixOpenDiagram

/-!
Only the short replacement bills can contribute many local labels
to an end strip. A bill below r has index at most 4(r+9)/L.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H C : Finset T.V} {p q : T.V → ℤ}
    {L X S D M : ℕ} {u f : ℕ → ℕ} {r : ℕ → T.V} {a b : ℕ → T.V}

def bills (L X S : ℕ) (u : ℕ → ℕ) :=
  ((special L X S).image (bill L X u)).image (firstAt X)

theorem Scale.index (s : Scale L X S D u) {i : ℕ} (a : i ∈ special L X S) :
    L*i ≤ 4*(bill L X u i + 7) := by
  have cmp := Nat.mul_le_mul_left L (show i ≤ 4*block i by unfold block back; omega)
  rw [Nat.mul_left_comm] at cmp
  have := s.identity (special_sub a)
  have := shift_bound (back i)
  omega

theorem Scale.small_index (s : Scale L X S D u) {i t : ℕ} (a : i ∈ special L X S)
    (low : firstAt X (bill L X u i) < (t : ℤ)) : i < 4*(t/L+2) := by
  have := s.big
  have cmp := s.index a
  have cap := Nat.mod_add_div t L
  have rem := Nat.mod_lt t (by omega : 0 < L)
  have high := s.start
  unfold firstAt at low
  by_contra! no
  have le := Nat.mul_le_mul_left L no
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_comm L 2] at le
  omega

theorem Scale.end_bills (s : Scale L X S D u) (room : 6*S < M)
    (t : ℕ) (g : ℤ → Prop) [DecidablePred g]
    (ends : ∀ x, g x → x < (t : ℤ) ∨ (M : ℤ)-t < x) :
    ((bills L X S u).filter g).card ≤ 16*(t/L+1) := by
  let G := fun i => firstAt X (bill L X u i)
  have sub : (bills L X S u).filter g ⊆ (range (4*(t/L+2))).image G := by
    intro x hx
    obtain ⟨m,h⟩ := mem_filter.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨i,mem_range.mpr (s.small_index hi ?_),rfl⟩
    rcases ends _ h with low|high
    · exact low
    have := s.low (special_sub hi)
    unfold firstAt at high ⊢
    omega
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_range]
  exact (show ∀ n : ℕ, 4*(n+2) ≤ 16*(n+1) by intro n; omega) (t/L)

def burden (X S : ℕ) (u : ℕ → ℕ) {V : Type*} (H : Finset V) :=
  H.card + (gaps X S u).card + 5

theorem Market.left_count (s : Market T H C p L X S D u f r) :
    ∃ Z : Finset ℤ, Z.card ≤ H.card + (gaps X S u).card + 3 ∧
      (lhs L X S u f H p).image (firstAt X) ⊆ Z ∪ bills L X S u := by
  let Z := H.image (slot X p) ∪ firsts X ∪ targets L X S u f
  refine ⟨Z.image (firstAt X),?_,?_⟩
  · apply card_image_le.trans
    have := (lead_facts s.scale.origin_cases).2.1
    have : (H.image (slot X p)).card ≤ H.card := card_image_le
    have : (targets L X S u f).card ≤ (gaps X S u).card := card_image_le
    have := card_union_le (H.image (slot X p)) (firsts X)
    have := card_union_le (H.image (slot X p) ∪ firsts X) (targets L X S u f)
    unfold Z
    omega
  intro x hx
  obtain ⟨i,m,rfl⟩ := mem_image.mp hx
  rcases mem_union.mp m with h|h
  · exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_left _ h)))
  rcases mem_union.mp h with k|k
  · rcases mem_union.mp k with u|u
    · exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_right _ u)))
    exact mem_union_right _ (mem_image_of_mem _ u)
  exact mem_union_left _ (mem_image_of_mem _ (mem_union_right _ k))

theorem Market.sparse (s : Market T H C p L X S D u f r)
    (c : Coords T X S M (lhs L X S u f H p) (range S) a b q)
    (v : Seating T H p X (lhs L X S u f H p) (range S) (paid L X S u f) a b)
    (room : 6*S < M) :
    Sparse T ((lhs L X S u f H p).image a ∪ (range S).image b) q M L (burden X S u H) := by
  obtain ⟨Z,hZ,sub⟩ := s.left_count
  let R := (range S \ range (S-X)).image (lastAt X S M)
  have short : R.card ≤ X := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset (range_mono (Nat.sub_le _ _)),card_range,card_range]
    omega
  have start := s.scale.start
  have ends (t : ℕ) (g : ℤ → Prop) [DecidablePred g]
      (e : ∀ x, g x → x < (t : ℤ) ∨ (M : ℤ)-t < x) :
      ((fixed T ((lhs L X S u f H p).image a ∪ (range S).image b) q M).filter g).card ≤
        burden X S u H + 16*(t/L+1) := by
    apply le_trans _ ((card_union_le (Z ∪ R) ((bills L X S u).filter g)).trans
      (Nat.add_le_add (show (Z ∪ R).card ≤ burden X S u H by
        have := card_union_le Z R
        unfold burden
        omega) (s.scale.end_bills room t g e)))
    apply card_le_card
    intro x hx
    obtain ⟨hit,hg⟩ := mem_filter.mp hx
    rcases mem_union.mp (c.fixed_labels hit) with a|a
    · obtain ⟨i,m,rfl⟩ := mem_image.mp a
      rcases mem_union.mp (sub (mem_image_of_mem _ (mem_sdiff.mp m).1)) with j|j
      · exact mem_union_left _ (mem_union_left _ j)
      exact mem_union_right _ (mem_filter.mpr ⟨j,hg⟩)
    exact mem_union_left _ (mem_union_right _ a)
  refine ⟨(c.charge_bound v s.diagram room).trans ?_,
    fun t => ends t _ (fun _ h => .inl h),fun t => ends t _ (fun _ h => .inr h)⟩
  have := s.scale.paid_size f
  unfold burden
  omega

#print axioms Market.sparse

end Cut.MixOpen
