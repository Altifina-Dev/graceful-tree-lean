import Cut.MixOpenTrackMenu

/-!
Only the widely spaced separate targets and the original sites
can account for labels left inside the central interval.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H : Finset T.V} {p q : T.V → ℤ}
    {L G D t y X M : ℕ} {a b : ℕ → T.V} {E : Finset Scan.Pair} {r : ℕ → ℕ}

theorem Scan.Spaced.interval (s : Scan.Spaced G E) (g : 1 ≤ G) (y t : ℕ) :
    ((Scan.targets E).filter (fun i => y ≤ i ∧ i ≤ y+t)).card ≤ t/G+1 := by
  let f (z : ℕ) := (z-y)/G
  let Z := (Scan.targets E).filter (fun i => y ≤ i ∧ i ≤ y+t)
  have inj : Set.InjOn f Z := by
    intro i hi j hj eq
    obtain ⟨m,lo,_⟩ := mem_filter.mp hi
    obtain ⟨n,lo',_⟩ := mem_filter.mp hj
    obtain ⟨e,he,rfl⟩ := Scan.mem_target.mp m
    obtain ⟨d,hd,rfl⟩ := Scan.mem_target.mp n
    by_cases same : e = d
    · rw [same]
    have := s e he d hd same
    have := Nat.mod_lt (e.2-y) g
    have := Nat.mod_lt (d.2-y) g
    have := Nat.mod_add_div (e.2-y) G
    have k := Nat.mod_add_div (d.2-y) G
    unfold f at eq
    rw [← eq] at k
    omega
  rw [← card_image_of_injOn inj]
  apply le_trans _ (card_range _).le
  apply card_le_card
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  have := (mem_filter.mp hz).2
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : z-y ≤ t)))

theorem Scan.State.sparse {B : Finset ℕ}
    (s : Scan.State L G B X y E r) (g : 1 ≤ G)
    (coord : Coords T X (X+y) M (forestL T H p X) (forestR X E r) a b q)
    (d : Diagram X (X+y) (forestL T H p X) (forestR X E r) (Scan.path L X r ∪ E))
    (v : Seating T H p X (forestL T H p X) (forestR X E r) (Scan.path L X r ∪ E) a b)
    (room : 6*(X+y) < M) :
    Sparse T (forestP T H p X E r a b) q M G H.card := by
  let Z := (H.image (slot X p)).image (firstAt X)
  have short : Z.card ≤ H.card := card_image_le.trans card_image_le
  have ends (t : ℕ) (f : ℤ → Prop) [DecidablePred f]
      (e : ∀ i, f i → i < (t : ℤ) ∨ (M : ℤ)-t < i) :
      ((fixed T (forestP T H p X E r a b) q M).filter f).card ≤ H.card + 16*(t/G+1) := by
    let R := ((Scan.targets E).filter (fun i => y ≤ i ∧ i ≤ y+t)).image (lastAt X (X+y) M)
    have bound : R.card ≤ t/G+1 := card_image_le.trans (s.spaced.interval g y t)
    apply le_trans _ ((card_union_le Z R).trans (Nat.add_le_add short (bound.trans (by omega))))
    apply card_le_card
    intro x hx
    obtain ⟨hit,hf⟩ := mem_filter.mp hx
    rcases mem_union.mp (coord.fixed_labels hit) with a|a
    · obtain ⟨i,m,rfl⟩ := mem_image.mp a
      obtain ⟨m,n⟩ := mem_sdiff.mp m
      exact mem_union_left _ (mem_image_of_mem _ ((mem_union.mp m).resolve_left n))
    obtain ⟨i,m,rfl⟩ := mem_image.mp a
    obtain ⟨m,n⟩ := mem_sdiff.mp m
    have low : y ≤ i := by
      rw [mem_range] at n
      omega
    have tar := (mem_union.mp m).resolve_left (fun h => (s.used h).not_ge low)
    have hi := d.right _ m
    have side := e _ hf
    unfold lastAt at side
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨tar,low,by omega⟩))
  refine ⟨(coord.charge_bound v d room).trans ?_,
    fun t => ends t _ (fun _ h => .inl h),fun t => ends t _ (fun _ h => .inr h)⟩
  have num := congrArg card s.paid
  rw [card_image_of_injOn s.unique,card_range] at num
  omega

#print axioms Scan.State.sparse

end Cut.MixOpen
