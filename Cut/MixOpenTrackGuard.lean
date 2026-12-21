import Cut.MixOpenTrackLayers

/-!
The reserved region includes the two layers around every path,
including the neighbors of all separate payments and offers.
Its size and degree bounds do not involve the site cutoffs.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H F : Finset T.V} {p : T.V → ℤ}
    {L G D t y : ℕ} {z w a b : ℕ → T.V} {E : Finset Scan.Pair} {r : ℕ → ℕ}

theorem growth (h : ∀ x ∈ F, T.G.degree x ≤ D) :
    (T.grow F).card ≤ F.card*(D+1) := by
  rw [Nat.mul_succ,add_comm]
  exact (T.grow_size _).trans (Nat.add_le_add_left (T.mass_bound _ _ h) _)

namespace Tracks
variable (c : Tracks T H L G D t z)
include c

theorem protected_layers (x) (hx : x ∈ fringe T z L t) : T.Clear H D 2 x := by
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
  obtain ⟨k,hk,p⟩ := layers_reach m
  exact (c.clear (mem_range.mp hi) hk).near p (by decide)

theorem fringe_size : (fringe T z L t).card ≤ 3*(L*t)*(D+1)^2 := by
  have one (i) (hi : i ∈ range t) : (layers T z L i).card ≤ 3*L*(D+1)^2 := by
    let s := line T z (2*L) i
    have low : s.card ≤ 3*L := by
      have := c.big
      exact card_image_le.trans ((card_range _).le.trans (by omega))
    have cap (x) (hx : x ∈ T.grow (T.grow s)) :=
      (c.protected_layers x (mem_biUnion.mpr ⟨_,hi,hx⟩)).here.2
    have f (x) (hx : x ∈ T.grow s) := cap x (Tree.mem_grow.mpr (.inl hx))
    have g (x) (hx : x ∈ s) := f x (Tree.mem_grow.mpr (.inl hx))
    rw [sq,← mul_assoc]
    exact (growth f).trans (Nat.mul_le_mul_right _
      ((growth g).trans (Nat.mul_le_mul_right _ low)))
  have cmp := card_biUnion_le_card_mul _ _ _ one
  rw [card_range] at cmp
  exact cmp.trans (by apply le_of_eq; ring)

end Tracks

def Inner (T : Tree) (z : ℕ → T.V) (L t : ℕ) (x : T.V) :=
  ∃ i < t, x ∈ T.grow (line T z (2*L) i)

theorem Inner.here {x : T.V} (h : Inner T z L t x) : x ∈ fringe T z L t := by
  obtain ⟨i,m,e⟩ := h
  exact mem_biUnion.mpr ⟨_,mem_range.mpr m,Tree.mem_grow.mpr (.inl e)⟩

theorem Inner.neighbor {x : T.V} (h : Inner T z L t x) (y) (e : T.G.Adj x y) :
    y ∈ fringe T z L t := by
  obtain ⟨i,m,n⟩ := h
  exact mem_biUnion.mpr ⟨_,mem_range.mpr m,Tree.mem_grow.mpr (.inr ⟨_,n,e⟩)⟩

theorem ScanRows.guard (v : ScanRows T H p L t z w E r a b)
    (c : Tracks T H L G D t z) (s : Scanned T L G t y z E r)
    (e : Twigs T L t z w) :
    let P := forestP T H p (L*t) E r a b
    let J := fringe T z L t
    P ⊆ H ∪ J ∧ Guard T H P J (L*t+y) (fun _ => (range (t/10)).image (tip T z L)) := by
  intro P J
  have onpath (i k) (_hi : i < t) (hk : k ≤ 2*L) :
      dot T z i k ∈ line T z (2*L) i :=
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hk))
  have inP (x) (hx : x ∈ P) (n : x ∉ H) : Inner T z L t x := by
    rcases mem_union.mp hx with l|u
    · obtain ⟨j,hj,rfl⟩ := (v.left_shape l).resolve_left n
      obtain ⟨p,q⟩ := split_index hj c.big
      exact ⟨_,p,Tree.mem_grow.mpr (.inl (onpath _ _ p (by omega)))⟩
    rcases v.right_shape s u with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · obtain ⟨p,q⟩ := split_index hj c.big
      exact ⟨_,p,Tree.mem_grow.mpr (.inl (onpath _ _ p (by omega)))⟩
    obtain ⟨p,q⟩ := split_index (mem_range.mp (mem_filter.mp hj).1) c.big
    exact ⟨_,p,Tree.mem_grow.mpr (.inr ⟨_,onpath _ _ p (by omega),(e.edge c hj).symm⟩)⟩
  have off (x) (hx : x ∈ (range (t/10)).image (tip T z L)) : Inner T z L t x := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    have := mem_range.mp m
    have h : i < t := by omega
    exact ⟨_,h,Tree.mem_grow.mpr (.inl (onpath _ _ h le_rfl))⟩
  refine ⟨?_,fun _ m n y e => .inr ((inP _ m n).neighbor _ e),
    fun _ _ _ m => (off _ m).here, fun _ _ _ m y e => .inr ((off _ m).neighbor _ e)⟩
  intro x hx
  by_cases n : x ∈ H
  · exact mem_union_left _ n
  exact mem_union_right _ (inP x hx n).here

#print axioms Tracks.fringe_size
#print axioms ScanRows.guard

end Cut.MixOpen
