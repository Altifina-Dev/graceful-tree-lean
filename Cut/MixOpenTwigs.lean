import Cut.MixOpenSpine

/-!
Select a private child of each designated even position by
excluding the preceding odd vertex. Its edge back to the
branch is the only one it has on any selected path.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Twigs (T : Tree) (L t : ℕ) (z : ℕ → T.V) (w : ℕ → T.V) : Prop where
  up : ∀ x ∈ branches T z L t, T.R.parent (w x) = evenAt T z L x
  off : ∀ x ∈ branches T z L t, w x ≠ dot T z (x/L) (2*(x%L)-1)

variable {T : Tree} {H : Finset T.V} {L G D t : ℕ} {z w : ℕ → T.V}

theorem Tracks.twigs (a : Tracks T H L G D t z) : ∃ w, Twigs T L t z w := by
  have pick (x) (hx : x ∈ branches T z L t) :
      ∃ v, T.R.parent v = evenAt T z L x ∧ v ≠ dot T z (x/L) (2*(x%L)-1) := by
    obtain ⟨hit,_,high⟩ := mem_filter.mp hx
    obtain ⟨i,u⟩ := split_index (mem_range.mp hit) a.big
    have old : evenAt T z L x ∉ H := (a.sites i (by omega : 2*(x%L) ≤ 2*L)).1
    have nr : evenAt T z L x ≠ T.R.root := fun e => old (e.symm ▸ a.root)
    rw [T.degree_children nr] at high
    by_contra! h
    have le : (T.down univ (evenAt T z L x)).card ≤ 1 := by
      exact card_le_one.mpr fun _ m _ n =>
        (h _ (T.mem_down.mp m).2).trans (h _ (T.mem_down.mp n).2).symm
    omega
  letI : Nonempty T.V := ⟨T.R.root⟩
  choose! w up off using pick
  exact ⟨w,up,off⟩

namespace Twigs
variable (b : Twigs T L t z w) (a : Tracks T H L G D t z)
    {x y i j : ℕ}
include b a

theorem distinct (hx : x ∈ branches T z L t) (hi : i < t) (hj : j ≤ 2*L) :
    w x ≠ dot T z i j := by
  intro e
  obtain ⟨m,_,_⟩ := mem_filter.mp hx
  obtain ⟨p,q⟩ := split_index (mem_range.mp m) a.big
  have up := b.up _ hx
  rw [e] at up
  obtain ⟨u,v⟩ := a.parent hi hj p (by omega : 2*(x%L) ≤ 2*L) up
  apply b.off _ hx
  rw [e,u,show j = 2*(x%L)-1 by omega]

theorem edge (hx : x ∈ branches T z L t) : T.G.Adj (w x) (evenAt T z L x) := by
  obtain ⟨p,q⟩ := split_index (mem_range.mp (mem_filter.mp hx).1) a.big
  exact T.neighbors.mpr
    ⟨b.distinct a hx p (by omega : 2*(x%L) ≤ 2*L),.inl (b.up _ hx)⟩

theorem sites (hx : x ∈ branches T z L t) :
    w x ∉ H ∧ ∀ v ∈ H, ¬ T.G.Adj v (w x) := by
  obtain ⟨p,q⟩ := split_index (mem_range.mp (mem_filter.mp hx).1) a.big
  have clear := (a.clear p (by omega : 2*(x%L) ≤ 2*L)).near
    (Tree.Reach.one (b.edge a hx).symm) (by decide : 1+1 ≤ 4)
  exact ⟨clear.here.1,fun v m e => (clear _ (Tree.Reach.one e.symm)).1 m⟩

theorem touching (hx : x ∈ branches T z L t) (hi : i < t) (hj : j ≤ 2*L) :
    T.G.Adj (w x) (dot T z i j) ↔ evenAt T z L x = dot T z i j := by
  constructor
  · intro edge
    rcases (T.neighbors.mp edge).2 with e|e
    · exact (b.up _ hx).symm.trans e
    by_cases sm : j < 2*L
    · exact (b.distinct a hx hi sm (e.symm.trans (T.up_succ _ _).symm)).elim
    obtain ⟨p,q⟩ := split_index (mem_range.mp (mem_filter.mp hx).1) a.big
    have same := a.apart i hi (x/L) p j hj (2*(x%L)) (by omega)
      (((Tree.Reach.one edge.symm).append (Tree.Reach.one (b.edge a hx))).extend (by omega))
    subst i
    have fall := a.falling p hj
    rw [e] at fall
    have nr : w x ≠ T.R.root := fun g => (b.sites a hx).1 (g.symm ▸ a.root)
    have old := T.R.fall _ nr
    rw [b.up _ hx] at old
    exact ((old.trans fall).not_ge (a.depth p hj (by omega : 2*(x%L) ≤ j))).elim
  intro e
  exact e ▸ b.edge a hx

theorem apart (hx : x ∈ branches T z L t) (hy : y ∈ branches T z L t) :
    ¬ T.G.Adj (w x) (w y) := by
  obtain ⟨i,p⟩ := split_index (mem_range.mp (mem_filter.mp hx).1) a.big
  obtain ⟨j,q⟩ := split_index (mem_range.mp (mem_filter.mp hy).1) a.big
  intro edge
  rcases (T.neighbors.mp edge).2 with e|e
  · exact b.distinct a hy i (by omega : 2*(x%L) ≤ 2*L) (e.symm.trans (b.up _ hx))
  exact b.distinct a hx j (by omega : 2*(y%L) ≤ 2*L) (e.symm.trans (b.up _ hy))

theorem inj : Set.InjOn w (branches T z L t) := by
  intro x hx y hy e
  apply a.even_inj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  rw [← b.up x hx,← b.up y hy,e]

end Twigs

#print axioms Tracks.twigs
#print axioms Twigs.touching

end Cut.MixOpen
