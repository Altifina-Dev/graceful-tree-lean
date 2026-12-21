import Cut.MixOpenTrackInj

/-!
The forest scan realizes the prescribed incidence relation.
A right depth on a path meets its adjacent even positions on
that path. Each separate payment meets just its own branch.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H : Finset T.V} {p : T.V → ℤ}
    {L G D t y : ℕ} {z w a b : ℕ → T.V} {E : Finset Scan.Pair} {r : ℕ → ℕ}

namespace ScanRows
variable (v : ScanRows T H p L t z w E r a b)
    (c : Tracks T H L G D t z) (s : Scanned T L G t y z E r)
    (h : Sites T L H p) (e : Twigs T L t z w)
include v c s e

theorem outer {x z' : T.V} (hx : x ∈ (forestR (L*t) E r).image b)
    (hz : z' ∈ (forestR (L*t) E r).image b) : ¬ T.G.Adj x z' := by
  have separate (i) (hi : i < L*t) (k) (hk : k ∈ branches T z L t) :
      ¬ T.G.Adj (w k) (oddAt T z L i) := by
    intro edge
    obtain ⟨u,d⟩ := split_index hi c.big
    obtain ⟨p,q⟩ := split_index (mem_range.mp (mem_filter.mp hk).1) c.big
    have same := (e.touching c hk u (by omega : 2*(i%L)+1 ≤ 2*L)).mp edge
    have := c.distinct p (by omega : 2*(k%L) ≤ 2*L) u (by omega : 2*(i%L)+1 ≤ 2*L) same
    omega
  intro adj
  rcases v.right_shape s hx with ⟨i,hi,rfl⟩|⟨k,hk,rfl⟩ <;>
    rcases v.right_shape s hz with ⟨j,hj,rfl⟩|⟨m,hm,rfl⟩
  · obtain ⟨u,d⟩ := split_index hi c.big
    obtain ⟨p,q⟩ := split_index hj c.big
    have same := (c.adjacent u (by omega : 2*(i%L)+1 ≤ 2*L) p
      (by omega : 2*(j%L)+1 ≤ 2*L)).mp adj
    unfold beside at same
    omega
  · exact separate _ hi _ hm adj.symm
  · exact separate _ hj _ hk adj
  exact e.apart c hk hm adj

theorem actual {x j : ℕ} (hx : x ∈ forestL T H p (L*t)) (hj : j ∈ forestR (L*t) E r)
    (adj : T.G.Adj (a x) (b j)) : (x,j) ∈ Scan.path L (L*t) r ∪ E := by
  rcases mem_union.mp hx with hx|hx
  · have low := mem_range.mp hx
    rw [v.even _ low] at adj
    rcases mem_union.mp hj with m|m
    · obtain ⟨i,h,rfl⟩ := mem_image.mp m
      have u := mem_range.mp h
      rw [v.odd _ u] at adj
      exact mem_union_left _ (Scan.path_edge.mpr ⟨i,u,rfl,(c.cross low u).mp adj⟩)
    obtain ⟨q,hq,rfl⟩ := Scan.mem_target.mp m
    rw [v.twig _ hq] at adj
    obtain ⟨u,d⟩ := split_index low c.big
    have hit := s.branches _ hq
    have same := (e.touching c hit u (by omega : 2*(x%L) ≤ 2*L)).mp adj.symm
    rw [← c.even_inj (mem_filter.mp hit).1 hx same]
    exact mem_union_right _ hq
  obtain ⟨x,h,rfl⟩ := mem_image.mp hx
  rw [v.old _ h] at adj
  rcases v.right_shape s (mem_image_of_mem b hj) with ⟨i,m,q⟩|⟨k,m,q⟩
  · rw [← q] at adj
    obtain ⟨u,d⟩ := split_index m c.big
    exact ((c.sites u (by omega : 2*(i%L)+1 ≤ 2*L)).2 x h adj).elim
  rw [← q] at adj
  exact ((e.sites c m).2 x h adj).elim

theorem prescribed {x j : ℕ} (m : (x,j) ∈ Scan.path L (L*t) r ∪ E) :
    T.G.Adj (a x) (b j) := by
  rcases mem_union.mp m with t'|t'
  · obtain ⟨i,h,rfl,g⟩ := Scan.path_edge.mp t'
    have low : x < L*t := by
      rcases g with rfl|⟨rfl,no⟩
      · exact h
      by_contra! p
      rw [show i+1 = L*t by omega,Nat.mul_mod_right] at no
      contradiction
    rw [v.even _ low,v.odd _ h]
    exact (c.cross low h).mpr g
  have b := s.branches _ t'
  have low := mem_range.mp (mem_filter.mp b).1
  rw [v.even _ low,v.twig _ t']
  exact (e.edge c b).symm

include h in
theorem seating : Seating T H p (L*t) (forestL T H p (L*t)) (forestR (L*t) E r)
    (Scan.path L (L*t) r ∪ E) a b := by
  refine ⟨v.left_inj c,v.right_inj c s e,v.disjoint c s e,?_,
    fun _ m _ n adj => ⟨v.internal c m n adj,v.internal c n m adj.symm⟩,
    fun _ m _ n => v.outer c s e m n,
    fun _ m _ n => ⟨v.actual c s e m n,v.prescribed c s e⟩⟩
  intro x hx
  refine ⟨_,mem_union_right _ (mem_image_of_mem (slot _ p) hx),v.old _ hx,?_⟩
  have := (h.range _ hx).1
  unfold slot
  omega

end ScanRows

#print axioms ScanRows.seating

end Cut.MixOpen
