import Cut.MixOpenScanRows

/-!
The four classes of positions are disjoint. The two classes of
right vertices together form an independent set. On the left
only site edges can occur.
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

include v in
theorem left_shape {x : T.V} (m : x ∈ (forestL T H p (L*t)).image a) :
    x ∈ H ∨ ∃ i < L*t, evenAt T z L i = x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  rcases mem_union.mp hi with k|k
  · exact .inr ⟨_,mem_range.mp k,(v.even _ (mem_range.mp k)).symm⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp k
  rw [v.old _ hx]
  exact .inl hx

include v s in
theorem right_shape {x : T.V} (m : x ∈ (forestR (L*t) E r).image b) :
    (∃ i < L*t, oddAt T z L i = x) ∨ ∃ k ∈ branches T z L t, w k = x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  rcases mem_union.mp hi with k|k
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp k
    exact .inl ⟨_,mem_range.mp hx,(v.odd _ (mem_range.mp hx)).symm⟩
  obtain ⟨x,hx,rfl⟩ := Scan.mem_target.mp k
  exact .inr ⟨_,s.branches _ hx,(v.twig _ hx).symm⟩

include v c in
theorem left_inj : Set.InjOn a (forestL T H p (L*t)) := by
  intro i hi j hj eq
  rcases mem_union.mp hi with m|m <;> rcases mem_union.mp hj with n|n
  · rw [v.even _ (mem_range.mp m),v.even _ (mem_range.mp n)] at eq
    exact c.even_inj m n eq
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp n
    rw [v.even _ (mem_range.mp m),v.old _ hx] at eq
    obtain ⟨u,r⟩ := split_index (mem_range.mp m) c.big
    exact ((c.sites u (by omega : 2*(i%L) ≤ 2*L)).1 (show evenAt T z L i ∈ H from eq.symm ▸ hx)).elim
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    rw [v.even _ (mem_range.mp n),v.old _ hx] at eq
    obtain ⟨u,r⟩ := split_index (mem_range.mp n) c.big
    exact ((c.sites u (by omega : 2*(j%L) ≤ 2*L)).1 (show evenAt T z L j ∈ H from eq ▸ hx)).elim
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  obtain ⟨y,hy,rfl⟩ := mem_image.mp n
  rw [v.old _ hx,v.old _ hy] at eq
  exact congrArg (slot _ p) eq

include v c s e in
theorem right_inj : Set.InjOn b (forestR (L*t) E r) := by
  intro i hi j hj eq
  rcases mem_union.mp hi with m|m <;> rcases mem_union.mp hj with n|n
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp n
    rw [v.odd _ (mem_range.mp hx),v.odd _ (mem_range.mp hy)] at eq
    exact congrArg r (c.odd_inj hx hy eq)
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨y,hy,rfl⟩ := Scan.mem_target.mp n
    rw [v.odd _ (mem_range.mp hx),v.twig _ hy] at eq
    obtain ⟨u,h⟩ := split_index (mem_range.mp hx) c.big
    exact (e.distinct c (s.branches _ hy) u (by omega : 2*(x%L)+1 ≤ 2*L) eq.symm).elim
  · obtain ⟨x,hx,rfl⟩ := Scan.mem_target.mp m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp n
    rw [v.twig _ hx,v.odd _ (mem_range.mp hy)] at eq
    obtain ⟨u,h⟩ := split_index (mem_range.mp hy) c.big
    exact (e.distinct c (s.branches _ hx) u (by omega : 2*(y%L)+1 ≤ 2*L) eq).elim
  obtain ⟨x,hx,rfl⟩ := Scan.mem_target.mp m
  obtain ⟨y,hy,rfl⟩ := Scan.mem_target.mp n
  rw [v.twig _ hx,v.twig _ hy] at eq
  exact congrArg Prod.snd (s.once hx hy (e.inj c (s.branches _ hx) (s.branches _ hy) eq))

include v c s e in
theorem disjoint :
    Disjoint ((forestL T H p (L*t)).image a) ((forestR (L*t) E r).image b) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases v.left_shape hx with m|⟨i,hi,rfl⟩
  · rcases v.right_shape s hy with ⟨j,hj,rfl⟩|⟨k,hk,rfl⟩
    · obtain ⟨u,d⟩ := split_index hj c.big
      exact (c.sites u (by omega : 2*(j%L)+1 ≤ 2*L)).1 m
    exact (e.sites c hk).1 m
  obtain ⟨u,d⟩ := split_index hi c.big
  rcases v.right_shape s hy with ⟨j,hj,h⟩|⟨k,hk,h⟩
  · obtain ⟨p,q⟩ := split_index hj c.big
    have := c.distinct p (by omega : 2*(j%L)+1 ≤ 2*L) u (by omega : 2*(i%L) ≤ 2*L) h
    omega
  exact e.distinct c hk u (by omega : 2*(i%L) ≤ 2*L) h

include v c in
theorem internal {x y : T.V} (hx : x ∈ (forestL T H p (L*t)).image a)
    (hy : y ∈ (forestL T H p (L*t)).image a) (edge : T.G.Adj x y) : x ∈ H := by
  rcases v.left_shape hx with m|⟨i,hi,rfl⟩
  · exact m
  obtain ⟨u,d⟩ := split_index hi c.big
  rcases v.left_shape hy with n|⟨j,hj,rfl⟩
  · exact ((c.sites u (by omega : 2*(i%L) ≤ 2*L)).2 _ n edge.symm).elim
  obtain ⟨p,q⟩ := split_index hj c.big
  have cmp := (c.adjacent u (by omega : 2*(i%L) ≤ 2*L) p
    (by omega : 2*(j%L) ≤ 2*L)).mp edge
  unfold beside at cmp
  omega

end ScanRows

#print axioms ScanRows.disjoint

end Cut.MixOpen
