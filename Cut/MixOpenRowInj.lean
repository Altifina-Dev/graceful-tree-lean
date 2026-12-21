import Cut.MixOpenHost

/-!
Site, leaf and fragment positions are disjoint. The odd and even
fragment cells give an independent right side and no new internal
edges on the left.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H C : Finset T.V} {p : T.V → ℤ}
    {L S D : ℕ} {u f : ℕ → ℕ} {r a b : ℕ → T.V} {w : ℕ → ℕ → T.V}

theorem left_view {x : ℕ} (h : x ∈ lhs L 2 S u f H p) :
    (∃ v ∈ H, slot 2 p v = x) ∨ ∃ i j, LeftCell L S u f x i j := by
  rcases mem_union.mp h with m|m
  · exact .inl (mem_image.mp m)
  exact .inr (left_cells m)

namespace PlanRows
variable (v : PlanRows T H p L S u f r w a b) (s : Host T H C p L S D u f r w)
include v s

theorem left_inj : Set.InjOn a (lhs L 2 S u f H p) := by
  intro x hx y hy e
  rcases left_view hx with ⟨z,hz,rfl⟩|⟨i,j,m⟩ <;>
    rcases left_view hy with ⟨t,ht,rfl⟩|⟨k,l,n⟩
  · rw [v.old _ hz,v.old _ ht] at e
    exact congrArg (slot 2 p) e
  · rw [v.old _ hz,v.left n] at e
    obtain ⟨low,_,up,_⟩ := n.bounds s.repairs
    exact (s.apart (j := l) low (by omega) (mem_union_left _ (e ▸ hz))).elim
  · rw [v.left m,v.old _ ht] at e
    obtain ⟨low,_,up,_⟩ := m.bounds s.repairs
    exact (s.apart (j := j) low (by omega) (mem_union_left _ (e.symm ▸ ht))).elim
  rw [v.left m,v.left n] at e
  have := m.bounds s.repairs
  have := n.bounds s.repairs
  obtain ⟨eq,h⟩ := s.runs.unique i (by omega) j (by omega) k (by omega) l (by omega) e
  exact m.position s.repairs n eq h

theorem right_inj : Set.InjOn b (range S) := by
  intro x hx y hy e
  rcases right_cells (L := L) hx with m|⟨i,j,m⟩ <;>
    rcases right_cells (L := L) hy with n|⟨k,l,n⟩
  · rw [v.leaves _ m,v.leaves _ n] at e
    have := (mem_Ico.mp (mem_sdiff.mp m).1).1
    have := (mem_Ico.mp (mem_sdiff.mp n).1).1
    have := mem_range.mp hx
    have := mem_range.mp hy
    have cmp := s.ordered (mem_range.mpr (by omega : x-4 < S))
      (mem_range.mpr (by omega : y-4 < S)) e
    omega
  · rw [v.leaves _ m,v.right n] at e
    have := n.bounds
    exact (s.apart (i := k) (j := l) (by omega) (by omega)
      (mem_union_right _ (e ▸ s.ordinary_mem m))).elim
  · rw [v.right m,v.leaves _ n] at e
    have := m.bounds
    exact (s.apart (i := i) (j := j) (by omega) (by omega)
      (mem_union_right _ (e.symm ▸ s.ordinary_mem n))).elim
  rw [v.right m,v.right n] at e
  have := m.bounds
  have := n.bounds
  obtain ⟨eq,h⟩ := s.runs.unique i (by omega) j (by omega) k (by omega) l (by omega) e
  exact m.position n eq h

theorem left_shape {x : T.V} (h : x ∈ (lhs L 2 S u f H p).image a) :
    x ∈ H ∨ ∃ i j, i ≤ extent L S ∧ 7 ≤ j ∧ j ≤ 13 ∧ j%2 = 1 ∧ w i j = x := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  rcases left_view ht with ⟨z,hz,rfl⟩|⟨i,j,m⟩
  · rw [v.old _ hz]
    exact .inl hz
  obtain ⟨u,l,r,k⟩ := m.bounds s.repairs
  exact .inr ⟨i,j,u,l,r,k,(v.left m).symm⟩

theorem right_shape {x : T.V} (h : x ∈ (range S).image b) :
    x ∈ C ∨ ∃ i j, i ≤ extent L S ∧ 6 ≤ j ∧ j ≤ 12 ∧ j%2 = 0 ∧ w i j = x := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  rcases right_cells (L := L) ht with m|⟨i,j,m⟩
  · rw [v.leaves _ m]
    exact .inl (s.ordinary_mem m)
  obtain ⟨u,l,r,k⟩ := m.bounds
  exact .inr ⟨i,j,u,l,r,k,(v.right m).symm⟩

theorem separate : Disjoint ((lhs L 2 S u f H p).image a) ((range S).image b) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases v.left_shape s hx with m|⟨i,j,h,_,l,z,rfl⟩
  · rcases v.right_shape s hy with n|⟨k,t,g,_,r,_,rfl⟩
    · exact disjoint_left.mp s.outer m n
    exact s.apart g (by omega : t < 18) (mem_union_left _ m)
  rcases v.right_shape s hy with n|⟨k,t,g,_,r,p,e⟩
  · exact s.apart h (by omega : j < 18) (mem_union_right _ n)
  have := s.runs.unique _ g _ (by omega : t < 18) _ h _ (by omega : j < 18) e
  omega

theorem internal {x y : T.V} (hx : x ∈ (lhs L 2 S u f H p).image a)
    (hy : y ∈ (lhs L 2 S u f H p).image a) (edge : T.G.Adj x y) : x ∈ H := by
  rcases v.left_shape s hx with m|⟨i,j,h,low,l,z,rfl⟩
  · exact m
  rcases v.left_shape s hy with n|⟨k,t,g,_,r,p,rfl⟩
  · exact (s.isolated h (by omega : 0 < j) (by omega) (mem_union_left _ n) edge).elim
  have := (s.runs.edge h (by omega : 0 < j) (by omega) g (by omega : t < 18)).mp edge
  omega

theorem outside {x y : T.V} (hx : x ∈ (range S).image b)
    (hy : y ∈ (range S).image b) : ¬ T.G.Adj x y := by
  intro edge
  rcases v.right_shape s hx with m|⟨i,j,h,low,l,z,rfl⟩
  · rcases v.right_shape s hy with n|⟨k,t,g,p,r,_,rfl⟩
    · exact s.leaf_clear m n edge
    exact s.isolated g (by omega : 0 < t) (by omega) (mem_union_right _ m) edge.symm
  rcases v.right_shape s hy with n|⟨k,t,g,_,r,p,rfl⟩
  · exact s.isolated h (by omega : 0 < j) (by omega) (mem_union_right _ n) edge
  have := (s.runs.edge h (by omega : 0 < j) (by omega) g (by omega : t < 18)).mp edge
  omega

end PlanRows

#print axioms PlanRows.left_inj
#print axioms PlanRows.outside

end Cut.MixOpen
