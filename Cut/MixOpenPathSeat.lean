import Cut.MixOpenRowInj

/-!
The adjacency test for the two path rows. Each ordinary leaf
meets its one prescribed site. Every remaining edge lies within
a single fragment.
-/

namespace Cut.MixOpen.PlanRows
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H C : Finset T.V} {p : T.V → ℤ}
    {L S D : ℕ} {u f : ℕ → ℕ} {r a b : ℕ → T.V} {w : ℕ → ℕ → T.V}
    (v : PlanRows T H p L S u f r w a b) (s : Host T H C p L S D u f r w)
include v s

theorem leaf {y : ℕ} (hy : y ∈ ordinary L 2 S) :
    T.G.Adj (a (supply 2 u y)) (b y) := by
  obtain ⟨x,e⟩ := s.scheduled (mem_sdiff.mp hy).1
  rw [← e,v.old _ (s.owners _ x),v.leaves _ hy]
  exact ((leaf_adj (s.leaves x)).mpr rfl).symm

theorem crosses {x y : ℕ} (hx : x ∈ lhs L 2 S u f H p) (hy : y ∈ range S) :
    T.G.Adj (a x) (b y) ↔ (x,y) ∈ paid L 2 S u f := by
  constructor
  · intro edge
    rcases right_cells (L := L) hy with h|⟨k,l,n⟩
    · have eq := (leaf_adj (s.leaves (s.ordinary_mem h))).mp
        (show T.G.Adj (r (y-4)) (a x) by rw [← v.leaves _ h]; exact edge.symm)
      have val := (s.scheduled (mem_sdiff.mp h).1).2
      have off := s.owners _ (s.ordinary_mem h)
      have same : supply 2 u y = x := by
        apply v.left_inj s (mem_union_left _ (s.line h)) hx
        rw [← val]
        exact (v.old _ off).trans eq
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨y,h,Prod.ext same rfl⟩)))
    rw [v.right n] at edge
    have := n.bounds
    rcases left_view hx with ⟨t,ht,rfl⟩|⟨i,j,m⟩
    · rw [v.old _ ht] at edge
      exact (s.isolated (by omega : k ≤ extent L S) (by omega : 0 < l)
        (by omega) (mem_union_left _ ht) edge.symm).elim
    rw [v.left m] at edge
    have := m.bounds s.repairs
    obtain ⟨e,d⟩ := (s.runs.edge (by omega : i ≤ extent L S) (by omega : 0 < j)
      (by omega) (by omega : k ≤ extent L S) (by omega : l < 18)).mp edge
    exact m.pays s.repairs n e d
  intro h
  rcases paid_cells s.repairs h with ⟨m,rfl⟩|⟨i,j,l,m,n,d⟩
  · exact v.leaf s m
  rw [v.left m,v.right n]
  have := m.bounds s.repairs
  have := n.bounds
  apply (s.runs.edge (by omega : i ≤ extent L S) (by omega : 0 < j)
    (by omega) (by omega : i ≤ extent L S) (by omega : l < 18)).mpr
  exact ⟨rfl,d⟩

theorem seats : Seating T H p 2 (lhs L 2 S u f H p) (range S) (paid L 2 S u f) a b :=
  ⟨v.left_inj s,v.right_inj s,v.separate s,s.left_sites v.old,
    fun _ m _ n h => ⟨v.internal s m n h,v.internal s n m h.symm⟩,
    fun _ m _ n => v.outside s m n,fun _ m _ n => v.crosses s m n⟩

theorem offers :
    Available T (occupied T H p L 2 S u f a b) L 2 S u f b (fun i => w i 13) := by
  have inside (i) (hi : i ∈ lenders L 2 S u f) := (lend_good (mem_sdiff.mp hi).1).1
  have low (i) (hi : i ∈ lenders L 2 S u f) := (mem_Icc.mp (inside i hi)).2
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi j hj e
    exact (s.runs.unique _ (low _ hi) 13 (by decide) _ (low _ hj) 13 (by decide) e).1
  · intro i hi t
    rcases mem_union.mp t with m|m
    · obtain ⟨x,hx,e⟩ := mem_image.mp m
      rcases left_view hx with ⟨z,hz,rfl⟩|⟨k,j,h⟩
      · rw [v.old _ hz] at e
        exact s.apart (low i hi) (by decide : 13 < 18) (mem_union_left _ (e ▸ hz))
      rw [v.left h] at e
      have := h.bounds s.repairs
      obtain ⟨q,r⟩ := s.runs.unique k (by omega) j (by omega) _ (low i hi) 13 (by decide) e
      exact h.vacant hi q r
    rcases v.right_shape s m with n|⟨k,j,g,_,r,_,e⟩
    · exact s.apart (low i hi) (by decide : 13 < 18) (mem_union_right _ n)
    have := s.runs.unique _ g j (by omega) _ (low i hi) 13 (by decide) e
    omega
  · intro i hi j hj edge
    have := (s.runs.edge (low i hi) (by decide : 0 < 13) (by decide) (low j hj)
      (by decide : 13 < 18)).mp edge
    omega
  intro i hi
  refine ⟨mem_union_right _ (mem_image_of_mem _ (s.at_spur (inside _ hi))),?_⟩
  rw [v.right (.station (inside _ hi))]
  constructor
  · exact (s.runs.edge (low i hi) (by decide : 0 < 13) (by decide) (low i hi)
      (by decide : 12 < 18)).mpr ⟨rfl,.inr rfl⟩
  intro z hz edge
  rcases mem_union.mp hz with t|t
  · rcases v.left_shape s t with m|⟨k,j,d,_,r,h,rfl⟩
    · exact (s.isolated (low i hi) (by decide : 0 < 13) (by decide)
        (mem_union_left _ m) edge).elim
    have := (s.runs.edge (low i hi) (by decide : 0 < 13) (by decide) d
      (by omega : j < 18)).mp edge
    omega
  rcases v.right_shape s t with m|⟨k,j,d,_,r,h,rfl⟩
  · exact (s.isolated (low i hi) (by decide : 0 < 13) (by decide)
      (mem_union_right _ m) edge).elim
  obtain ⟨eq,c⟩ := (s.runs.edge (low i hi) (by decide : 0 < 13) (by decide) d
    (by omega : j < 18)).mp edge
  rw [eq,show j = 12 by omega]

#print axioms seats
#print axioms offers

end Cut.MixOpen.PlanRows
