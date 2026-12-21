import Cut.LowerCount

/-! Proposition 1.4 and the uniform part of Theorem 18.1.
At least N^(N/4) classes can be obtained with a common cut, the same
principal labels and the finer distribution of the exceptional edges. -/

noncomputable section
namespace Cut.Count
open G57 Filter Real
open scoped Topology Classical
universe u

theorem uniform :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {V : Type u} [Fintype V] (T : SimpleGraph V)
      [DecidableRel T.Adj] {N : ℕ}, T.IsTree → Fintype.card V = N+1 →
      1 ≤ N → C * skeletonEdges T ≤ N →
      ∃ (r j : ℕ) (g : V → ℕ), r*N ≤ C*(skeletonEdges T)^2 ∧
        0 < fine_pinned T j g r ∧
        (N : ℝ)/4*log N ≤ log (fine_pinned T j g r) := by
  obtain ⟨C,c,run⟩ := lower_fine_count.{u} 2 le_rfl
  refine ⟨C,c,?_⟩
  intro V _ T _ N ht hn hN large
  have pos := skeleton_pos ht (by omega)
  obtain ⟨r,j,g,cost,_,many,rich⟩ := run T ht hn rfl pos (s := 1) le_rfl (by omega) large
  refine ⟨r,j,g,cost rfl,many,?_⟩
  rw [Nat.cast_one,mul_one,Nat.cast_ofNat] at rich
  linarith only [rich]

theorem balanced_chains :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {V : Type u} [Fintype V] (T : SimpleGraph V)
      [DecidableRel T.Adj] {N : ℕ}, T.IsTree → Fintype.card V = N+1 →
      1 ≤ N → C * skeletonEdges T ≤ N →
      ∃ (f : Label V) (j r : ℕ), Realizes T f ∧ j+1 < Fintype.card V ∧
        misses T f j = r ∧ r*N ≤ C*(skeletonEdges T)^2 ∧ FineLabel T f j r := by
  obtain ⟨C,c,run⟩ := uniform.{u}
  refine ⟨C,c,?_⟩
  intro V _ T _ N ht hn hN large
  obtain ⟨r,j,g,cost,pos,_⟩ := run T ht hn hN large
  obtain ⟨s,hs⟩ := Finset.card_pos.mp pos
  obtain ⟨f,⟨hf,⟨cut,num,_⟩,fine⟩,_⟩ := (mem_classes T).mp hs
  exact ⟨f,j,r,hf,cut,num,cost,fine⟩

#print axioms uniform
#print axioms balanced_chains

end Cut.Count
