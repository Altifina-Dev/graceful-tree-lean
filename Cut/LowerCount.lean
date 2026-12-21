import Cut.LowerCountWords
import Cut.FineGraph
import Cut.Many

/-!
For each accuracy choose a uniform threshold on the average chain
length. A single cut and one choice of the principal labels work
throughout the resulting family of automorphism classes. The
first bound also gives the balance and matching properties.
-/

namespace Cut.Count

open G57

universe u

theorem lower_fine_count (a : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] {N m s : ℕ},
      T.IsTree → Fintype.card V = N+1 → m = skeletonEdges T → 0 < m →
      1 ≤ s → s ≤ 3*m → C*m ≤ N →
      ∃ r j g, (s = 1 → r*N ≤ C*m^2) ∧ (C*m^2 ≤ N*s → a*r ≤ s) ∧
        0 < fine_pinned T j g r ∧
        (1 - 1/(a:ℝ))*((N:ℝ)/2)*Real.log ((N:ℝ)*s) ≤ Real.log (fine_pinned T j g r) := by
  classical
  obtain ⟨C,c,run⟩ := lower_words_of_many.{u} Exchange.many_admissible a ha
  refine ⟨C,c,?_⟩
  intro V _ T _ N m s ht order hm pos hs lim big
  have hn : 0 < N := lt_of_lt_of_le (Nat.mul_pos c pos) big
  obtain ⟨S⟩ := TreeSkeleton.exists_of_tree ht (by omega)
  let e := (Fintype.equivFinOfCardEq (S.chain_count.trans hm.symm)).symm
  obtain ⟨r,M,fixed,price,hM,mass,fam⟩ := run T S e ht order pos hs lim big
  obtain ⟨j,g,card⟩ := Cut.Count.fine_family S e order fam
  exact ⟨r,j,g,fixed,price,hM.trans_le card,
    mass.trans (Real.log_le_log (by positivity) (by exact_mod_cast card))⟩

#print axioms lower_fine_count

theorem lower_count (a : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] {N m s : ℕ},
      T.IsTree → Fintype.card V = N+1 → m = skeletonEdges T → 0 < m →
      1 ≤ s → s ≤ 3*m → C*m ≤ N →
      ∃ r j g, (s = 1 → r*N ≤ C*m^2) ∧ (C*m^2 ≤ N*s → a*r ≤ s) ∧
        0 < pinned T j g r ∧
        (1 - 1/(a:ℝ))*((N:ℝ)/2)*Real.log ((N:ℝ)*s) ≤ Real.log (pinned T j g r) := by
  obtain ⟨C,c,run⟩ := lower_fine_count.{u} a ha
  refine ⟨C,c,?_⟩
  intro V _ T _ N m s ht order hm pos hs lim big
  obtain ⟨r,j,g,fixed,price,nonempty,mass⟩ := run T ht order hm pos hs lim big
  have card := fine_pinned_le T j g r
  exact ⟨r,j,g,fixed,price,nonempty.trans_le card,
    mass.trans (Real.log_le_log (by positivity) (by exact_mod_cast card))⟩

#print axioms lower_count

end Cut.Count
