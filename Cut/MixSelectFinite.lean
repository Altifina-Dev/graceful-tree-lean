import Cut.MixSelectCut

/-!
A uniform finite cutoff. After each possible list size D one
may ask for any larger threshold q D. Each unsuccessful trial
removes at least N/a from the tail. Thus the bound on the last
threshold is independent even of the site weights.
-/

namespace Cut.MixSelect
open Finset
open scoped Classical
noncomputable section

universe u

theorem finite_cutoff (a : ℕ) (q : ℕ → ℕ) (grow : ∀ D, D ≤ q D) :
    ∃ R : ℕ, ∀ {Z : Type u} (A : Finset Z) (w : Z → ℕ) (N : ℕ),
      0 < N → (∑ v ∈ A, w v) ≤ 2*N →
      ∃ D : ℕ, q D ≤ R ∧ a*(∑ v ∈ drop A w N D (q D), w v) < N := by
  suffices step : ∀ k D : ℕ, ∃ R : ℕ, ∀ {Z : Type u} (A : Finset Z) (w : Z → ℕ)
      (N : ℕ), a*(∑ v ∈ A with D*w v < N, w v) < k*N →
      ∃ d : ℕ, q d ≤ R ∧ a*(∑ v ∈ drop A w N d (q d), w v) < N by
    obtain ⟨R,h⟩ := step (2*a+1) 1
    refine ⟨R,fun A w N pos bound => h A w N ?_⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left a
      ((sum_le_sum_of_subset (filter_subset _ _)).trans bound)) (by
        rw [show (2*a+1)*N = a*(2*N)+N by ring]
        omega)
  intro k
  induction k with
  | zero =>
    intro D
    refine ⟨0,fun A w N h => ?_⟩
    rw [zero_mul] at h
    omega
  | succ k ih =>
    intro D
    obtain ⟨R,h⟩ := ih (q D)
    refine ⟨max (q D) R,fun A w N bound => ?_⟩
    by_cases small : a*(∑ v ∈ drop A w N D (q D), w v) < N
    · exact ⟨D,le_max_left _ _,small⟩
    let B := A.filter (fun v => D*w v < N)
    let C := A.filter (fun v => q D*w v < N)
    have dis : Disjoint (drop A w N D (q D)) C := by
      exact disjoint_left.mpr fun _ m n => (mem_filter.mp n).2.not_ge (mem_filter.mp m).2
    have sub : drop A w N D (q D) ∪ C ⊆ B := by
      refine union_subset (filter_subset _ _) ?_
      intro v m
      exact mem_filter.mpr ⟨(mem_filter.mp m).1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (grow D)) (mem_filter.mp m).2⟩
    have spent := (Nat.mul_le_mul_left a (sum_le_sum_of_subset (f := w) sub)).trans_lt bound
    rw [sum_union dis,Nat.mul_add,Nat.succ_mul] at spent
    obtain ⟨d,r,t⟩ := h A w N (by change a*(∑ v ∈ C, w v) < k*N; omega)
    exact ⟨d,r.trans (le_max_right _ _),t⟩

#print axioms finite_cutoff

end
end Cut.MixSelect
