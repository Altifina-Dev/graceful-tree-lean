import Cut.PickMenuPair

/-!
Testing a set of events that inspect disjoint menus.
-/

namespace Cut.Pick

open Finset
noncomputable section

variable {I A J : Type*} [DecidableEq I] [Fintype I] (p : I → Law A)

theorem menus_prod (s : Finset J) (t : J → Finset I) (f : J → (I → A) → ℝ)
    (hf : ∀ j ∈ s, Depends p (t j) (f j))
    (d : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (t j) (t k)) :
    (menus p).avg (fun y => ∏ j ∈ s, f j y) = ∏ j ∈ s, (menus p).avg (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have deps : ∀ k ∈ s, Depends p (t k) (f k) :=
      fun k hk => hf k (mem_insert_of_mem hk)
    have h : Depends p (s.biUnion t) (fun y => ∏ k ∈ s, f k y) := by
      intro x hx y hy e
      refine prod_congr rfl fun k hk => deps k hk x hx y hy ?_
      exact fun i hi => e i (mem_biUnion.mpr ⟨k,hk,hi⟩)
    have sep : Disjoint (t j) (s.biUnion t) := by
      refine disjoint_left.mpr fun i hi hm => ?_
      obtain ⟨k,hk,hik⟩ := mem_biUnion.mp hm
      exact disjoint_left.mp (d j (mem_insert_self _ _) k (mem_insert_of_mem hk)
        (by rintro rfl; contradiction)) hi hik
    simp only [prod_insert hj]
    rw [menus_mul p (hf j (mem_insert_self _ _)) h sep]
    rw [ih deps (fun k hk l hl => d k (mem_insert_of_mem hk) l (mem_insert_of_mem hl))]

#print axioms menus_prod

end
end Cut.Pick
