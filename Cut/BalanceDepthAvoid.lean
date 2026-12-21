import Cut.BalanceDepthBase

/-!
Repairing one equality only requires a new value at one variable.
For every equation with a nonzero coefficient at that variable there
is at most one forbidden value. All the other equations are unchanged.
-/

namespace Cut.BalanceDepth
open Finset Function

variable {V K : Type*} [DecidableEq V]

private theorem avoid_one (s : Finset K) (z : Finset ℤ) (g : K → ℤ → ℤ)
    (inj : ∀ i ∈ s, Injective (g i)) (small : s.card < z.card) :
    ∃ a ∈ z, ∀ i ∈ s, g i a ≠ 0 := by
  classical
  let root (i : K) := if h : ∃ a, g i a = 0 then h.choose else 0
  obtain ⟨a,ha,miss⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_image_le (s := s) (f := root)) small)
  refine ⟨a,ha,fun i hi bad => miss (mem_image.mpr ⟨i,hi,inj i hi ?_⟩)⟩
  have ex : ∃ a, g i a = 0 := ⟨a,bad⟩
  rw [bad,show root i = ex.choose by simp [root,ex]]
  exact ex.choose_spec

theorem avoid (s : Finset K) (z : V → Finset ℤ) (g : K → (V → ℤ) → ℤ)
    (d : K → V → ℤ)
    (linear : ∀ i t x a, g i (update t x a) = g i t + d i x * (a-t x))
    (small : ∀ x, (s.filter (fun i => d i x ≠ 0)).card < (z x).card) :
    ∃ t, (∀ x, t x ∈ z x) ∧ ∀ i ∈ s, g i t = 0 → ∀ x, d i x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have ex (x : V) : (z x).Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (small x))
    exact ⟨fun x => (ex x).choose,fun x => (ex x).choose_spec,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨t,mem,good⟩ := ih (fun x => lt_of_le_of_lt
      (card_le_card (filter_subset_filter _ (subset_insert j s))) (small x))
    by_cases ok : g j t = 0 → ∀ x, d j x = 0
    · exact ⟨t,mem,by simpa only [forall_mem_insert] using And.intro ok good⟩
    push_neg at ok
    obtain ⟨_,x,hx⟩ := ok
    let s' := (insert j s).filter (fun i => d i x ≠ 0)
    have inj (i : K) (hi : i ∈ s') : Injective (fun a => g i (update t x a)) := by
      intro a b h
      dsimp only at h
      rw [linear,linear,add_right_inj] at h
      exact sub_left_inj.mp (mul_left_cancel₀ (mem_filter.mp hi).2 h)
    obtain ⟨a,ha,h⟩ := avoid_one s' (z x) _ inj (small x)
    refine ⟨update t x a,?_,?_⟩
    · intro y
      by_cases e : y = x
      · subst y
        simpa using ha
      · rw [update_of_ne e]
        exact mem y
    intro i hi gi
    have e : d i x = 0 := by
      by_contra ne
      exact h i (mem_filter.mpr ⟨hi,ne⟩) gi
    rw [linear,e,zero_mul,add_zero] at gi
    rcases mem_insert.mp hi with rfl | m
    · exact (hx e).elim
    exact good i m gi

#print axioms avoid

end Cut.BalanceDepth
