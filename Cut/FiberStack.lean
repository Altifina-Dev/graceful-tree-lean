import Cut.FiberSupply

/-! No interactions occur between the exceptional residue classes.
Consequently all the local guarantees hold in one list of rows. -/

namespace Cut.Fibers
open Tiles

structure Stack (m : ℤ) (A : Finset ℤ) (f : ℤ → Style) (T : List Row) : Prop where
  distinct : Distinct T
  location : ∀ a ∈ T, a.Balanced ∧ ∀ j, |col j a| ≤ m ∧ ∃ s ∈ A, Fits s j (col j a)
  part : ∀ s ∈ A, ∃ U, Piece m s (f s) U ∧ U ⊆ T

variable {m : ℤ}

theorem stack (big : Large m) (A : Finset ℤ) (valid : ∀ s ∈ A, Slot s) (f : ℤ → Style) :
    ∃ T, Stack m A f T := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[],fun _ => by simp,by simp,by simp⟩
  | @insert s A outside ih =>
    have hs := valid s (Finset.mem_insert_self _ _)
    obtain ⟨T,ht⟩ := ih (fun t h => valid t (Finset.mem_insert_of_mem h))
    obtain ⟨U,hu⟩ := piece big hs (f s)
    refine ⟨U++T,?_,?_,?_⟩
    · intro j
      rw [List.map_append,List.nodup_append]
      refine ⟨hu.distinct j,ht.distinct j,?_⟩
      intro x hx y hx' eqxy
      subst y
      obtain ⟨a,ha,ea⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,eb⟩ := List.mem_map.mp hx'
      obtain ⟨t,tm,h⟩ := ((ht.location b hb).2 j).2
      have u := ((hu.location a ha).2 j).2
      rw [ea] at u
      rw [eb] at h
      have eq := unique_slot hs (valid t (Finset.mem_insert_of_mem tm)) u h
      exact outside (eq.symm ▸ tm)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨hb,w⟩ := hu.location a ha
        exact ⟨hb,fun j => ⟨(w j).1,s,Finset.mem_insert_self _ _,(w j).2⟩⟩
      · obtain ⟨hb,w⟩ := ht.location a ha
        refine ⟨hb,fun j => ?_⟩
        obtain ⟨l,u,v,z⟩ := w j
        exact ⟨l,u,Finset.mem_insert_of_mem v,z⟩
    · intro t h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨U,hu,fun _ ha => List.mem_append_left _ ha⟩
      · obtain ⟨V,hv,a⟩ := ht.part t h
        exact ⟨V,hv,fun _ ha => List.mem_append_right _ (a ha)⟩

structure Supply (m : ℤ) (T : List Row) : Prop where
  distinct : Distinct T
  location : ∀ a ∈ T, a.Balanced ∧ ∀ c, |col c a| ≤ m ∧ ¬ Clear (col c a)
  full : ∀ c x, |x| ≤ m-3434*R → ¬ Clear x → x ∈ T.map (col c)
  use : ∀ s p, Slot s → Assigned s p → Useful m s p T

theorem supply (big : Large m) : ∃ T, Supply m T := by
  classical
  let A := (Finset.Ico 0 R).filter (fun s => ¬Clear s)
  have iffA (s : ℤ) : s ∈ A ↔ Slot s ∧ ¬Clear s := by
    rw [Finset.mem_filter,Finset.mem_Ico]
    rfl
  obtain ⟨f,hf⟩ := plan
  obtain ⟨T,g⟩ := stack big A (fun s h => ((iffA s).mp h).1) f
  refine ⟨T,g.distinct,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,h⟩ := g.location a ha
    refine ⟨b,fun c => ?_⟩
    obtain ⟨l,s,hs,w⟩ := h c
    exact ⟨l,fun h => ((iffA s).mp hs).2 ((clear_slot w).mp h)⟩
  · intro c x hx notClear
    obtain ⟨s,hs,h⟩ := any_slot c x
    obtain ⟨U,p,sub⟩ := g.part s ((iffA s).mpr ⟨hs,fun cs => notClear ((clear_slot h).mpr cs)⟩)
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (p.full _ _ h hx)
    exact List.mem_map.mpr ⟨v, sub hv,e⟩
  · intro s p hs a x v side good hx fit near
    obtain ⟨U,q,sub⟩ := g.part s ((iffA s).mpr ⟨hs,taken a⟩)
    rw [hf s p a] at q
    obtain ⟨row,hrow,e,sm⟩ := q.useful x v side good hx fit near
    exact ⟨row,sub hrow,e,sm⟩

end Cut.Fibers

#print axioms Cut.Fibers.supply
