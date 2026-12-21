import Cut.SliceBatch

/-!
Insert separating vertices one at a time. Even if previous
closures have already inserted some of them, the same budget
remains sufficient.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh Piles
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {w x : V} {A H : Finset V}
    {χ : V → Bool} {S : ℤ} {f : V → Slot} {k : ℕ}

theorem Placed.include_set (p : Placed S R w x A χ false H f)
    (a : Large S) (old : Closed R H) (bud : Budget R H k)
    (D : Finset V) (few : 2*((k : ℤ) + D.card) ≤ 10000000*mu S) :
    ∃ F h, H ⊆ F ∧ D ⊆ F ∧ Set.EqOn h f (H : Set V) ∧
      Placed S R w x A χ false F h ∧ Closed R F ∧ Budget R F (k+D.card) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨H,f,Subset.rfl,empty_subset _,fun _ _ => rfl,p,old,bud⟩
  | @insert v D fresh ih =>
    rw [card_insert_of_notMem fresh] at few ⊢
    obtain ⟨J,g,sub,seen,keep,r,closed,b⟩ := ih (by omega)
    have size := b.size
    by_cases inJ : v ∈ J
    · refine ⟨J,g,sub,insert_subset inJ seen,keep,r,closed,?_⟩
      unfold Budget at *
      omega
    obtain ⟨l,prev,z,clean⟩ := r.toClean.one a (by omega) inJ
      ((closed v inJ).trans (by decide)) (main R χ v)
    have q := r.keep (subset_insert v J) prev clean (by
      intro i hi no
      have e := (mem_insert.mp hi).resolve_right no
      exact .inl (e.symm ▸ z))
    obtain ⟨F,steps,done⟩ := close_batch closed (subset_insert v J) (card_insert_le v J)
    have cost := steps.budget (b.enlarge (subset_insert v J) (card_insert_le v J))
    have top := cost.size
    obtain ⟨h,prior,s⟩ := q.close steps a (by decide) (by omega)
    rw [add_assoc] at cost
    refine ⟨F,h,(sub.trans (subset_insert v J)).trans steps.sub,
      (insert_subset_insert v seen).trans steps.sub,?_,s,done,cost⟩
    intro i hi
    have m := sub hi
    exact (prior (mem_insert_of_mem m)).trans ((prev m).trans (keep hi))

end Cut.Slice
