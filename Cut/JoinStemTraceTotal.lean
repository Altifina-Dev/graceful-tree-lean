import Cut.JoinStemTraceBase

/-!
Sum the contributions using the permutation of the chains. This
compares actual lists with the reserved lists, with multiplicity.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

variable (a : Ticket)

theorem totals :
    a.edges d.steps + a.vertices d.points =
      a.vertices ((names m).map I.principal) + (I.short.map (d.insideCost a)).sum +
      ((range I.n).map (fun j => a.trace (d.twigSteps j false) + a.trace (d.twigSteps j true))).sum +
      (I.extras.map (d.extraCost a)).sum := by
  have fm {α β : Type} (xs : List α) (f : α → List β) (g : β → ℕ) :
      ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
    rw [map_flatMap,flatMap_def,sum_flatten,map_map]
    rfl
  unfold insideCost extraCost
  simp only [steps,points,Ticket.trace_split,Ticket.edges,Ticket.vertices,names,map_append,
    sum_append,map_cons,sum_cons,map_map,fm,sum_map_add,Function.comp_def]
  omega

private theorem cmp {α : Type} {xs : List α} {f g : α → ℕ}
    (h : ∀ i ∈ xs, f i ≤ g i) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    obtain ⟨hi,h⟩ := forall_mem_cons.mp h
    rw [map_cons,map_cons,sum_cons,sum_cons]
    exact Nat.add_le_add hi (ih h)

theorem all_chains :
    (I.short.map (d.insideCost a)).sum +
      ((range I.n).map (fun j => a.trace (d.twigSteps j false) + a.trace (d.twigSteps j true))).sum ≤
      ∑ i, d.portion a i + ∑ i, reservedCost a I i := by
  let f := fun i => d.portion a i + reservedCost a I i
  have he := (I.selected.split.map f).sum_eq
  rw [map_append,sum_append,map_map,← List.sum_toFinset f (nodup_finRange m)] at he
  have full : (finRange m).toFinset = Finset.univ := by ext; simp
  rw [full] at he
  rw [← Finset.sum_add_distrib,← he]
  exact Nat.add_le_add (cmp (fun _ => d.effort a))
    (cmp (fun _ hj => d.long_effort a (mem_range.mp hj)))

theorem all_extras :
    (I.extras.map (d.extraCost a)).sum ≤ ∑ i, d.supplement a i +
      (I.extras.map (fun i => plantedCost a I (I.ex i))).sum := by
  refine (cmp (fun _ hi => d.extra_effort a hi)).trans ?_
  rw [sum_map_add,← List.sum_toFinset (d.supplement a) I.extras_nodup]
  exact Nat.add_le_add_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)) _

theorem trace_bound :
    a.edges d.steps + a.vertices d.points ≤ (d.book a.side a.bill).count a.index := by
  rw [d.totals,← d.book_total]
  have := d.all_chains a
  have := d.all_extras a
  have := d.gross a
  omega

#print axioms trace_bound

end Cut.Join.Grid.Initial.Placement
