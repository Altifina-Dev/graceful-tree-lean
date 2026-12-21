import Cut.JoinStemTraceAux

/-!
Restrict the reserved principal vertices and child sums to one
opening. A child sum may remain unused when its chain is subdivided.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

variable (a : Ticket)

def names (m : ℕ) : List (Principal m) := none :: (finRange m).map some

theorem names_all : (names m).Perm (Finset.univ : Finset (Principal m)).toList := by
  have hn : (names m).Nodup := by
    exact nodup_cons.mpr ⟨by simp, (nodup_finRange m).map (Option.some_injective _)⟩
  apply (perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr
  intro x
  cases x <;> simp [names]

theorem names_cost (I : Initial L p K J B E h g N) :
    a.vertices ((names m).map I.principal) =
      if a.bill then 0 else (I.reserved a.side false).count a.index := by
  rw [Ticket.vertices,map_map,((names_all.map _).sum_eq),Finset.sum_map_toList]
  split
  · rename_i h
    simp [Ticket.vertex,Ticket.node,h]
  · rename_i h
    rw [← a.count,reserved,if_neg (by decide : false ≠ true),map_map,Finset.sum_map_toList]
    simp only [nodes,half,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hs : I.side x = a.side <;>
      simp [Ticket.vertex,Ticket.node,h,Ticket.atRank,principal,hs]

include d in
theorem child_cost : ∑ i, reservedCost a I i =
    if a.bill then (I.reserved a.side true).count a.index else 0 := by
  let f (x : Principal m) :=
    a.sumAt (I.side x) (I.rank (I.side x) x + I.rank (I.side x) (I.parent x))
  have eq : ∑ i, reservedCost a I i = ∑ x ∈ descend I.parent Finset.univ, f x := by
    obtain ⟨img,inj⟩ := children_image I.roots I.selected.toDivision d.parameters.root
    rw [← img,Finset.sum_image inj,← Finset.sum_erase_add _ _ (Finset.mem_univ I.cut)]
    rw [show reservedCost a I I.cut = 0 by simp [reservedCost],add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [reservedCost,if_neg (Finset.mem_erase.mp hi).1]
    rfl
  rw [eq]
  split
  · rename_i h
    rw [← a.count,reserved,if_pos rfl,map_map,Finset.sum_map_toList]
    have eq : I.children a.side =
        (descend I.parent Finset.univ).filter (fun x => I.side x = a.side) := by
      ext
      simp [I.mem_children,descend,and_comm]
    rw [eq,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hs : I.side x = a.side <;>
      simp [Ticket.sumAt,h,f,Ticket.atRank,hs]
  · rename_i h
    simp [f,Ticket.sumAt,h]

include d in
theorem reserved_total :
    a.vertices ((names m).map I.principal) + ∑ i, reservedCost a I i =
      (I.reserved a.side a.bill).count a.index := by
  rw [names_cost,d.child_cost]
  cases a.bill <;> simp

theorem book_total :
    a.vertices ((names m).map I.principal) + ∑ i, reservedCost a I i +
      ∑ z, d.early a z + ∑ y, d.late a y +
      (I.extras.map (fun i => plantedCost a I (I.ex i))).sum =
    (d.book a.side a.bill).count a.index := by
  rw [d.reserved_total a,d.early_total,d.late_total,planted_total]
  unfold book trunk Run.updated previous afterAnchor afterEarly
  cases a.side <;> cases a.bill <;>
    simp only [Run.updated,count_append,Bool.false_eq_true,if_false,if_true,Bool.not_false,
      Bool.not_true,Bool.false_and,Bool.true_and,count_nil] <;> omega

#print axioms book_total

end Cut.Join.Grid.Initial.Placement
