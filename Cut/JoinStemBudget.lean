import Cut.JoinStemFees

/-!
Budget each leg across its windows and its anchor, and each later
run across its bands and its possible final mark.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

variable (a : Ticket)

noncomputable def early (z : Leg m) :=
  a.allowance false (I.firstRuns Q) (I.firstPath W Q) d.u z +
  a.allowance false (I.anchors Q) (I.anchorRun W d.u) d.v z

noncomputable def markCost (s : Bool) (y : Task m) :=
  a.node s (d.endRank s y) + a.sumAt s (d.endRank s y + I.lastPos W d.v s (d.r s) y)

noncomputable def late (y : Task m) :=
  let s := a.side
  a.allowance s (I.nextSet Q s) (I.nextPath W d.v s) (d.r s) y +
    if y ∈ I.targets Q s then d.markCost a s y else 0

noncomputable def bundle (z : Leg m) := d.early a z + d.late a (incidence z)

noncomputable def portion (i : Fin m) :=
  d.bundle a (i,false) + d.bundle a (i,true) + d.late a (remainder i)

noncomputable def supplement (i : Fin m) :=
  d.late a (extra (i,false)) + d.late a (extra (i,true))

noncomputable def lastEntries (s b : Bool) :=
  (I.predecessors W Q d.v s (d.r s)).map
    (fun t => I.markAt W Q d.v s (d.r s) t + if b then t else 0)

noncomputable def trunk (s b : Bool) :=
  Run.updated (I.nextSet Q s) (I.nextPath W d.v s) (I.previous W Q d.u d.v s) (d.r s) b

noncomputable def book (s b : Bool) :=
  d.trunk s b ++ d.lastEntries s b ++ if s && b then range I.d else []

theorem mark_total : ∑ y ∈ I.targets Q a.side, d.markCost a a.side y =
    (d.lastEntries a.side a.bill).count a.index := by
  rw [← a.count,lastEntries,predecessors,map_map,map_map,Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro i _
  cases hb : a.bill <;> simp [markCost,Ticket.node,Ticket.sumAt,hb,endRank,lastRank]

theorem late_total : ∑ y, d.late a y =
    (Run.added (I.nextSet Q a.side) (I.nextPath W d.v a.side) (d.r a.side) a.bill).count a.index +
      (d.lastEntries a.side a.bill).count a.index := by
  simp only [late,Finset.sum_add_distrib,a.allowances,if_true,← Finset.sum_filter,← d.mark_total a]
  congr 2
  ext
  simp

theorem early_total : ∑ z, d.early a z =
    (if false = a.side then
      (Run.added (I.firstRuns Q) (I.firstPath W Q) d.u a.bill).count a.index +
      (Run.added (I.anchors Q) (I.anchorRun W d.u) d.v a.bill).count a.index
    else 0) := by
  simp only [early,Finset.sum_add_distrib,a.allowances]
  split <;> simp

theorem gross : ∑ i, d.portion a i + ∑ i, d.supplement a i ≤
    ∑ z, d.early a z + ∑ y, d.late a y := by
  have he := (show ∑ z, d.early a z =
      ∑ i, (d.early a (i,true)+d.early a (i,false)) by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool])
  have hl := (show ∑ y, d.late a y =
      ∑ i, (d.late a (0,i,true) + d.late a (remainder i) + d.late a (incidence (i,true)) +
        d.late a (incidence (i,false)) + d.late a (extra (i,true)) + d.late a (extra (i,false))) by
    rw [Fintype.sum_prod_type,show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide,
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib,remainder,incidence,extra]
    omega)
  rw [he,hl,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold portion bundle supplement
  omega

theorem late_cost {y : Task m} {s : Bool} (hy : y ∈ I.nextSet Q s) :
    a.fee s (I.nextPath W d.v s) (d.r s) y +
      (if y ∈ I.targets Q s then d.markCost a s y else 0) ≤ d.late a y := by
  by_cases hs : s = a.side
  · subst s
    simp [late,Ticket.allowance,hy]
  have eq := a.off s hs (I.nextSet Q s) (I.nextPath W d.v s) (d.r s) y
  rw [Ticket.allowance,if_pos hy] at eq
  simp [eq,markCost,Ticket.node,Ticket.sumAt,Ticket.atRank,hs]

#print axioms gross
#print axioms late_total

end Cut.Join.Grid.Initial.Placement
