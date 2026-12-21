import Cut.JoinStemBudget

/-!
Allocate every step before the last mark to its run.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

variable (a : Ticket)

theorem one_anchor {z : Leg m} (hz : z ∈ I.anchors Q) :
    a.allowance false (I.anchors Q) (I.anchorRun W d.u) d.v z =
      a.sumAt false ((I.anchorRun W d.u z).a + d.v (z,1)) + a.node false (d.v (z,1)) := by
  have h := a.unjoined (s := false) (f := I.anchorRun W d.u) d.v hz rfl
  rw [← h]
  change a.through false (fun t => d.v (z,t)) 1 = _
  rw [Ticket.through,Finset.sum_range_one,d.anchors.placed.start _ hz]

theorem approach_cost {z : Leg m} {s : Bool} (hz : s = false → z ∈ I.anchors Q) :
    a.trace (d.approach s z) ≤ d.early a z := by
  cases s
  · have mem := hz rfl
    simp only [approach,Bool.false_eq_true,if_false,a.trace_sequence,early,d.one_anchor a mem]
    by_cases hn : z.1 = I.cut
    · simp [depth,hn,beforeRanks,anchorRanks,Ticket.through,anchorRun]
    obtain ⟨ho,hl⟩ := (I.mem_anchors.mp mem).resolve_left (fun e => hn (congrArg Prod.fst e))
    have hj := (Run.mem_jobs.mp (I.last_job d.parameters ho hl)).1
    have le : ¬ L.len z.1 ≤ Q := Nat.not_le.mpr hl
    have un := a.unjoined (s := false) (f := I.firstPath W Q) d.u hj
      (by simp [firstPath,le])
    have eq (t) (ht : t ≤ I.steps W z.1) : d.beforeRanks z t = d.u (z,t) := by
      by_cases e : t = 0
      · subst t
        rw [d.anchors.early.positioned.start z hj]
        simp [firstPath,beforeRanks,hn,armRanks]
      · simp [beforeRanks,hn,armRanks,e,ht]
    have last : d.beforeRanks z (I.steps W z.1+1) = d.v (z,1) := by
      simp [beforeRanks,hn,armRanks]
    simp only [firstPath,if_neg le] at un
    have hh := a.through_congr (n := I.steps W z.1) false eq
    rw [depth,if_neg (by decide : false ≠ true),if_neg hn,Ticket.through,
      Finset.sum_range_succ,eq _ le_rfl,last]
    unfold Ticket.through at hh un
    rw [hh,un]
    simp [anchorRun,hn]
  · simp [approach,Ticket.trace]

theorem short_cost {i : Fin m} (ho : I.outerEdge i) (lo : 2 ≤ L.len i) (le : L.len i ≤ Q) :
    a.trace (sequence false (I.color (I.parent (I.kid i))) (I.shortRanks d.u i) (L.len i)) ≤
      d.early a (i,false) + a.vertex (I.principal (I.kid i)) := by
  let z : Leg m := (i,false)
  have hz : z ∈ I.firstRuns Q := I.mem_first.mpr ⟨ho,lo,Or.inl rfl⟩
  have join : (I.firstPath W Q z).joined = true := by simp [z,firstPath,le]
  have last : d.u (z,L.len i) = I.rank false (I.kid i) := by
    have := d.anchors.early.positioned.finish z hz join
    simpa [firstPath,z,le,Nat.sub_add_cancel (L.pos i)] using this
  have eq (t) (ht : t ≤ L.len i) : I.shortRanks d.u i t = d.u (z,t) := by
    rw [shortRanks]
    split
    · subst t
      rw [d.anchors.early.positioned.start z hz]
      rfl
    split
    · rfl
    · rw [show t = L.len i by omega,last]
  have h := a.joined (s := false) d.u hz join
  have len : (I.firstPath W Q z).n+1 = L.len i := by
    simp [firstPath,z,le,Nat.sub_add_cancel (L.pos i)]
  rw [len,last] at h
  rw [a.trace_sequence,a.through_congr false eq,h,Ticket.vertex,principal,early]
  simp only [ho.2]
  exact Nat.add_le_add_right (Nat.le_add_right _ _) _

theorem middle_cost {s : Bool} {i : Fin m} (hy : remainder i ∈ I.nextSet Q s) :
    a.trace (d.middle s i) ≤ d.late a (remainder i) + a.vertex (I.startVertex W d.v s (i,true)) := by
  let f := I.nextPath W d.v s
  have join : (f (remainder i)).joined = true := rfl
  have h := a.joined (s := s) (d.r s) hy join
  rw [Ticket.allowance,if_pos hy,(d.bands s).placed.finish _ hy join] at h
  rw [middle,a.trace_sequence]
  refine le_trans (le_of_eq h) (Nat.add_le_add_right ?_ _)
  exact (Nat.le_add_right _ _).trans (d.late_cost a hy)

theorem extension_cost {y : Task m} {s c : Bool} (hy : y ∈ I.targets Q s)
    (hc : alternate c (d.runLength s y) ≠ s) :
    a.trace (d.extension s c y) ≤ d.late a y := by
  have h := d.late_cost a (I.mem_target.mp hy).1
  rw [if_pos hy,Ticket.fee,if_neg (show (I.nextPath W d.v s y).joined ≠ true by
    rw [(I.target_height hy d.v W).1]; decide),Nat.add_zero] at h
  rw [extension,Ticket.trace_append,a.trace_sequence]
  apply le_trans _ h
  apply Nat.add_le_add_left
  simp only [Ticket.trace,map_cons,map_nil,sum_cons,sum_nil,Nat.add_zero,Ticket.charge,
    a.cross_edge (show (pathVertex s c (d.runRanks s y) (d.runLength s y)).color ≠
      (d.finish s y).color from hc)]
  rw [Nat.add_comm,markCost]
  simp only [pathVertex,finish]
  rw [Nat.add_comm (d.runRanks s y _)]
  exact le_rfl

#print axioms approach_cost
#print axioms middle_cost
#print axioms extension_cost

end Cut.Join.Grid.Initial.Placement
