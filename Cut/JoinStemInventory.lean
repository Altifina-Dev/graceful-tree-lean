import Cut.JoinStemTraceTotal

/-!
The actual positions and payments occur in the reserved lists
with no larger multiplicities.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

theorem positions (s : Bool) :
    ((d.used s).x ++ (d.used s).y).Subperm (d.book s false) := by
  apply subperm_iff_count.mpr
  intro i
  have hh := d.trace_bound ⟨s,false,i⟩
  apply le_trans _ hh
  apply le_trans _ (Nat.le_add_left _ _)
  simp only [used,count_append]
  generalize d.points = vs
  induction vs with
  | nil => simp [Ticket.vertices]
  | cons v vs ih =>
    obtain ⟨t,c,x⟩ := v
    unfold Ticket.vertices at *
    cases s <;> cases t <;> cases c <;>
      simp [Ticket.vertex,Ticket.node,Ticket.atRank,count_cons] at ih ⊢ <;> omega

theorem payments (s : Bool) :
    ((d.used s).edges.map Opening.Edge.payment).Subperm (d.book s true) := by
  apply subperm_iff_count.mpr
  intro i
  have hh := d.trace_bound ⟨s,true,i⟩
  apply le_trans _ hh
  apply le_trans _ (Nat.le_add_right _ _)
  simp only [used]
  generalize d.steps = es
  induction es with
  | nil => simp [Ticket.edges]
  | cons e es ih =>
    unfold Ticket.edges at *
    cases s <;> cases he : e.1.side <;>
      simp [Ticket.edge,Ticket.sumAt,Ticket.atRank,count_cons,he] at ih ⊢ <;> omega

#print axioms positions
#print axioms payments

end Cut.Join.Grid.Initial.Placement
