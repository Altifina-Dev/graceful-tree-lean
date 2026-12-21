import Cut.JoinStemTraceRuns

/-!
Each chain contributes either one short path or two distinct stems.
For the cut chain only one of its stems belongs to each opening.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

variable (a : Ticket)

def reservedCost (I : Initial L p K J B E h g N) (i : Fin m) :=
  if i = I.cut then 0 else
    a.sumAt (I.side (I.kid i))
      (I.rank (I.side (I.kid i)) (I.kid i) + I.rank (I.side (I.kid i)) (I.parent (I.kid i)))

noncomputable def insideCost (i : Fin m) :=
  a.edges (d.directed i) + a.vertices ((d.directed i).map Prod.fst).tail

theorem distribute {i : Fin m} (hi : i ∈ I.short) :
    d.insideCost a i + a.vertex (I.principal (I.kid i)) = a.trace (d.chain i) := by
  have hn := short_ne hi
  have hm := (d.directed_spec hi).2
  have hh := a.interior (d.directed_vertices hi) (hm ▸ L.pos i)
  change d.insideCost a i + _ = _ at hh
  have eq := (I.roots.edge i hn).1
  obtain ⟨h,h'⟩ | ⟨h,h'⟩ :
      (I.kid i = some i ∧ I.parent (I.kid i) = p i) ∨
      (I.kid i = p i ∧ I.parent (I.kid i) = some i) := orientation I.roots i hn
  · have hc := (d.chain_spec hi).1
    have hr := a.rev (walk_vertices (d.principal_fits _) (d.principal_fits _) hc.walk hc.legal)
      hc.cross
    rw [directed,if_pos h] at hh
    rw [h',h] at hr
    rw [h]
    omega
  · rw [directed,if_neg (h ▸ eq.symm)] at hh
    rw [h]
    exact hh

theorem effort {i : Fin m} (hi : i ∈ I.short) :
    d.insideCost a i ≤ d.portion a i + reservedCost a I i := by
  have hn := short_ne hi
  have eq := d.distribute a hi
  have lo := L.pos i
  simp only [chain] at eq
  split at eq
  · have hc : (I.principal (I.parent (I.kid i))).color ≠ (I.principal (I.kid i)).color := by
      have := kid_parity hn
      rename_i h
      rw [h] at this
      change I.color (I.parent (I.kid i)) ≠ I.color (I.kid i)
      rw [← this]
      exact alternate_next _ 0
    simp only [Ticket.trace,map_cons,map_nil,sum_cons,sum_nil,Nat.add_zero,Ticket.charge,
      a.cross_edge hc] at eq
    rw [reservedCost,if_neg hn]
    simp only [principal,I.roots.same] at eq ⊢
    rw [Nat.add_comm (I.rank _ (I.kid i))]
    omega
  split at eq
  · rename_i h
    have := d.short_cost a ⟨hn,h.1⟩ (by omega) h.2
    unfold portion bundle
    omega
  rename_i h₁ h₂
  let s := I.side (I.kid i)
  have hy : remainder i ∈ I.nextSet Q s := by
    refine I.mem_remainder.mpr ⟨I.selected.small_chain _ hi,rfl,?_⟩
    split
    · omega
    · rename_i h3
      exact Nat.lt_of_not_ge (fun e => h₂ ⟨Bool.not_eq_true _ |>.mp h3,e⟩)
  have hz (b) : s = false → (i,b) ∈ I.anchors Q := by
    intro hs
    exact I.remainder_anchor (hs ▸ hy) _
  have fit : (I.startVertex W d.v s (i,true)).fits I.u :=
    d.fits ((d.anchors.start (I.remainder_port hy true) (hz true)).2.trans_le (I.boundary_room s)) _
  have hc := d.approach_route (I.remainder_port hy true) (hz true)
  have hr := a.rev (walk_vertices (d.principal_fits _) fit hc.walk hc.legal) hc.cross
  simp only [port,startNode,if_neg hn,if_true] at hr
  rw [Ticket.trace_append,Ticket.trace_append] at eq
  have := d.middle_cost a hy
  have := d.approach_cost a (hz false)
  have := d.approach_cost a (hz true)
  unfold portion bundle
  dsimp only [s] at *
  omega

theorem stem_cost {s : Bool} {z : Leg m} (hz : incidence z ∈ I.nextSet Q s) :
    a.trace (d.stem s z) ≤ if s = a.side then d.bundle a z else 0 := by
  have hf : alternate (I.midColor W s z) (d.runLength s (incidence z)) ≠ s := by
    have hc : alternate (I.midColor W s z) (d.runLength s (incidence z)+1) = s := by
      rw [midColor,alternate_add,← Nat.add_assoc]
      exact alternate_eq (extend_spec h (I.depth W s z.1) (I.color (I.port s z)) s).2
    exact fun e => alternate_next _ _ (e.trans hc.symm)
  rw [stem,Ticket.trace_append]
  split
  · have hb : s = false → z ∈ I.anchors Q := by
      rintro rfl
      exact I.long_anchor hz d.parameters.long
    exact Nat.add_le_add (d.approach_cost a hb)
      (d.extension_cost a (I.mem_target.mpr ⟨hz,show (1 : Fin 3) ≠ 0 by decide⟩) hf)
  · rename_i he
    have approach : a.trace (d.approach s z) = 0 := by
      unfold approach
      split
      · simp [Ticket.trace]
      · rename_i hs
        rw [Bool.not_eq_true _ |>.mp hs] at he
        simp [a.trace_sequence,Ticket.through,Ticket.sumAt,Ticket.node,Ticket.atRank,he]
    rw [approach,extension,Ticket.trace_append,a.trace_sequence]
    simp [Ticket.trace,Ticket.charge,Ticket.edge,Ticket.vertex,pathVertex,finish,Ticket.through,
      Ticket.sumAt,Ticket.node,Ticket.atRank,he]

theorem long_effort {j : ℕ} (hj : j < I.n) :
    a.trace (d.twigSteps j false) + a.trace (d.twigSteps j true) ≤
      d.portion a (I.name j) + reservedCost a I (I.name j) := by
  apply le_trans (Nat.add_le_add (d.stem_cost a (I.mem_target.mp (end_target hj false)).1)
    (d.stem_cost a (I.mem_target.mp (end_target hj true)).1))
  simp only [endpoint,attached,Bool.false_eq_true,if_false,if_true,portion,assignedLeg]
  by_cases hn : I.name j = I.cut
  · have ne := I.selected.separated
    rw [hn]
    simp only [if_true]
    split_ifs <;> first | omega | grind
  have ne := (I.roots.edge _ hn).1
  have hh : I.kid (I.name j) = some (I.name j) ∨ I.kid (I.name j) = p (I.name j) :=
    (orientation I.roots _ hn).imp And.left And.left
  rcases hh with hh | hh <;> simp only [if_neg hn,hh,ne,ne.symm,decide_true,decide_false]
  all_goals split_ifs <;> omega

#print axioms effort
#print axioms long_effort

end Cut.Join.Grid.Initial.Placement
