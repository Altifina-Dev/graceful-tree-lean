import Cut.JoinStemTraceChains

/-!
Account for the two planted vertices and the exceptional payment
separately from their two extensions.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

variable (a : Ticket)

def plantedCost (I : Initial L p K J B E h g N) (e : Exception) :=
  ((tips (b₀ I.d I.l) e).map (a.node true)).sum +
    a.sumAt true (asEdge (b₀ I.d I.l) e).payment

noncomputable def extraCost (i : Fin m) :=
  a.edges (d.auxSteps i) +
    a.vertices ((d.auxSteps i).map Prod.fst ++ [d.finish true (extra (i,true))])

theorem extra_effort {i : Fin m} (hi : i ∈ I.extras) :
    d.extraCost a i ≤ d.supplement a i + plantedCost a I (I.ex i) := by
  have hc (b) : alternate (I.exColor i) (d.runLength true (extra (i,b))) ≠ true := by
    have hh : alternate (I.exColor i) (d.runLength true (extra (i,b))+1) = true :=
      alternate_eq (by simpa only [Nat.zero_add] using (extend_spec h 0 (I.exColor i) true).2)
    exact fun e => alternate_next _ _ (e.trans hh.symm)
  have he (b) := d.extension_cost a (extra_target hi b) (hc b)
  have h := d.extra_route hi false
  have hr := a.rev (walk_vertices (d.special_legal hi).start (d.finish_fits (extra_target hi false))
    h.walk h.legal) h.cross
  dsimp only at hr
  have eq : d.extraCost a i = a.trace (d.auxSteps i) + a.vertex (d.finish true (extra (i,false))) := by
    rw [extraCost,d.aux_vertices hi,Ticket.trace_split]
    simp only [Ticket.vertices,map_cons,sum_cons]
    omega
  rw [eq,auxSteps,Ticket.trace_append,Ticket.trace_append]
  have one : a.trace [(I.special i false,I.special i true)] + a.vertex (I.special i false) =
      plantedCost a I (I.ex i) := by
    simp only [Ticket.trace,map_cons,map_nil,sum_cons,sum_nil,Ticket.charge,Ticket.edge,
      I.special_paid hi,plantedCost,tips]
    simp [special,Ticket.vertex,exRank]
    omega
  unfold supplement
  have := he false
  have := he true
  omega

theorem planted_total (I : Initial L p K J B E h g N) :
    (I.extras.map (fun i => plantedCost a I (I.ex i))).sum =
      (if a.side && !a.bill then (I.es.flatMap (tips (b₀ I.d I.l))).count a.index else 0) +
      (if a.side && a.bill then (range I.d).count a.index else 0) := by
  have eq := (I.extras_perm.map (plantedCost a I)).sum_eq
  rw [map_map] at eq
  refine eq.trans ?_
  unfold plantedCost
  cases hs : a.side <;> cases hb : a.bill
  · simp [Ticket.node,Ticket.sumAt,Ticket.atRank,hb,hs,tips]
  · simp [Ticket.node,Ticket.sumAt,Ticket.atRank,hb,hs,tips]
  · have c := a.count (I.es.flatMap (tips (b₀ I.d I.l)))
    rw [hs,map_flatMap,flatMap_def,sum_flatten,map_map] at c
    unfold Ticket.node
    simpa [Ticket.sumAt,hb] using c
  · obtain ⟨_,pl⟩ := I.inner.exceptions
    have c := (pl.pays.map (a.atRank a.side)).sum_eq
    rw [a.count (range I.d),hs,map_map,map_map] at c
    simpa [Ticket.sumAt,Ticket.node,hb,tips,Function.comp_def] using c

#print axioms extra_effort
#print axioms planted_total

end Cut.Join.Grid.Initial.Placement
