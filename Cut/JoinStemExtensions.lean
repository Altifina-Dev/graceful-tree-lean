import Cut.JoinStemChains

/-!
Each run to a mark ends with the prescribed color and has its own key.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

variable {s : Bool} {y z : Task m}

theorem end_bounds (hy : y ∈ I.targets Q s) :
    I.u.origin s ≤ d.endRank s y ∧ d.endRank s y < I.finalRank s :=
  ((d.bands s).marks d.parameters).window _ (I.target_mem hy d.v (d.r s) W)

theorem finish_fits (hy : y ∈ I.targets Q s) : (d.finish s y).fits I.u := by
  simp only [finish,Vertex.fits,if_true]
  exact (d.end_bounds hy).2.trans_le (I.old_space d.parameters s).2.1

theorem finish_label (hy : y ∈ I.targets Q s) :
    (d.finish s y).label I.u = I.u.mark s (d.key s y) := by
  simp only [finish,Vertex.label,if_true]
  exact (I.u.rank s (d.end_bounds hy).1).symm

theorem key_inj (hy : y ∈ I.targets Q s) (hz : z ∈ I.targets Q s)
    (he : d.key s y = d.key s z) : y = z := by
  change d.endRank s y - I.u.origin s = d.endRank s z - I.u.origin s at he
  have eq : d.endRank s y = d.endRank s z := by
    have := (d.end_bounds hy).1
    have := (d.end_bounds hz).1
    omega
  have hn : ((I.predecessors W Q d.v s (d.r s)).map (I.markAt W Q d.v s (d.r s))).Nodup := by
    apply List.Pairwise.imp _ ((d.bands s).marks d.parameters).vertices
    intro a b hab
    unfold separated at hab
    have := d.parameters.gap
    omega
  apply (d.bands s).last_unique d.parameters hy hz
  exact List.inj_on_of_nodup_map hn (I.target_mem hy _ _ _) (I.target_mem hz _ _ _) eq

theorem extension_route (hy : y ∈ I.targets Q s)
    (ha : (I.nextPath W d.v s y).a < I.lastBand s) {c : Bool}
    (hc : alternate c (d.runLength s y + 1) = s) :
    Route I.u ⟨s,c,(I.nextPath W d.v s y).a⟩ (d.finish s y) (d.extension s c y) := by
  have hm := (I.mem_target.mp hy).1
  have hf (t) (ht : t ≤ d.runLength s y) :=
    d.fits (d.internal_bound hm ha ht) (alternate c t)
  have hh := sequence_route (s := s) (c := c) (r := d.runRanks s y)
    (n := d.runLength s y) (u := I.u) hf
  have hs : pathVertex s c (d.runRanks s y) 0 = ⟨s,c,(I.nextPath W d.v s y).a⟩ := by
    rw [pathVertex,runRanks,(d.bands s).placed.start _ hm]
    rfl
  rw [hs] at hh
  exact hh.append (Route.one (hf _ le_rfl) (d.finish_fits hy) rfl
    (show alternate c (d.runLength s y) ≠ s from
      fun e => alternate_next _ _ (e.trans hc.symm)))

theorem extension_length (s c : Bool) (y : Task m) :
    (d.extension s c y).length = d.runLength s y + 1 := by
  simp [extension,sequence_length]

theorem stem_route {z : Leg m} (hz : incidence z ∈ I.nextSet Q s) :
    Route I.u (I.principal (I.port s z)) (d.finish s (incidence z)) (d.stem s z) := by
  have hi : s = false → z ∈ I.anchors Q := by
    rintro rfl
    exact I.long_anchor hz d.parameters.long
  have h₁ := d.approach_route (I.long_port hz) hi
  have h₂ : (I.nextPath W d.v s (incidence z)).a < I.lastBand s :=
    (d.anchors.start (I.long_port hz) hi).2.trans_le (I.boundary_room s)
  apply h₁.append
  apply d.extension_route (I.mem_target.mpr ⟨hz,show (1 : Fin 3) ≠ 0 by decide⟩) h₂
  rw [midColor,alternate_add,← Nat.add_assoc]
  exact alternate_eq (extend_spec h (I.depth W s z.1) (I.color (I.port s z)) s).2

#print axioms stem_route
#print axioms key_inj

end Cut.Join.Grid.Initial.Placement
