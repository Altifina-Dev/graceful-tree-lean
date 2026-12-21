import Cut.JoinStemExtensions

/-!
Orient both incidences at their assigned principal vertices. The
separating chain uses the root in each of the two openings.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

theorem port_assigned {i : Fin m} {x : Principal m} (hx : x = some i ∨ x = p i) :
    I.port (I.side x) (I.assignedLeg i x) = x := by
  by_cases hn : i = I.cut
  · subst i
    rcases hx with rfl | rfl <;> simp [port,rootAt,assignedLeg,I.selected.separated]
  · have eq : x = I.kid i ∨ x = I.parent (I.kid i) := by
      unfold kid
      rcases orientation I.roots i hn with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h',h]
      · exact hx
      · exact hx.symm
    rcases eq with rfl | rfl
    · simp [port,assignedLeg,hn,startNode]
    · simp [port,assignedLeg,hn,startNode,(I.kid_info hn).1]

theorem endpoint_eq (j : ℕ) (b : Bool) :
    I.port (I.side (I.endpoint j b)) (I.assignedLeg (I.name j) (I.endpoint j b)) =
      I.endpoint j b := by
  apply port_assigned
  cases b <;> simp [endpoint,attached]

theorem assigned_mem {i : Fin m} {x : Principal m} (hx : x = some i ∨ x = p i)
    (hl : K*h ≤ L.len i) :
    incidence (I.assignedLeg i x) ∈ I.nextSet Q (I.side x) := by
  refine I.mem_incidence.mpr ⟨hl,?_⟩
  by_cases hn : i = I.cut
  · simp [assignedLeg,hn]
  · obtain ⟨a,b⟩ := I.selected.others i hn hl
    rcases hx with rfl | rfl <;> simp [assignedLeg,hn,a,b]

theorem end_target {j : ℕ} (hj : j < I.n) (b : Bool) :
    I.endTask j b ∈ I.targets Q (I.side (I.endpoint j b)) := by
  refine I.mem_target.mpr ⟨assigned_mem ?_ (I.selected.long _ hj),show (1 : Fin 3) ≠ 0 by decide⟩
  cases b <;> simp [endpoint,attached]

theorem twig_route {j : ℕ} (hj : j < I.n) (b : Bool) :
    Route I.u (I.principal (I.endpoint j b))
      (d.finish (I.side (I.endpoint j b)) (I.endTask j b)) (d.twigSteps j b) := by
  have hh := d.stem_route ((I.mem_target.mp (end_target hj b)).1)
  rw [endpoint_eq] at hh
  exact hh

theorem twig_length {j : ℕ} (hj : j < I.n) (b : Bool) :
    0 < (d.twigSteps j b).length ∧ (d.twigSteps j b).length ≤ 2*h := by
  have ht := (I.target_height (Q := Q) (end_target hj b) d.v W).2
  have := I.depth_max d.parameters (I.side (I.endpoint j b)) (I.name j)
  have := d.parameters.high
  rw [twigSteps,stem,length_append,approach_length,extension_length]
  change 0 < I.depth W (I.side (I.endpoint j b)) (I.name j) +
    ((I.nextPath W d.v (I.side (I.endpoint j b)) (I.endTask j b)).n+1) ∧
    I.depth W (I.side (I.endpoint j b)) (I.name j) +
    ((I.nextPath W d.v (I.side (I.endpoint j b)) (I.endTask j b)).n+1) ≤ 2*h
  omega

theorem twig_vertices {j : ℕ} (hj : j < I.n) (b : Bool) :
    (d.twigSteps j b).map Prod.fst ++ [d.finish (I.side (I.endpoint j b)) (I.endTask j b)] =
      I.principal (I.endpoint j b) :: (d.twigSteps j b).map Prod.snd :=
  walk_vertices (d.principal_fits _) (d.finish_fits (end_target hj b))
    (d.twig_route hj b).walk (d.twig_route hj b).legal

#print axioms twig_vertices
#print axioms twig_length

end Cut.Join.Grid.Initial.Placement
