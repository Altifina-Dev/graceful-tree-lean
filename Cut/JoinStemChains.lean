import Cut.JoinStemVertices

/-!
Recover short chains in the orientation given by the skeleton.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

theorem approach_length (s : Bool) (z : Leg m) :
    (d.approach s z).length = I.depth W s z.1 := by
  cases s <;> simp [approach,sequence_length,depth]

theorem short_ne {i : Fin m} (hi : i ∈ I.short) : i ≠ I.cut := by
  rintro rfl
  exact (I.selected.small_chain _ hi).not_ge I.selected.connection

theorem kid_parity {i : Fin m} (hi : i ≠ I.cut) :
    alternate (I.color (I.parent (I.kid i))) (L.len i) = I.color (I.kid i) := by
  apply alternate_eq
  unfold kid
  rcases orientation I.roots i hi with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h',h]
  · rw [Nat.add_comm]
    exact I.selected.parity _
  · exact I.selected.parity _

theorem short_bound {i : Fin m} (ho : I.outerEdge i) (le : L.len i ≤ Q) (t : ℕ) :
    I.shortRanks d.u i t < I.lastBand false := by
  have b := I.boundary_room false
  change I.top+E*m ≤ I.lastBand false at b
  rw [shortRanks]
  split_ifs
  · exact (I.below_top d.parameters _).trans_le ((Nat.le_add_right _ _).trans b)
  · have hz : (i,false) ∈ I.firstRuns Q :=
      I.mem_first.mpr ⟨ho,show 2 ≤ L.len i by omega,Or.inl rfl⟩
    have hjob : ((i,false),t) ∈ Run.jobs (I.firstRuns Q) (I.firstPath W Q) :=
      Run.mem_jobs.mpr ⟨hz,show 1 ≤ t by omega,by simp [firstPath,le]; omega⟩
    exact (d.anchors.early.below _ hjob).trans_le ((Nat.le_add_right _ _).trans b)
  · exact (I.below_top d.parameters _).trans_le ((Nat.le_add_right _ _).trans b)

theorem short_route {i : Fin m} (ho : I.outerEdge i) (le : L.len i ≤ Q) :
    Route I.u (I.principal (I.parent (I.kid i))) (I.principal (I.kid i))
      (sequence false (I.color (I.parent (I.kid i))) (I.shortRanks d.u i) (L.len i)) := by
  have hh := sequence_route (s := false) (c := I.color (I.parent (I.kid i)))
    (r := I.shortRanks d.u i) (n := L.len i) (u := I.u)
    (fun t _ => d.fits (d.short_bound ho le t) _)
  have he : I.shortRanks d.u i (L.len i) = I.rank false (I.kid i) := by
    have := L.pos i
    rw [shortRanks,if_neg (by omega),if_neg (by omega)]
  simp only [pathVertex,kid_parity ho.1,he] at hh
  unfold principal
  rw [I.roots.same,ho.2]
  exact hh

theorem internal_bound {s : Bool} {y : Task m} (hy : y ∈ I.nextSet Q s)
    (ha : (I.nextPath W d.v s y).a < I.lastBand s) {t : ℕ} (ht : t ≤ d.runLength s y) :
    d.runRanks s y t < I.lastBand s := by
  by_cases e : t = 0
  · rw [runRanks,e,(d.bands s).placed.start y hy]
    exact ha
  · exact (d.bands s).upper (Run.mem_jobs.mpr ⟨hy,show 1 ≤ t by omega,ht⟩)

theorem middle_length {s : Bool} {i : Fin m} (hi : remainder i ∈ I.nextSet Q s) :
    d.runLength s (remainder i)+1+2*I.depth W s i = L.len i := by
  have := (I.mem_remainder.mp hi).2.2
  have := I.depth_max d.parameters s i
  change L.len i - 2*I.depth W s i - 1 + 1 + 2*I.depth W s i = L.len i
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> first | omega | skip
  all_goals simp only [depth,if_true] at *; omega

theorem middle_route {s : Bool} {i : Fin m} (hi : remainder i ∈ I.nextSet Q s) :
    Route I.u (I.startVertex W d.v s (i,false)) (I.startVertex W d.v s (i,true))
      (d.middle s i) := by
  have bound (b) : I.startRank d.v s (i,b) < I.lastBand s :=
    (d.anchors.start (I.remainder_port hi b)
      (by intro hs; subst s; exact I.remainder_anchor hi _)).2.trans_le (I.boundary_room s)
  have he : d.runRanks s (remainder i) (d.runLength s (remainder i)+1) =
      I.startRank d.v s (i,true) := (d.bands s).placed.finish _ hi rfl
  have hb (t) (ht : t ≤ d.runLength s (remainder i)+1) :
      d.runRanks s (remainder i) t < I.lastBand s := by
    rcases Nat.eq_or_lt_of_le ht with eq | hl
    · rw [eq,he]
      exact bound _
    · exact d.internal_bound hi (bound false) (Nat.le_of_lt_succ hl)
  have hh := sequence_route (s := s) (c := I.midColor W s (i,false))
    (r := d.runRanks s (remainder i)) (n := d.runLength s (remainder i)+1) (u := I.u)
    (fun t ht => d.fits (hb t ht) _)
  have hs : d.runRanks s (remainder i) 0 = I.startRank d.v s (i,false) :=
    (d.bands s).placed.start _ hi
  have hc : alternate (I.midColor W s (i,false)) (d.runLength s (remainder i)+1) =
      I.midColor W s (i,true) := by
    have hn : i ≠ I.cut := by
      rintro rfl
      exact (I.mem_remainder.mp hi).1.not_ge I.selected.connection
    simp only [midColor,port,startNode,if_neg hn,Bool.false_eq_true,if_false,if_true]
    rw [alternate_add,← kid_parity hn,alternate_add,← d.middle_length hi]
    unfold alternate
    split_ifs <;> first | rfl | omega
  simp only [pathVertex,hc,he,hs] at hh
  exact hh

#print axioms middle_route

theorem chain_spec {i : Fin m} (hi : i ∈ I.short) :
    Route I.u (I.principal (I.parent (I.kid i))) (I.principal (I.kid i)) (d.chain i) ∧
    (d.chain i).length = L.len i := by
  have hn := short_ne hi
  have hl := L.pos i
  simp only [chain]
  split
  · rename_i h1
    refine ⟨Route.one (d.principal_fits _) (d.principal_fits _) (I.roots.same _) ?_,h1.symm⟩
    have hh := kid_parity hn
    rw [h1] at hh
    change I.color (I.parent (I.kid i)) ≠ I.color (I.kid i)
    rw [← hh]
    exact alternate_next (I.color (I.parent (I.kid i))) 0
  split
  · rename_i h2
    exact ⟨d.short_route ⟨hn,h2.1⟩ h2.2,sequence_length ..⟩
  rename_i h1 h2
  have hy : remainder i ∈ I.nextSet Q (I.side (I.kid i)) := by
    refine I.mem_remainder.mpr ⟨I.selected.small_chain _ hi,rfl,?_⟩
    split
    · omega
    · rename_i h3
      exact Nat.lt_of_not_ge (fun e => h2 ⟨Bool.not_eq_true _ |>.mp h3,e⟩)
  have ha (b) := d.approach_route (I.remainder_port hy b)
    (fun hs => I.remainder_anchor (hs ▸ hy) _)
  have route := ((ha false).append (d.middle_route hy)).append (ha true).rev
  simp only [port,startNode,if_neg hn,Bool.false_eq_true,if_false,if_true] at route
  refine ⟨route,?_⟩
  simp only [length_append,approach_length,middle,sequence_length,reverseSteps,length_map,
    length_reverse]
  have := d.middle_length hy
  omega

theorem directed_spec {i : Fin m} (hi : i ∈ I.short) :
    Route I.u (I.principal (some i)) (I.principal (p i)) (d.directed i) ∧
    (d.directed i).length = L.len i := by
  obtain ⟨a,b⟩ := d.chain_spec hi
  have hn := short_ne hi
  have he := (I.roots.edge i hn).1
  unfold directed kid
  unfold kid at a
  rcases orientation I.roots i hn with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [h',h] at a
    rw [if_pos h]
    exact ⟨a.rev,by simp [reverseSteps,b]⟩
  · rw [h',h] at a
    rw [if_neg (h ▸ he.symm)]
    exact ⟨a,b⟩

theorem directed_vertices {i : Fin m} (hi : i ∈ I.short) :
    (d.directed i).map Prod.fst ++ [I.principal (p i)] =
      I.principal (some i) :: (d.directed i).map Prod.snd :=
  walk_vertices (d.principal_fits _) (d.principal_fits _) (d.directed_spec hi).1.walk
    (d.directed_spec hi).1.legal

#print axioms directed_vertices


end Cut.Join.Grid.Initial.Placement
