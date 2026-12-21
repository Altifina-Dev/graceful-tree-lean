import Cut.JoinStemSpacing

/-!
The offsets read from the ends of the stems and the exceptional paths
account for every mark assigned in the last band.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

theorem listed {i : Fin m} (hl : K*h ≤ L.len i) : ∃ j < I.n, I.name j = i := by
  rcases mem_append.mp (I.selected.split.symm.subset (mem_finRange i)) with e | e
  · exact ((I.selected.small_chain _ e).not_ge hl).elim
  · obtain ⟨j,hj,h⟩ := mem_map.mp e
    exact ⟨j,mem_range.mp hj,h⟩

theorem assigned_inverse {s : Bool} {z : Leg m} (hz : incidence z ∈ I.nextSet Q s) :
    (I.port s z = some z.1 ∨ I.port s z = p z.1) ∧ I.assignedLeg z.1 (I.port s z) = z := by
  obtain ⟨i,b⟩ := z
  have hm := (I.mem_incidence.mp hz).2
  by_cases hn : i = I.cut
  · subst i
    have hb : b = false := by simpa using hm
    subst b
    simp [assignedLeg,port,rootAt]
    by_cases h : I.side (some I.cut) = s <;> simp [h]
  have ne := (I.kid_info hn).1
  constructor
  · simp only [port,if_neg hn,startNode]
    have e : (I.kid i = some i ∧ I.parent (I.kid i) = p i) ∨
        (I.kid i = p i ∧ I.parent (I.kid i) = some i) := orientation I.roots i hn
    rcases e with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [v,u] <;> split <;> simp
  · cases b <;> simp [assignedLeg,port,startNode,hn,ne]

theorem selected_target {s : Bool} {z : Leg m} (hz : incidence z ∈ I.nextSet Q s) :
    ∃ j < I.n, ∃ b, I.side (I.endpoint j b) = s ∧ I.endTask j b = incidence z := by
  obtain ⟨j,hj,e⟩ := listed (I := I) (I.mem_incidence.mp hz).1
  obtain ⟨a,b⟩ := assigned_inverse hz
  have eq : ∃ t, I.endpoint j t = I.port s z := by
    rcases a with h | h
    · exact ⟨false,by simp [endpoint,attached,e,h]⟩
    · exact ⟨true,by simp [endpoint,attached,e,h]⟩
  obtain ⟨t,ht⟩ := eq
  refine ⟨j,hj,t,ht ▸ I.long_port hz,?_⟩
  rw [endTask,ht,e,b]

theorem marked_target {s : Bool} {y : Task m} (hy : y ∈ I.targets Q s) :
    d.endRank s y ∈ d.markIndices s := by
  obtain ⟨h,h₁⟩ := I.mem_target.mp hy
  rcases I.classify h with ⟨i,rfl⟩ | ⟨z,rfl⟩ | ⟨⟨i,b⟩,rfl⟩
  · exact (h₁ rfl).elim
  · obtain ⟨j,hj,b,hb,e⟩ := selected_target h
    rw [← e]
    apply mem_append_left
    apply mem_flatMap.mpr
    refine ⟨j,mem_range.mpr hj,?_⟩
    cases b <;> simp [hb]
  · obtain ⟨rfl,hi⟩ := I.mem_extra.mp h
    apply mem_append_right
    rw [if_pos rfl]
    apply mem_flatMap.mpr
    refine ⟨i,I.mem_extras.mpr hi,?_⟩
    cases b <;> simp

theorem marked_all (s : Bool) : d.lastEntries s false ⊆ d.markIndices s := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp ht
  simp only [Bool.false_eq_true,if_false,Nat.add_zero]
  exact d.marked_target (Finset.mem_toList.mp hy)

theorem mark_origin (s : Bool) {x : ℕ} (hx : x ∈ d.markIndices s) :
    I.u.origin s ≤ x ∧ x < I.finalRank s := by
  rcases mem_append.mp hx with e | e
  · obtain ⟨j,hj,h⟩ := mem_flatMap.mp e
    have hh (b) (h : x ∈ if I.side (I.endpoint j b) = s then [d.endRank s (I.endTask j b)]
        else []) : I.u.origin s ≤ x ∧ x < I.finalRank s := by
      split at h
      · subst s
        rw [mem_singleton.mp h]
        exact d.end_bounds (end_target (mem_range.mp hj) b)
      · contradiction
    exact (mem_append.mp h).elim (hh false) (hh true)
  split at e
  · subst s
    obtain ⟨i,hi,h⟩ := mem_flatMap.mp e
    rcases mem_cons.mp h with rfl | h
    · exact d.end_bounds (extra_target hi false)
    · rw [mem_singleton.mp h]
      exact d.end_bounds (extra_target hi true)
  · contradiction

theorem point_bounds (s : Bool) {x : ℕ} (hx : x ∈ (d.used s).x ++ (d.used s).y) :
    I.floorRank s ≤ x ∧ x < I.finalRank s ∧ (I.u.origin s ≤ x → x ∈ d.markIndices s) := by
  have hm := (d.positions s).subset hx
  simp only [book,Bool.and_false,Bool.false_eq_true,if_false,append_nil,mem_append] at hm
  obtain ⟨a,_,_,b⟩ := I.old_space d.parameters s
  rcases hm with hm | hm
  · have := (d.trunk_bounds s).1 _ hm
    exact ⟨by omega,by omega,by omega⟩
  · have hy := d.marked_all s hm
    have := d.mark_origin s hy
    have := (I.floor_le s).trans ((Nat.le_add_right _ _).trans (I.boundary_room s))
    exact ⟨by omega,by omega,fun _ => hy⟩

#print axioms point_bounds

end Cut.Join.Grid.Initial.Placement
