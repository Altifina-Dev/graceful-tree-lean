import Cut.JoinStemTracks
import Cut.ScheduleSpacing

/-!
Transfer spacing and distinctness to the actual lists of the two openings.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

include d in
theorem reserved_sep (s b : Bool) : (I.reserved s b).Pairwise (separated g) := by
  have le : g ≤ if s then E else B*B := by
    split
    · exact d.parameters.wide
    · exact d.parameters.outer_gap
  apply (I.reserved_order s b).imp
  intro x y he
  unfold separated at *
  omega

theorem outer_sep (b : Bool) : (I.afterAnchor W Q d.u d.v b).Pairwise (separated g) :=
  d.anchors.placed.spacing b (d.anchors.early.positioned.spacing b (d.reserved_sep false b))

theorem previous_tracks (s : Bool) : Tracks g (I.previous W Q d.u d.v s false) := by
  have hg := d.parameters.gap
  cases s
  · exact Tracks.single hg (d.outer_sep false)
  obtain ⟨_,pl⟩ := I.inner.exceptions
  have tips := Tracks.tips_pair hg (fun _ hx => (pl.lengths_pos hx).1) pl.between
  apply (Tracks.single hg (d.reserved_sep true false)).append tips hg
  intro x hx y hy
  obtain ⟨e,he,hy⟩ := mem_flatMap.mp hy
  obtain ⟨z,_,rfl⟩ := mem_map.mp hx
  apply Or.symm
  apply pl.safe _ he _ hy
  change innerRanks I.z E I.d I.l I.r z ∈ principals _
  cases z with
  | none => exact mem_cons_self
  | some i => exact mem_cons_of_mem _ (mem_map.mpr ⟨i,mem_finRange _,rfl⟩)

theorem trunk_sep (s : Bool) : (d.trunk s true).Pairwise (separated g) := by
  apply (d.bands s).placed.spacing
  cases s
  · exact d.outer_sep true
  · simpa [previous] using d.reserved_sep true true

theorem mark_sep (s b : Bool) : (d.lastEntries s b).Pairwise (separated g) := by
  have hm := (d.bands s).marks d.parameters
  cases b
  · simpa [lastEntries] using hm.vertices
  · exact hm.edges

theorem mark_later (s b : Bool) {x y : ℕ} (hx : x ∈ d.trunk s b) (hy : y ∈ d.lastEntries s b) :
    separated g x y := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
  obtain ⟨h₁,h₂⟩ := ((d.bands s).marks d.parameters).fresh _ hi
  cases b
  · have := ((d.trunk_bounds s).1 _ hx).2
    exact Or.inl (Nat.add_le_add_right this.le _ |>.trans h₁)
  · have := ((d.trunk_bounds s).2 _ hx).2
    exact Or.inl (Nat.add_le_add_right this.le _ |>.trans h₂)

theorem used_tracks (s : Bool) : Tracks g ((d.used s).x ++ (d.used s).y) := by
  refine Tracks.subset ?_ (d.positions s)
  have hg := d.parameters.gap
  simp only [book,Bool.and_false,Bool.false_eq_true,if_false,append_nil]
  exact ((d.bands s).placed.tracks hg (d.previous_tracks s)).append
    (Tracks.single hg (d.mark_sep s false)) hg (fun _ hx _ hy => d.mark_later s false hx hy)

theorem large_sep (s : Bool) :
    (d.trunk s true ++ d.lastEntries s true).Pairwise (separated g) :=
  pairwise_append.mpr ⟨d.trunk_sep s,d.mark_sep s true,fun _ hx _ hy => d.mark_later s true hx hy⟩

theorem big_bounds (s : Bool) {x} (hx : x ∈ d.trunk s true ++ d.lastEntries s true) :
    I.dropped s + 2*I.startB s ≤ x ∧ x < I.u.U s + I.u.V s - I.k := by
  have := I.dropped_small d.parameters s
  have h₀ := (I.floor_le s).trans ((Nat.le_add_right _ _).trans (I.boundary_room s))
  unfold floorRank at h₀
  rcases mem_append.mp hx with e | e
  · have := (d.trunk_bounds s).2 _ e
    unfold floorRank at this
    obtain ⟨_,_,a,b⟩ := I.old_space d.parameters s
    unfold Layout.origin at b
    omega
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp e
    have hm := (d.bands s).marks d.parameters
    have := (hm.fresh _ hi).2
    exact ⟨by simp only [if_true]; omega,hm.sums _ hi⟩

theorem used_payments (s : Bool) : ((d.used s).edges.map Opening.Edge.payment).Nodup := by
  apply sub_nodup (d.payments s)
  rw [book]
  refine nodup_append.mpr ⟨(d.large_sep s).imp (gap_ne d.parameters.gap),?_,?_⟩
  · split
    · exact nodup_range
    · exact nodup_nil
  intro x hx y hy
  have hh := (d.big_bounds s hx).1
  cases s <;> simp [dropped] at hy hh
  omega

theorem spacing (s : Bool) :
    Opening.Prepare.Schedule.Spacing (I.dropped s) g (d.used s).x (d.used s).y (d.used s).edges := by
  obtain ⟨A,B,h,ha,hb⟩ := (d.used_tracks s).pair
  apply Opening.Prepare.Schedule.of_pairwise h ha hb
  apply sub_gaps ((d.payments s).filter _)
  rw [book,filter_append]
  have no : (if s && true then range I.d else []).filter
      (fun x => decide (I.dropped s ≤ x)) = [] := by
    apply filter_eq_nil_iff.mpr
    intro x hx
    cases s <;> simp [dropped] at hx ⊢
    exact hx
  rw [no,append_nil]
  exact (d.large_sep s).filter _

#print axioms spacing
#print axioms used_payments

end Cut.Join.Grid.Initial.Placement
