import Cut.JoinStemIncluded
import Cut.WidthBalance

/-!
The two openings have simple positions and sums, the required empty
initial segments, and exactly the listed marks in the final segment.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

open Opening.Prepare

theorem first_eq (I : Initial L p K J B E h g N) (s : Bool) :
    (first (I.dropped s) (I.initialL s)).b = I.startB s ∧
      (first (I.dropped s) (I.initialL s)).l = I.startL s := by
  cases s <;> simp [first,dropped,initialL,startB,startL,q₀,b₀]

include d in
theorem bottom_room (s : Bool) :
    I.floorRank s ≤ I.u.U s ∧ I.startB s ≤ I.u.V s ∧
      I.dropped s + 2*I.startB s ≤ I.u.U s + I.u.V s - I.k := by
  have := (I.floor_le s).trans ((Nat.le_add_right _ _).trans (I.boundary_room s))
  obtain ⟨_,_,a,b⟩ := I.old_space d.parameters s
  have := I.dropped_small d.parameters s
  unfold Layout.origin floorRank at *
  omega

theorem paid_bounds (s : Bool) {x : ℕ} (hx : x ∈ (d.used s).edges.map Opening.Edge.payment) :
    x < I.u.U s + I.u.V s - I.k ∧ (x < I.dropped s ∨ I.dropped s + 2*I.startB s ≤ x) := by
  rcases mem_append.mp ((d.payments s).subset hx) with h | h
  · have := d.big_bounds s h
    omega
  · have hh : x < I.dropped s := by cases s <;> simp [dropped] at h ⊢; exact h
    have := (d.bottom_room s).2.2
    exact ⟨by omega,Or.inl hh⟩

theorem placed (s : Bool) : Placed (I.u.U s) (I.u.V s) (2*I.k-1) I.k (d.used s).x
    (d.used s).y (d.used s).marks (d.used s).edges := by
  have hx := (d.used_tracks s).nd.of_append_left
  have hy := (d.used_tracks s).nd.of_append_right
  have ht := (I.old_space d.parameters s).2.1
  refine ⟨hx,hy,hx.sublist (d.marks_sublist s),d.used_payments s,?_,?_,?_,?_⟩
  · intro x h
    exact mem_range.mpr ((d.point_bounds s (mem_append_left _ h)).2.1.trans_le ht)
  · exact fun _ h => mem_range.mpr (d.used_y_limit s h)
  · intro x h
    obtain ⟨a,b⟩ := d.mark_origin s h
    exact Exchange.mem_interval_iff.mpr ⟨a,by omega⟩
  · exact fun _ h => mem_range.mpr (d.paid_bounds s h).1

theorem missing (s : Bool) : range (I.dropped s) ⊆ (d.used s).edges.map Opening.Edge.payment := by
  cases s
  · simp [dropped]
  · have eq := Width.except_list d true
    rw [if_pos rfl] at eq
    obtain ⟨_,pl⟩ := I.inner.exceptions
    have hh := ((eq.map Opening.Edge.payment).trans pl.pays).symm
    exact fun _ hx => (List.filter_sublist.map Opening.Edge.payment).subset (hh.subset hx)

theorem bottom (s : Bool) : Bottom (I.u.U s) (I.u.V s) I.k (I.dropped s) (I.initialL s)
    (d.used s).x (d.used s).y (d.used s).edges := by
  obtain ⟨xb,yb,sb⟩ := d.bottom_room s
  obtain ⟨e,f⟩ := first_eq I s
  refine ⟨by rw [e,f]; exact xb,by rw [e]; exact yb,by rw [e]; exact sb,?_,?_,d.missing s,?_⟩
  · intro i hi
    rw [e,f]
    exact (d.point_bounds s (mem_append_left _ hi)).1
  · intro i hi
    rw [e]
    exact (Nat.le_add_right _ _).trans (d.point_bounds s (mem_append_right _ hi)).1
  · intro i hi
    rw [e]
    exact (d.paid_bounds s hi).2

theorem top (s : Bool) (w n : ℕ) :
    Top (I.u.U s) (I.u.V s) (2*I.k-1) I.k (imbalance I.side I.color I.parent s)
      (Schedule.stop (I.u.U s) (d.used s).x (I.finalRank s) w n (I.k-I.components s))
      (I.components s) (d.used s).x (d.used s).y (d.used s).marks (d.used s).edges := by
  have sz := I.sizes s
  have hm := d.marks_exact s
  have hu := (d.marks_sublist s).subset
  refine ⟨by have := I.wide; omega,rfl,sz.room,?_,sz.width,sz.balance,
    Width.ready_balance d s hm (d.used_tracks s).nd hu,Width.ready_components d s hm,hm,?_,hu,?_⟩
  · have := sz.few
    exact Nat.sub_add_cancel (by omega)
  · exact fun _ h => (d.point_bounds s (mem_append_left _ h)).2.2
  · exact fun _ h => (d.point_bounds s (mem_append_left _ h)).2.1

#print axioms placed
#print axioms bottom
#print axioms top

end Cut.Join.Grid.Initial.Placement
