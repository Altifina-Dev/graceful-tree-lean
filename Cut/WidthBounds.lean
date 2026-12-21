import Cut.WidthReady
import Cut.ScheduleSpacing

/-!
The strip counts at all ranks of the two openings. After band zero
we use the signed and unsigned incidence tests. Before band zero only
the pre-existing exclusion lists can meet the low prefixes.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)

theorem ready_counts (s : Bool) (t : ℕ) (nd : ((d.used s).x ++ (d.used s).y).Nodup) :
    Schedule.discrepancy (d.used s).x (d.used s).y (d.used s).edges t ≤ 200*(m:ℤ) :=
  late_counts ((paths d).degree s) d.parameters.size ((paths d).split nd)
    (mark_number d s) (count_special d s) ((paths d).cuts_bound t s)

noncomputable def registered (b : Bool) :=
  Run.updated (I.nextSet Q false) (I.nextPath W d.v false)
    (I.previous W Q d.u d.v false) (d.r false) b

noncomputable def finalEntries (b : Bool) :=
  (I.predecessors W Q d.v false (d.r false)).map
    (fun y => I.markAt W Q d.v false (d.r false) y + if b then y else 0)

noncomputable def pool (b : Bool) := registered d b ++ finalEntries d b

theorem early_entry (b : Bool) {x : ℕ} (ht : t ≤ I.top)
    (hx : x ∈ pool d b) (low : x < level b t) : x ∈ I.afterAnchor W Q d.u d.v b := by
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact hx
    cases b
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      have hh := ((d.bands false).band z (mem_toList.mp hz)).1
      change d.r false z < t at low
      have he : I.top ≤ d.r false z := (Nat.le_add_right _ _).trans hh
      omega
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hz,_,he⟩ := Run.mem_bills.mp (mem_toList.mp hz)
      have lo : I.top ≤ d.r false z := run_above (d := d) hz z.2 he
      have hi : I.top ≤ d.r false (z.1,z.2-1) :=
        run_above (d := d) hz _ ((Nat.sub_le _ _).trans he)
      change d.r false (z.1,z.2-1)+d.r false z < 2*t at low
      omega
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hh := ((d.bands false).marks d.parameters).fresh y hy
    have hi : I.top ≤ I.lastBand false := Nat.le_add_right _ _
    cases b <;> simp only [level,if_true,Bool.false_eq_true,if_false] at low <;> omega

theorem ready_counts_early (ht : t ≤ I.top) (nd : ((d.used false).x ++ (d.used false).y).Nodup)
    (sums : ((d.used false).edges.map Opening.Edge.payment).Nodup)
    (verts : (d.used false).x ++ (d.used false).y ⊆ pool d false)
    (paid : (d.used false).edges.map Opening.Edge.payment ⊆ pool d true) :
    Schedule.discrepancy (d.used false).x (d.used false).y (d.used false).edges t ≤
      ↑(200*Q*gauge I t : ℕ) :=
  early_counts d.parameters d.anchors ht nd.of_append_left nd.of_append_right sums
    (fun _ hx low => early_entry d false ht (verts hx) low)
    (fun _ hx low => early_entry d true ht (paid hx) low)

#print axioms ready_counts
#print axioms ready_counts_early

end Cut.Join.Grid.Width
