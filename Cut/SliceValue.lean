import Cut.SlicePoints

/-!
The numeric labels determine all payments, including the zero
sentinel, the known neighbors and the edges between new vertices.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh List Restore.Signed
open Boundary (labelAt vertices treeLabels treeValues relative coord internalFee knownFee)
open scoped Classical

variable {V : Type*} {R : Rooting V} {H A : Finset V} {χ : V → Bool}
    {f : V → Slot} {S P : ℤ} {w x : V} {t : Out H → ℤ}

theorem cost_value (u v : Slot) (a : u.depth ≤ P) (b : v.depth ≤ P) :
    mag (2*u.label (2*P)-2*v.label (2*P)) = 2*(cost u v).label (2*P) := by
  obtain ⟨i,r⟩ := u
  obtain ⟨j,s⟩ := v
  cases i <;> cases j <;> simp [mag,Slot.label,cost,abs_eq_max_neg] at * <;> omega

theorem Placed.paid_cost (p : Placed S R w x A χ true H f) (a : Large S)
    (wide : 12*T S ≤ P) (t : Out H → ℤ) (v : V) (hv : v ∈ paid R H) :
    Compress.cost R (value P S f H t) v = 2*(edgeCost R f v).label (2*P) := by
  have known (i) (m : i ∈ H) : (f i).depth ≤ P := by
    have := ((p.outer_even a m).1.fit a).2.1
    have := a.positive
    unfold T at *
    omega
  have mem : v ∈ H ∧ R.parent v ∈ H := by
    rcases mem_insert.mp hv with e|e
    · rw [e,R.fixed]
      exact ⟨p.start.1,p.start.1⟩
    exact ⟨(mem_arcs.mp e).1,(mem_arcs.mp e).2.2⟩
  rw [Compress.cost,at_old P S f t mem.1,at_old P S f t mem.2]
  exact cost_value _ _ (known _ mem.1) (known _ mem.2)

theorem key_fee (g : V → ℤ) {u v : V} (h : R.graph.Adj u v) :
    Compress.cost R g (key R (u,v)) = |g u - g v| := by
  unfold Compress.cost key mag
  rw [Int.natCast_natAbs]
  rcases child_choice h with ⟨i,j⟩|⟨i,j⟩
  · rw [i,j]
  rw [i,j,abs_sub_comm]

variable [Fintype V]

theorem labels_pay (P S : ℤ) (f : V → Slot) (H : Finset V) (t : Out H → ℤ) :
    (univ.toList.map (value P S f H t)).Perm (treeLabels P S (H.toList.map f) t) := by
  apply Perm.trans ((split_vertices H).map _)
  rw [treeLabels,List.map_map,List.map_append,List.map_map]
  apply Perm.append
  · exact Perm.of_eq (map_congr_left (fun v hv => at_old P S f t (mem_toList.mp hv)))
  exact Perm.of_eq (map_congr_left (fun v _ => at_new P S f t v))

omit [Fintype V] in
theorem paid_values (p : Placed S R w x A χ true H f) (a : Large S)
    (wide : 12*T S ≤ P) (t : Out H → ℤ) {ys ds : List ℤ}
    (h : ((paid R H).toList.map (edgeCost R f)).Perm
      (ys.map Boundary.short ++ ds.map (fun d => ⟨true,d⟩))) :
    ((paid R H).toList.map (Compress.cost R (value P S f H t))).Perm
      (ys.map (2*·) ++ ds.map (fun d => 4*P-2*d)) := by
  have e := h.map (fun z => 2*z.label (2*P))
  rw [List.map_append,List.map_map,List.map_map,List.map_map] at e
  apply Perm.trans _ (e.trans _)
  · exact Perm.of_eq (map_congr_left (fun v hv => p.paid_cost a wide t v (mem_toList.mp hv)))
  apply Perm.append
  · exact Perm.refl _
  apply Perm.of_eq
  apply map_congr_left
  intro d _
  simp [Slot.label]
  omega

end Cut.Slice
