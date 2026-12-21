import Cut.Tiles
import Cut.FiberOrbit
import Cut.BandFit

/-! The default matching on clear residues. Round the height down to
a multiple of R and count the end strips together with the internal
gaps. Every clear central packet survives the restriction. -/

namespace Cut.Tiles
open Fibers Finset
open scoped Classical

def clearHeight (m : ℤ) := (m/(56*R)*R).toNat
noncomputable def clearLabels (m : ℤ) := (Icc (-m) m).filter Clear
noncomputable def clearMatching (m : ℤ) := selected (clearHeight m) R.toNat Clear

variable {m t : ℤ} {a : Row}

theorem mem_clearLabels : t ∈ clearLabels m ↔ |t| ≤ m ∧ Clear t := by
  rw [clearLabels,mem_filter,mem_Icc,abs_le]

theorem clear_stable : Stable R.toNat Clear := by
  refine ⟨fun {x y} e => ?_,stable⟩
  rw [Int.toNat_of_nonneg (by decide : 0 ≤ R)] at e
  obtain ⟨u,rfl⟩ := Int.modEq_iff_add_fac.mp e
  exact (Fibers.translate x u).symm

theorem clear_div (m : ℤ) : R.toNat ∣ clearHeight m := by
  by_cases hm : 0 ≤ m/(56*R)
  · rw [clearHeight,Int.toNat_mul hm (by decide : 0 ≤ R)]
    exact dvd_mul_left _ _
  · have zero : clearHeight m = 0 := by
      unfold clearHeight
      unfold R P Q at *
      omega
    rw [zero]
    exact dvd_zero _

theorem clear_scale (big : Large m) :
    0 < clearHeight m ∧ 6*(m/500) < (clearHeight m : ℤ) ∧
    56*(clearHeight m : ℤ) ≤ m ∧ m < 56*(clearHeight m : ℤ)+56*R := by
  unfold Large at big
  unfold clearHeight
  unfold R P Q at *
  omega

theorem clear_total (ha : a ∈ clearMatching m) : a.Balanced :=
  matching_total (mem_selected.mp ha).1

theorem clear_distinct (m : ℤ) : Distinct (clearMatching m) :=
  selected_distinct (by decide : R.toNat % 2 = 1)

theorem clear_inside (big : Large m) (ha : a ∈ clearMatching m) (c : Fin 3) :
    |col c a| ≤ m ∧ Clear (col c a) := by
  obtain ⟨hm,hp⟩ := mem_selected.mp ha
  have hw := matching_bounds (by decide : 0 < R.toNat) hm c
  rw [window,mem_Ico] at hw
  have := (clear_scale big).2.2.1
  exact ⟨by rw [abs_le]; omega,(clear_stable.column (clear_div m) hm c).mp hp⟩

theorem clear_gaps (big : Large m) (c : Fin 3) :
    ((clearLabels m \ ((clearMatching m).map (col c)).toFinset).card : ℤ) ≤ 200*R := by
  let W := window (clearHeight m)
  let A := ((clearMatching m).map (col c)).toFinset
  obtain ⟨hh,_,low,up⟩ := clear_scale big
  have sub : W ⊆ Icc (-m) m := by
    intro x hx
    unfold W window at hx
    rw [mem_Ico] at hx
    exact mem_Icc.mpr (by omega)
  have size : ((Icc (-m) m \ W).card : ℤ) ≤ 112*R := by
    rw [card_sdiff_of_subset sub,Int.card_Icc]
    unfold W window
    rw [Int.card_Ico]
    unfold R P Q at *
    omega
  have gaps : (W.filter Clear \ A).card ≤ 56*R.toNat+7 :=
    selected_gap_bound clear_stable (clear_div m) (by decide) hh c
  have incl : clearLabels m \ A ⊆ (W.filter Clear \ A) ∪ (Icc (-m) m \ W) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hi,hp⟩ := mem_filter.mp hx
    by_cases hw : x ∈ W
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw,hp⟩,hn⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hw⟩)
  have cap := (card_le_card incl).trans (card_union_le _ _)
  change ((clearLabels m \ A).card : ℤ) ≤ 200*R
  unfold R P Q at gaps size ⊢
  omega

theorem clear_packet (big : Large m) (c : Fin 3) (ht : |t| ≤ 6*(m/500)) (hp : Clear t) :
    packet (clearHeight m) c t ∈ clearMatching m :=
  selected_packet clear_stable (clear_div m) c (ht.trans_lt (clear_scale big).2.1) hp

theorem clear_matching (big : Large m) :
    Distinct (clearMatching m) ∧
    (∀ a ∈ clearMatching m, a.Balanced ∧ ∀ c, |col c a| ≤ m ∧ Clear (col c a)) ∧
    (∀ c, ((clearLabels m \ ((clearMatching m).map (col c)).toFinset).card : ℤ) ≤ 200*R) ∧
    ∀ c t, |t| ≤ 6*(m/500) → Clear t → packet (clearHeight m) c t ∈ clearMatching m :=
  ⟨clear_distinct m,fun _ ha => ⟨clear_total ha,clear_inside big ha⟩,clear_gaps big,
    fun c _ => clear_packet big c⟩

theorem clear_release (big : Large m) {L : List Row} (hd : Distinct L)
    (hz : ∀ a ∈ L, a.Balanced)
    (hc : ∀ a ∈ L, ∀ c, |col c a| ≤ 6*(m/500) ∧ Clear (col c a)) :
    ∃ T : List Row, (∀ a ∈ T, a.Balanced) ∧
      ∀ c, ((clearMatching m).map (col c)).Perm ((L ++ T).map (col c)) :=
  selected_release clear_stable (clear_div m) hd
    (fun a ha c => (hc a ha c).1.trans_lt (clear_scale big).2.1) hz
    (fun a ha c => (hc a ha c).2)

#print axioms clear_matching
#print axioms clear_release

end Cut.Tiles
