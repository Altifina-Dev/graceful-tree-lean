import Cut.BoundaryPhysical

/-!
Between the low and high strips lies one uninterrupted interval.
The half-unit description includes exactly the positions from zero
to twice P. Expanding it recovers every position through four P.
-/

namespace Cut.Boundary
open ScaleHigh Piles List

private def offset (S : ℤ) (i : Bool) := if i then 2*a0 S else 0

private def start (S : ℤ) (i b : Bool) :=
  if b then offset S i - 4*a0 S else -offset S i

private def middle (P S : ℤ) (W : ℕ) (i : Bool) :=
  Finset.Icc (offset S i + 4*W) (offset S i + 2*Q0 P S - 4*W)

variable {S P : ℤ} {W : ℕ} {i : Bool} {w : Slot}

private theorem mem_ends :
    w ∈ ends S i ↔ start S i w.high ≤ w.depth ∧ w.depth ≤ 2*R S := by
  cases i <;> cases b : w.high <;>
    simp [ends,mem_inputs,mem_outputs,b,start,offset]
  omega

private theorem floor_le (a : Large S) (i b : Bool) : start S i b ≤ 2*R S := by
  have := a.room
  cases i <;> cases b <;> simp only [start,offset,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem mem_outside (a : Large S) (wide : 2*R S < 4*W) :
    w ∈ ends S i ++ strip S W ↔ start S i w.high ≤ w.depth ∧ w.depth < 4*W := by
  have := floor_le a i w.high
  rw [mem_append,mem_ends,mem_strip]
  omega

private theorem outside_clean (S : ℤ) (W : ℕ) (i : Bool) :
    (ends S i ++ strip S W).Nodup := by
  have nd : (ends S i).Nodup := by
    cases i
    · exact outputs_nodup S
    · exact inputs_nodup S
  refine nodup_append.mpr ⟨nd,strip_nodup ..,?_⟩
  rintro x hx _ hy rfl
  exact (mem_strip.mp hy).1.not_ge (mem_ends.mp hx).2

private theorem outside_value (a : Large S) (wide : 2*R S < 4*W)
    (room : 4*W ≤ Q0 P S) (hw : w ∈ ends S i ++ strip S W) :
    0 ≤ coord P S i w ∧ coord P S i w ≤ 2*P ∧ coord P S i w ∉ middle P S W i := by
  change 0 ≤ offset S i + w.label (2*Q0 P S) ∧ offset S i + w.label (2*Q0 P S) ≤ 2*P ∧
    offset S i + w.label (2*Q0 P S) ∉ middle P S W i
  have := a.room
  unfold Q0 at room
  simp only [middle,Finset.mem_Icc,Slot.label,Q0]
  have bounds := (mem_outside a wide).mp hw
  cases b : w.high <;> cases i <;>
    simp only [b,start,offset,Bool.false_eq_true,↓reduceIte] at bounds ⊢ <;> omega

private theorem half_cover (a : Large S) (wide : 2*R S < 4*W)
    (room : 4*W ≤ Q0 P S) (i : Bool) :
    (((ends S i ++ strip S W).map (coord P S i)) ++ (middle P S W i).toList).Perm
      (Finset.Icc 0 (2*P)).toList := by
  have nd : ((ends S i ++ strip S W).map (coord P S i)).Nodup := by
    refine (outside_clean S W i).map_on ?_
    intro x hx y hy eq
    have := (mem_outside a wide).mp hx
    have := (mem_outside a wide).mp hy
    exact Slot.label_inj (P := 2*Q0 P S) (by omega) (by omega) (add_left_cancel eq)
  have both : (((ends S i ++ strip S W).map (coord P S i)) ++
      (middle P S W i).toList).Nodup := by
    refine nodup_append.mpr ⟨nd,Finset.nodup_toList _,?_⟩
    rintro x hx _ hy rfl
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
    exact (outside_value a wide room hw).2.2 (Finset.mem_toList.mp hy)
  refine (perm_ext_iff_of_nodup both (Finset.nodup_toList _)).mpr ?_
  intro z
  rw [mem_append,mem_map,Finset.mem_toList,Finset.mem_toList,Finset.mem_Icc,
    middle,Finset.mem_Icc]
  constructor
  · rintro (⟨w,hw,rfl⟩|h)
    · have h := outside_value a wide room hw
      exact ⟨h.1,h.2.1⟩
    · have := a.room
      unfold Q0 at h
      unfold offset at h
      split at h <;> omega
  · intro h
    by_cases low : z < offset S i+4*W
    · left
      refine ⟨⟨false,z-offset S i⟩,(mem_outside a wide).mpr ?_,?_⟩
      · simp only [start,Bool.false_eq_true,↓reduceIte]
        omega
      · change offset S i + (z-offset S i) = z
        omega
    by_cases high : offset S i+2*Q0 P S-4*W < z
    · left
      refine ⟨⟨true,offset S i+2*Q0 P S-z⟩,(mem_outside a wide).mpr ?_,?_⟩
      · simp only [start,↓reduceIte]
        unfold Q0 at *
        omega
      · change offset S i + (2*Q0 P S-(offset S i+2*Q0 P S-z)) = z
        omega
    exact .inr ⟨le_of_not_gt low,le_of_not_gt high⟩

private theorem middle_pack (P S : ℤ) (W : ℕ) (i : Bool) :
    ((middle P S W i).toList.flatMap pack).Perm (central P S W i).toList := by
  unfold middle central
  dsimp only
  cases i <;> simp only [offset,Bool.false_eq_true,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]
  all_goals
    refine (pack_interval (by omega) (by omega)).trans (Perm.of_eq ?_)
    congr 2 <;> omega

theorem physical_cover (a : Large S) (wide : 2*R S < 4*W)
    (room : 4*W ≤ Q0 P S) (i : Bool) :
    (column P S i (ends S i) ++ column P S i (strip S W) ++ (central P S W i).toList).Perm
      (Finset.Icc 0 (4*P)).toList := by
  have h := (half_cover a wide room i).flatMap_right pack
  rw [flatMap_append] at h
  have p := pack_interval (i := 0) (j := 2*P) (by decide) (by omega)
  rw [show (2:ℤ)*0 = 0 by rfl,show 2*(2*P) = 4*P by omega] at p
  rw [← column_append]
  exact ((middle_pack P S W i).symm.append_left _).trans (h.trans p)

#print axioms physical_cover

end Cut.Boundary
