import Cut.BoundaryAssign
import Cut.SiteInteger

/-!
Physical columns of slots. Use the same function for input labels
and output lengths. Only input labels require the extra translation.
-/

namespace Cut.Boundary
open ScaleHigh Piles List

def coord (P S : ℤ) (i : Bool) (w : Slot) :=
  (if i then 2*a0 S else 0) + w.label (2*Q0 P S)

def physical (P S : ℤ) (i : Bool) (w : Slot) :=
  (if i then 4*a0 S else 0) + w.label (4*Q0 P S)

def column (P S : ℤ) (i : Bool) (xs : List Slot) :=
  (xs.map (coord P S i)).flatMap pack

noncomputable def ends (S : ℤ) (i : Bool) := if i then inputs S else outputs S

noncomputable def strip (S : ℤ) (W : ℕ) :=
  side false (2*R S+1) (4*W-1) ++ side true (2*R S+1) (4*W-1)

def central (P S : ℤ) (W : ℕ) (i : Bool) :=
  let c := if i then 4*a0 S else 0
  Finset.Icc (c+(8*W : ℕ)) (c+4*Q0 P S-(8*W : ℕ))

variable {P S : ℤ} {W n : ℕ} {i : Bool} {w : Slot} {xs ys : List Slot}

theorem fee_eq (r : Payment) : fee r = |r.2-r.1| := by
  unfold fee Restore.Signed.mag
  rw [abs_eq_max_neg]
  omega

theorem mem_strip :
    w ∈ strip S W ↔ 2*R S < w.depth ∧ w.depth < 4*W := by
  simp only [strip,mem_append,mem_side]
  cases w.high <;> simp <;> omega

theorem strip_nodup (S : ℤ) (W : ℕ) : (strip S W).Nodup := both_nodup ..

theorem column_append (P S : ℤ) (i : Bool) (xs ys : List Slot) :
    column P S i (xs ++ ys) = column P S i xs ++ column P S i ys := by
  simp only [column,map_append,flatMap_append]

theorem column_perm (P S : ℤ) (i : Bool) (eq : xs.Perm ys) :
    (column P S i xs).Perm (column P S i ys) :=
  (eq.map _).flatMap_right _

theorem expand_one (P S : ℤ) (i : Bool) (w : Slot) :
    (w.expand.map (physical P S i)).Perm (pack (coord P S i w)) := by
  let c := if i then 2*a0 S else 0
  have even : c%2 = 0 := by unfold c; split <;> omega
  have eq : physical P S i = (2*c+·) ∘ Slot.label (2*(2*Q0 P S)) := by
    funext x
    simp only [physical,Function.comp_apply,c,show 2*(2*Q0 P S) = 4*Q0 P S by omega]
    split <;> omega
  have h := (w.expand_label (P := 2*Q0 P S) (by omega)).map (2*c+·)
  rw [map_map,← eq,pack_shift even] at h
  exact h

theorem column_expand (P S : ℤ) (i : Bool) (xs : List Slot) :
    ((xs.flatMap Slot.expand).map (physical P S i)).Perm (column P S i xs) := by
  unfold column
  induction xs with
  | nil => exact Perm.refl _
  | cons w xs ih =>
    rw [flatMap_cons,map_append,map_cons,flatMap_cons]
    exact (expand_one P S i w).append ih

theorem column_even (P S : ℤ) (i : Bool) (even : ∀ w ∈ xs, w.depth%2 = 0) :
    column P S i xs = xs.map (fun w => 2*coord P S i w) := by
  unfold column
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    have e : coord P S i w % 2 = 0 := by
      have := even w mem_cons_self
      simp only [coord,Slot.label]
      split <;> split <;> omega
    rw [map_cons,map_cons,flatMap_cons,pack_single e,
      ih (fun _ hw => even _ (mem_cons_of_mem _ hw)),singleton_append]

theorem line_perm {N : ℤ} (eq : N+1 = n) :
    (Finset.Icc 0 N).toList.Perm (line n) := by
  have nd : (line n).Nodup := nodup_range.map (fun _ _ h => Int.ofNat_injective h)
  apply (perm_ext_iff_of_nodup (Finset.nodup_toList _) nd).mpr
  intro j
  rw [Finset.mem_toList,Finset.mem_Icc,line,mem_map]
  constructor
  · intro h
    exact ⟨j.toNat,mem_range.mpr (by omega),by omega⟩
  · rintro ⟨k,h,rfl⟩
    rw [mem_range] at h
    omega

#print axioms column_expand
#print axioms line_perm

end Cut.Boundary
