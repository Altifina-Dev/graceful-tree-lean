import Cut.BoundaryBase

/-!
The low output interval includes a sentinel of length zero.
To compare the two boundaries, move the negative low input segment
to the beginning of the high output interval. This preserves the grid.
-/

namespace Cut.Boundary
open ScaleHigh List

noncomputable def side (b : Bool) (i j : ℤ) : List Slot :=
  (Finset.Icc i j).toList.map (Slot.mk b)

noncomputable def inputs (S : ℤ) : List Slot :=
  side false (-2*a0 S) (2*R S) ++ side true (-2*a0 S) (2*R S)

noncomputable def lows (S : ℤ) : List Slot := side false 0 (2*R S)
noncomputable def highs (S : ℤ) : List Slot := side true (-4*a0 S) (2*R S)
noncomputable def outputs (S : ℤ) : List Slot := lows S ++ highs S

def grid (e : ℤ) (w : Slot) : Bool := w.depth%2 == e

def countGrid (e : ℤ) (xs : List Slot) : ℕ := (xs.filter (grid e)).length

variable {S i j e : ℤ} {b : Bool} {s w : Slot} {xs ys : List Slot}

theorem mem_side : w ∈ side b i j ↔ w.high = b ∧ i ≤ w.depth ∧ w.depth ≤ j := by
  cases w
  simp [side,eq_comm,and_comm]

theorem side_nodup (b : Bool) (i j : ℤ) : (side b i j).Nodup :=
  (Finset.nodup_toList _).map (fun _ _ h => congrArg Slot.depth h)

theorem side_length (b : Bool) (i j : ℤ) :
    (side b i j).length = (j+1-i).toNat := by
  simp [side,Int.card_Icc]

theorem both_nodup (i j k l : ℤ) :
    (side false i j ++ side true k l).Nodup := by
  refine nodup_append.mpr ⟨side_nodup ..,side_nodup ..,?_⟩
  rintro a ha _ hb rfl
  have f := (mem_side.mp ha).1
  have e := (mem_side.mp hb).1
  rw [f] at e
  contradiction

theorem inputs_nodup (S : ℤ) : (inputs S).Nodup := both_nodup ..
theorem outputs_nodup (S : ℤ) : (outputs S).Nodup := both_nodup ..

theorem mem_inputs : w ∈ inputs S ↔ -2*a0 S ≤ w.depth ∧ w.depth ≤ 2*R S := by
  simp only [inputs,mem_append,mem_side]
  cases w.high <;> simp

theorem mem_lows :
    w ∈ lows S ↔ w.high = false ∧ 0 ≤ w.depth ∧ w.depth ≤ 2*R S := mem_side

theorem mem_highs :
    w ∈ highs S ↔ w.high = true ∧ -4*a0 S ≤ w.depth ∧ w.depth ≤ 2*R S := mem_side

theorem mem_outputs :
    w ∈ outputs S ↔ (if w.high then -4*a0 S else 0) ≤ w.depth ∧ w.depth ≤ 2*R S := by
  simp only [outputs,mem_append,mem_lows,mem_highs]
  cases w.high <;> simp

theorem inputs_length (a : Large S) :
    ((inputs S).length : ℤ) = 2*(2*R S+1+2*a0 S) := by
  have := a.room
  rw [inputs,length_append,side_length,side_length]
  omega

theorem lows_length (a : Large S) : ((lows S).length : ℤ) = 2*R S+1 := by
  have := a.room
  rw [lows,side_length]
  omega

theorem boundary_size (a : Large S) :
    ((inputs S).length : ℤ) + (lows S).length < 10*R S := by
  have := inputs_length a
  have := lows_length a
  have := a.room
  omega

theorem count_append (e : ℤ) (xs ys : List Slot) :
    countGrid e (xs ++ ys) = countGrid e xs + countGrid e ys := by
  simp [countGrid]

theorem count_perm (e : ℤ) (p : xs.Perm ys) : countGrid e xs = countGrid e ys :=
  (p.filter _).length_eq

theorem count_map {α : Type*} {us : List α} {f g : α → Slot} (e : ℤ)
    (same : ∀ u ∈ us, (f u).depth%2 = (g u).depth%2) :
    countGrid e (us.map f) = countGrid e (us.map g) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have eq : grid e (f u) = grid e (g u) := by rw [grid,grid,same u mem_cons_self]
    specialize ih fun x hx => same _ (mem_cons_of_mem u hx)
    unfold countGrid at *
    rw [map_cons,map_cons,filter_cons,filter_cons,eq]
    split <;> simp only [length_cons,ih]

theorem count_even (e : ℤ) (even : ∀ w ∈ xs, w.depth%2 = 0) :
    countGrid e xs = if e = 0 then xs.length else 0 := by
  unfold countGrid
  by_cases eq : e = 0
  · rw [if_pos eq,filter_eq_self.mpr fun w hw => by simp [grid,even w hw,eq]]
  · rw [if_neg eq,filter_eq_nil_iff.mpr fun w hw => by simp [grid,even w hw,Ne.symm eq],length_nil]

private def move (S : ℤ) (w : Slot) : Slot :=
  if w.high = false ∧ w.depth < 0 then ⟨true,w.depth-2*a0 S⟩ else w

private theorem moved (a : Large S) : ((inputs S).map (move S)).Perm (outputs S) := by
  have pos := a.room
  have nd : ((inputs S).map (move S)).Nodup := by
    refine (inputs_nodup _).map_on ?_
    intro x hx y hy eq
    rw [mem_inputs] at hx hy
    unfold move at eq
    split at eq <;> split at eq
    · simp only [Slot.mk.injEq,true_and] at eq
      cases x
      cases y
      simp only [Slot.mk.injEq] at *
      grind
    · subst y
      simp at hy
      omega
    · subst x
      simp at hx
      omega
    · exact eq
  apply (perm_ext_iff_of_nodup nd (outputs_nodup _)).mpr
  rintro ⟨b,i⟩
  rw [mem_map,mem_outputs]
  constructor
  · rintro ⟨⟨c,j⟩,h,g⟩
    rw [mem_inputs] at h
    cases b <;> cases c <;> simp [move] at g h ⊢ <;> first
      | omega
      | split at g <;> simp at g
        omega
  · intro h
    cases b
    · simp at h
      exact ⟨⟨false,i⟩,mem_inputs.mpr (by simp; omega),by simp [move,not_lt.mpr h.1]⟩
    · simp at h
      by_cases small : i < -2*a0 S
      · exact ⟨⟨false,i+2*a0 S⟩,mem_inputs.mpr (by simp; omega),
          by simp [move,show i+2*a0 S < 0 by omega]⟩
      · exact ⟨⟨true,i⟩,mem_inputs.mpr (by simp; omega),by simp [move]⟩

theorem grid_balance (a : Large S) (e : ℤ) :
    countGrid e (inputs S) = countGrid e (outputs S) := by
  have p := count_perm e (moved a)
  have q : countGrid e ((inputs S).map (move S)) = countGrid e ((inputs S).map id) := by
    refine count_map _ (fun w _ => ?_)
    unfold move
    split <;> simp only [id_eq]
    omega
  rw [map_id] at q
  exact q.symm.trans p

#print axioms grid_balance
#print axioms boundary_size

end Cut.Boundary
