import Cut.BoundaryExterior

/-!
Numerical entries of the smaller tree. The formulas use only the
closed columns, the new vertex labels, and ordinary differences to
known neighbors or along the internal edges.
-/

namespace Cut.Boundary
open ScaleHigh BalanceDepth Piles List

variable {V C : Type*}

def labelAt (P S : ℤ) (t : V → ℤ) (x : V) := 4*b0 P S-2*t x

def knownFee (P S : ℤ) (t : V → ℤ) (x : V) (w : Slot) :=
  |labelAt P S t x-2*coord P S true w|

def internalFee (P S : ℤ) (t : V → ℤ) (xy : V × V) :=
  |labelAt P S t xy.1-labelAt P S t xy.2|

variable [Fintype V]

noncomputable def treeLabels (P S : ℤ) (xs : List Slot) (t : V → ℤ) :=
  xs.map (fun w => 2*w.label (2*P)) ++ (vertices V).map (labelAt P S t)

noncomputable def treeValues (P S : ℤ) (ys ds : List ℤ) (f : Frame V C) (t : V → ℤ) :=
  (ys.map (2*·) ++ ds.map (fun d => 4*P-2*d)) ++
    ((vertices V).flatMap (fun x => (f.old x).toList.map (knownFee P S t x)) ++
      f.edges.map (internalFee P S t))

variable {f : Frame V C} {S P : ℤ} {n W : ℕ} {t : V → ℤ}
  {xs : List Slot} {ys ds : List ℤ} {rs : List Leaf} {ts : List Task}
  {zs : Bool → List Slot} {free : Bool → Bool → List Slot}

theorem labels_column (p : Filling S xs ys ds rs ts)
    (h : Interior f t S W zs free) (P : ℤ) :
    column P S true (treeSlots S xs ys ds f t true) = treeLabels P S xs t := by
  simp only [treeSlots,closedSlots,↓reduceIte,outside,ordinaryEntries,append_nil,treeLabels,
    column_append]
  congr 1
  · rw [column_even _ _ _ (fun w hw => (p.known w hw).1),map_map]
    exact map_congr_left (fun w _ => congrArg (2*·) (relative_label S P w))
  · have even (w : Slot) (hw : w ∈ (vertices V).map (fun x => Slot.mk true (t x))) :
        w.depth%2 = 0 := by
      obtain ⟨x,_,rfl⟩ := mem_map.mp hw
      exact (h.range x).1
    rw [column_even _ _ _ even,map_map]
    apply map_congr_left
    intro x _
    simp [labelAt,coord,b0,Q0,Slot.label]
    omega

private theorem closed_column (p : Filling S xs ys ds rs ts) (P : ℤ) :
    column P S false (closedSlots S xs ys ds false) =
      ys.map (2*·) ++ ds.map (fun d => 4*P-2*d) := by
  simp only [closedSlots,Bool.false_eq_true,↓reduceIte,column_append]
  congr 1
  · have even (w : Slot) (hw : w ∈ ys.map short) : w.depth%2 = 0 := by
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
      exact p.closed.ys_even j hj
    rw [column_even _ _ _ even,map_map]
    apply map_congr_left
    intro j _
    simp [coord,short_label]
  · have even (w : Slot) (hw : w ∈ ds.map (long S)) : w.depth%2 = 0 := by
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
      have := p.closed.realized.even j hj
      simp only [long]
      omega
    rw [column_even _ _ _ even,map_map]
    apply map_congr_left
    intro j _
    simp [coord,long_label]
    omega

private theorem internal_column (h : Interior f t S W zs free) (P : ℤ) :
    column P S false (internalEntries f t) = f.edges.map (internalFee P S t) := by
  have even (w : Slot) (hw : w ∈ internalEntries f t) : w.depth%2 = 0 := by
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_map.mp hw
    have := (h.range x).1
    have := (h.range y).1
    simp only [abs_eq_max_neg]
    omega
  rw [column_even _ _ _ even,internalEntries,map_map]
  apply map_congr_left
  intro xy _
  simp [coord,Slot.label,internalFee,labelAt,abs_eq_max_neg]
  omega

private theorem old_column (p : Filling S xs ys ds rs ts) (a : AttachedTo f S xs ts)
    (h : Interior f t S W zs free) (sp : Space n W P S) (vs : List V) :
    column P S false (vs.flatMap (oldEntries f t)) =
      vs.flatMap (fun x => (f.old x).toList.map (knownFee P S t x)) := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    rw [flatMap_cons,column_append,flatMap_cons,ih]
    congr 1
    cases eq : f.old x with
    | none => simp [oldEntries,eq,column]
    | some w =>
      have hw := p.known w (a.old x w eq)
      have := sp.room
      have := sp.wide
      have := h.range x
      have le := abs_le.mp hw.2
      have e : ((Row.closed x w).entry t).depth%2 = 0 := by
        simp only [Row.closed,Row.entry]
        split <;> omega
      simp only [oldEntries,eq,Option.toList_some,map_cons,map_nil]
      rw [column_even _ _ _ (fun y hy => (mem_singleton.mp hy).symm ▸ e)]
      cases b : w.high <;>
        simp [Row.closed,Row.entry,b,coord,Slot.label,knownFee,labelAt,b0,Q0,abs_eq_max_neg] <;>
          unfold Q0 at * <;> omega

theorem values_column (p : Filling S xs ys ds rs ts) (a : AttachedTo f S xs ts)
    (h : Interior f t S W zs free) (sp : Space n W P S) :
    column P S false (treeSlots S xs ys ds f t false) = treeValues P S ys ds f t := by
  rw [treeSlots,column_append,closed_column p,outside,column_append]
  simp only [ordinaryEntries,Bool.false_eq_true,↓reduceIte]
  rw [internal_column h,old_column p a h sp,treeValues]

#print axioms labels_column
#print axioms values_column

end Cut.Boundary
