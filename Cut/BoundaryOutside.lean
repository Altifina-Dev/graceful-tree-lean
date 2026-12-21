import Cut.BoundaryPayTask

/-!
Split each lane into the ordinary entries of the smaller tree and
the extra entries for boundary tasks. A task contributes its known
endpoint on one list and its interior mate on the other.
-/

namespace Cut.Boundary
open ScaleHigh BalanceDepth List

variable {V C : Type*}

theorem interleave {α : Type*} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [append_assoc] using (perm_append_comm_assoc b c d).append_left a

def selected (t : V → ℤ) (i : Bool) (rs : List (Row V)) :=
  (rs.filter (fun r => r.lane.1 == i)).map (Row.entry t)

def oldEntries (f : Frame V C) (t : V → ℤ) (x : V) :=
  (f.old x).toList.map (fun w => (Row.closed x w).entry t)

def ordinaryEntries (f : Frame V C) (t : V → ℤ) (i : Bool) (vs : List V) :=
  if i then vs.map (fun x => Slot.mk true (t x)) else vs.flatMap (oldEntries f t)

def internalEntries (f : Frame V C) (t : V → ℤ) :=
  f.edges.map (fun xy => Slot.mk false |t xy.1-t xy.2|)

noncomputable def outside [Fintype V] (f : Frame V C) (t : V → ℤ) (i : Bool) :=
  ordinaryEntries f t i (vertices V) ++ (if i then [] else internalEntries f t)

def mates (t : V → ℤ) (i : Bool) (zs : List (V × Task)) :=
  (zs.filter (fun z => !z.2.isInput == i)).map (fun z => z.2.mate (t z.1))

variable {f : Frame V C} {S : ℤ} {t : V → ℤ} {xs : List Slot} {ys ds : List ℤ}
  {rs : List Leaf} {ts : List Task}

theorem task_parts (t : V → ℤ) (i : Bool) (zs : List (V × Task)) :
    (zs.map (taskSlot t i)).Perm (requests (zs.map Prod.snd) i ++ mates t i zs) := by
  have p := (filter_append_perm (fun z : V × Task => z.2.isInput == i) zs).symm.map
    (taskSlot t i)
  rw [map_append] at p
  refine p.trans (Perm.of_eq ?_)
  rw [requests,filter_map,map_map,mates]
  have eq : (fun z : V × Task => !(z.2.isInput == i)) = (fun z => !z.2.isInput == i) := by
    funext z
    cases z.2.isInput <;> cases i <;> rfl
  rw [eq]
  congr 1
  · apply map_congr_left
    intro z hz
    have := (mem_filter.mp hz).2
    simp only [beq_iff_eq] at this
    simp only [taskSlot,Task.link,this,Function.comp_apply]
    cases i <;> rfl
  · apply map_congr_left
    intro z hz
    have := (mem_filter.mp hz).2
    cases side : z.2.isInput <;> cases i <;> simp [side,taskSlot,Task.link] at this ⊢

theorem selected_append (t : V → ℤ) (i : Bool) (us vs : List (Row V)) :
    selected t i (us ++ vs) = selected t i us ++ selected t i vs := by
  simp [selected]

theorem selected_singles (f : Frame V C) (t : V → ℤ) (i : Bool) (vs : List V) :
    (selected t i (vs.flatMap f.singles)).Perm
      (ordinaryEntries f t i vs ++ mates t i (placed f vs)) := by
  induction vs with
  | nil => cases i <;> exact Perm.refl _
  | cons x vs ih =>
    let front := (f.task x).toList.map (Prod.mk x)
    have one : selected t i (f.singles x) =
        ordinaryEntries f t i [x] ++ mates t i front := by
      cases ht : f.task x with
      | none =>
        cases i <;> cases ho : f.old x <;>
          simp [Frame.singles,selected,Row.site,Row.closed,Row.lane,Row.entry,ordinaryEntries,
            oldEntries,mates,front,ht,ho]
      | some u =>
        cases u <;> cases i <;> cases ho : f.old x <;>
        simp [Frame.singles,selected,Row.site,Row.closed,Row.lane,Row.entry,ordinaryEntries,
          oldEntries,mates,front,Row.mate,Task.mate,Task.isInput,ht,ho,sub_eq_add_neg]
    have split : placed f (x::vs) = front ++ placed f vs := by
      simp only [placed,flatMap_cons,front]
    have apps : mates t i (front ++ placed f vs) = mates t i front ++ mates t i (placed f vs) := by
      simp [mates]
    have parts : ordinaryEntries f t i (x::vs) =
        ordinaryEntries f t i [x] ++ ordinaryEntries f t i vs := by
      cases i <;> simp [ordinaryEntries]
    rw [flatMap_cons,selected_append,one,split,apps,parts]
    exact (ih.append_left _).trans (interleave ..)

theorem selected_internal (f : Frame V C) (t : V → ℤ) (i : Bool) :
    selected t i (f.edges.map (fun p => Row.internal p.1 p.2)) =
      if i then [] else internalEntries f t := by
  cases i <;> simp [selected,internalEntries,filter_map,Function.comp_def,Row.lane,Row.entry]

variable [Fintype V]

theorem selected_parts (f : Frame V C) (t : V → ℤ) (i : Bool) :
    (selected t i f.rows).Perm (outside f t i ++ mates t i (placed f (vertices V))) := by
  change (selected t i ((vertices V).flatMap f.singles ++
    f.edges.map (fun p => Row.internal p.1 p.2))).Perm _
  rw [selected_append,selected_internal,outside]
  refine ((selected_singles ..).append_right _).trans ?_
  simp only [append_assoc]
  exact perm_append_comm.append_left _

theorem used_parts (f : Frame V C) (t : V → ℤ) (i : Bool) :
    (f.used t (i,false) ++ f.used t (i,true)).Perm
      (outside f t i ++ mates t i (placed f (vertices V))) := by
  refine Perm.trans ?_ (selected_parts f t i)
  have p := filter_append_perm (fun r : Row V => !r.lane.2)
    (f.rows.filter (fun r => r.lane.1 == i))
  rw [filter_filter,filter_filter] at p
  have eq0 : (fun r : Row V => !r.lane.2 && (r.lane.1 == i)) = (fun r => r.lane == (i,false)) := by
    funext r
    obtain ⟨x,y,h⟩ : ∃ x y, r.lane = (x,y) := ⟨_,_,rfl⟩
    rw [h]
    cases x <;> cases y <;> cases i <;> rfl
  have eq1 : (fun r : Row V => !!r.lane.2 && (r.lane.1 == i)) = (fun r => r.lane == (i,true)) := by
    funext r
    obtain ⟨x,y,h⟩ : ∃ x y, r.lane = (x,y) := ⟨_,_,rfl⟩
    rw [h]
    cases x <;> cases y <;> cases i <;> rfl
  rw [eq0,eq1] at p
  simpa only [map_append] using p.map (Row.entry t)

#print axioms task_parts
#print axioms used_parts

end Cut.Boundary
