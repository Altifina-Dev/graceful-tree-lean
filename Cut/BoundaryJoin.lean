import Cut.BoundaryOutside

/-!
The same regrouping serves labels and lengths. It moves the outside
tree entries next to the task mates and the closed entries next to
the task endpoints and surviving high payments.
-/

namespace Cut.Boundary
open ScaleHigh BalanceDepth Piles List

def closedSlots (S : ℤ) (xs : List Slot) (ys ds : List ℤ) (i : Bool) :=
  if i then xs.map (relative S) else ys.map short ++ ds.map (long S)

variable {V C : Type*} [Fintype V] {f : Frame V C} {S P : ℤ} {t : V → ℤ}
  {xs : List Slot} {ys ds : List ℤ} {rs : List Leaf} {ts : List Task}

noncomputable def treeSlots (S : ℤ) (xs : List Slot) (ys ds : List ℤ)
    (f : Frame V C) (t : V → ℤ) (i : Bool) :=
  closedSlots S xs ys ds i ++ outside f t i

theorem Filling.ends (p : Filling S xs ys ds rs ts) (i : Bool) :
    (requests ts i ++ (closedSlots S xs ys ds i ++ highSlots S rs i)).Perm (Boundary.ends S i) := by
  cases i
  · refine Perm.trans ?_ p.lengths
    simp only [closedSlots,highSlots,Bool.false_eq_true,↓reduceIte,append_assoc]
    exact (perm_append_comm.append_left _).append_left _
  · exact p.labels

private theorem regroup {α : Type*} (a b c d e : List α) :
    ((a ++ b) ++ (c ++ (d ++ e))).Perm ((d ++ (a ++ c)) ++ (b ++ e)) := by
  refine (interleave a b c (d ++ e)).trans ?_
  refine ((perm_append_comm_assoc b d e).append_left (a ++ c)).trans ?_
  simpa only [append_assoc] using perm_append_comm_assoc (a ++ c) d (b ++ e)

theorem Filling.split (p : Filling S xs ys ds rs ts) (a : AttachedTo f S xs ts)
    (t : V → ℤ) (i : Bool) :
    (treeSlots S xs ys ds f t i ++
      (highSlots S rs i ++ (placed f (vertices V)).map (taskSlot t i))).Perm
      (Boundary.ends S i ++ (f.used t (i,false) ++ f.used t (i,true))) := by
  have req : (requests ((placed f (vertices V)).map Prod.snd) i).Perm (requests ts i) := by
    rw [placed_tasks]
    exact (a.tasks.filter _).map _
  have parts := (task_parts t i (placed f (vertices V))).trans (req.append_right _)
  exact ((parts.append_left _).append_left _).trans ((regroup ..).trans
    ((p.ends i).append (used_parts f t i).symm))

theorem Filling.split_columns (p : Filling S xs ys ds rs ts) (a : AttachedTo f S xs ts)
    (t : V → ℤ) (P : ℤ) (i : Bool) :
    (column P S i (treeSlots S xs ys ds f t i) ++
      (column P S i (highSlots S rs i) ++
       column P S i ((placed f (vertices V)).map (taskSlot t i)))).Perm
      (column P S i (Boundary.ends S i) ++
       column P S i (f.used t (i,false) ++ f.used t (i,true))) := by
  rw [← column_append,← column_append,← column_append]
  exact column_perm _ _ _ (p.split a t i)

theorem combined_strip {W : ℕ} {zs : Bool → List Slot} (free : Bool → Bool → List Slot)
    (union : (zs false ++ zs true).Perm (strip S W))
    (cover : ∀ i e, (f.used t (i,e) ++ free i e).Perm (zs e)) (i : Bool) :
    ((f.used t (i,false) ++ f.used t (i,true)) ++ (free i false ++ free i true)).Perm
      (strip S W) := by
  exact (interleave ..).trans (((cover i false).append (cover i true)).trans union)

theorem unique_placement {W : ℕ} {us : List Slot}
    (cover : ((f.used t (true,false) ++ f.used t (true,true)) ++ us).Perm (strip S W)) :
    Function.Injective t := by
  have nd := (nodup_append.mp (cover.symm.nodup (strip_nodup S W))).1
  have h := (nodup_append.mp ((used_parts f t true).nodup nd)).1
  have s : ((vertices V).map (fun x => Slot.mk true (t x))).Nodup := by
    simpa [outside,ordinaryEntries] using h
  intro x y eq
  exact inj_on_of_nodup_map s (mem_vertices x) (mem_vertices y) (by simp [eq])

#print axioms Filling.split_columns
#print axioms unique_placement

end Cut.Boundary
