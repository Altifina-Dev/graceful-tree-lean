import Cut.BoundaryStock

/-!
Numerical exterior completion. The two grids use the same smaller
tree and the same payments. A pair of permutations for the tree
columns is sufficient, irrespective of how its vertices are listed.
-/

namespace Cut.Boundary
open ScaleHigh BalanceDepth Piles List

variable {V C : Type*} [Fintype V] {f : Frame V C} {S P : ℤ} {n W : ℕ} {t : V → ℤ}
  {xs ss : List Slot} {ys ds : List ℤ} {rows : List Leaf} {ts : List Task}
  {eligible : ℤ → Prop} {zs : Bool → List Slot} {free : Bool → Bool → List Slot}

structure Interior (f : Frame V C) (t : V → ℤ) (S : ℤ) (W : ℕ)
    (zs : Bool → List Slot) (free : Bool → Bool → List Slot) : Prop where
  range : ∀ x, t x%2 = 0 ∧ 4*R S < t x ∧ t x < 2*W
  union : (zs false ++ zs true).Perm (strip S W)
  cover : ∀ i e, (f.used t (i,e) ++ free i e).Perm (zs e)
  strips : ∀ e, Reverse.Strip (2*R S) (4*W) (parity e) (mu S).toNat
    (free true e) (free false e)

theorem Interior.perm (h : Interior f t S W zs free) (i : Bool) :
    ((f.used t (i,false) ++ f.used t (i,true)) ++ (free i false ++ free i true)).Perm
      (strip S W) := combined_strip free h.union h.cover i

theorem Interior.unique (h : Interior f t S W zs free) : Function.Injective t :=
  unique_placement (h.perm true)

theorem Interior.reverse (h : Interior f t S W zs free) (a : Large S)
    (sp : Space n W P S) (par : Parents eligible P S ss f t) :
    ∃ qs, Charges eligible (2*(4*Reverse.budget W (mu S).toNat)) qs ∧
      ∀ i, (qs.map (read i)).Perm (column P S i (free i false ++ free i true)) := by
  have := a.mu_min
  have := a.room
  have low : 0 ≤ 2*R S := by omega
  obtain ⟨ls,p,_⟩ := Reverse.both (h.strips false) (h.strips true) low (by omega)
  have apart := sp.donors a
  rw [Int.toNat_of_nonneg (show 0 ≤ mu S by omega)] at p apart
  refine ⟨_,reverse_charge p apart par.donors,?_⟩
  have bounds (w : Slot) (hw : w ∈ free false false ++ free false true) :
      0 < w.depth ∧ w.depth < 2*Q0 P S := by
    have := mem_strip.mp ((h.perm false).subset (mem_append_right _ hw))
    have := sp.room
    omega
  intro i
  have q := reverse_paid p bounds i
  cases i <;> exact q

theorem complete (plan : Plan S ss rows) (p : Filling S xs ys ds (cancel rows ds) ts)
    (a : AttachedTo f S xs ts) (sp : Space n W P S) (h : Interior f t S W zs free)
    (par : Parents eligible P S ss f t) :
    ∃ ps, Charges eligible (limit S W) ps ∧
      ∀ i, (column P S i (treeSlots S xs ys ds f t i) ++ ps.map (read i) ++
        (central P S W i).toList).Perm (line n) := by
  have sub := cancel_sublist rows ds
  have hi := high_charge plan sp.high sub par.zero par.suppliers
  have jobs := task_charge p a h.unique par.tasks
  obtain ⟨qs,b,paid⟩ := h.reverse plan.large sp par
  have charges := ((hi.append jobs).append b).append (tail_charge par.zero ((n:ℤ)-1))
  refine ⟨_,charges,?_⟩
  intro i
  have room (x : V) : 4*R S < t x ∧ t x + 2*R S < 2*Q0 P S := by
    have := h.range x
    have := sp.room
    omega
  have q := (high_paid plan sp.high sub i).append
    (task_paid p a (fun x => (h.range x).1) room i)
  have j := (q.append_left _).trans (p.split_columns a t P i)
  have k := j.append (paid i)
  rw [append_assoc,append_assoc (column P S i (ends S i)),
    ← column_append (xs := f.used t (i,false) ++ f.used t (i,true))] at k
  have l := k.trans ((column_perm P S i (h.perm i)).append_left _)
  rw [map_append,map_append,map_append,← append_assoc (column P S i (treeSlots S xs ys ds f t i))]
  exact sp.finish p.large l

theorem exterior (plan : Plan S ss rows) (p : Filling S xs ys ds (cancel rows ds) ts)
    (a : AttachedTo f S xs ts) (sp : Space n W P S) (h : Interior f t S W zs free)
    (par : Parents eligible P S ss f t) {labels values : List ℤ}
    (ltree : labels.Perm (column P S true (treeSlots S xs ys ds f t true)))
    (vtree : values.Perm (column P S false (treeSlots S xs ys ds f t false))) :
    ∃ ps, Charges eligible (limit S W) ps ∧
      (labels ++ ps.map Prod.snd ++
        (Finset.Icc (4*a0 S+(8*W : ℕ)) (4*a0 S+4*Q0 P S-(8*W : ℕ))).toList).Perm (line n) ∧
      (values ++ ps.map fee ++
        (Finset.Icc ((8*W : ℕ) : ℤ) (4*Q0 P S-(8*W : ℕ))).toList).Perm (line n) := by
  obtain ⟨ps,c,both⟩ := complete plan p a sp h par
  refine ⟨ps,c,?_,?_⟩
  · exact ((ltree.append_right _).append_right _).trans (both true)
  · have q := both false
    simp only [central,Bool.false_eq_true,↓reduceIte,zero_add] at q
    exact ((vtree.append_right _).append_right _).trans q

#print axioms Interior.reverse
#print axioms complete
#print axioms exterior

end Cut.Boundary
