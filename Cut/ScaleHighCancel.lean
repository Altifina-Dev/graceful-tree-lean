import Cut.ScaleHighActual

/-!
Earlier edges cancel entire half-unit entries. On the integer grid
each entry has one physical representative, so the lengths already
present and the remaining leaves fill the full physical interval.
-/

namespace Cut.ScaleHigh
open List

structure Realized (S : ℤ) (ds : List ℤ) : Prop where
  clean : ds.Nodup
  start : 0 ∈ ds
  next : 2 ∈ ds
  range : ∀ j ∈ ds, 0 ≤ j ∧ j ≤ 3*T S
  even : ∀ j ∈ ds, j%2 = 0

def cancel (rs : List Leaf) (ds : List ℤ) : List Leaf :=
  rs.filter (fun l => l.deficit ∉ ds)

variable {S P : ℤ} {ds : List ℤ} {rs : List Leaf} {ss : List Slot} {l : Leaf}

theorem mem_cancel : l ∈ cancel rs ds ↔ l ∈ rs ∧ l.deficit ∉ ds := by simp [cancel]

theorem cancel_sublist (rs : List Leaf) (ds : List ℤ) : cancel rs ds <+ rs := filter_sublist

theorem Realized.path (a : Large S) : Realized S [0,2] := by
  have big := a.big
  constructor <;> simp [T]
  omega

theorem Realized.singletons (e : Realized S ds) : ds.flatMap pack = ds.map (2*·) := by
  have aux (xs : List ℤ) (even : ∀ j ∈ xs, j%2 = 0) : xs.flatMap pack = xs.map (2*·) := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      rw [flatMap_cons,pack_single (even _ mem_cons_self),
        ih (fun i hi => even i (mem_cons_of_mem _ hi)),singleton_append,map_cons]
  exact aux ds e.even

theorem Plan.cancel_path (h : Plan S ss rs) : cancel rs [0,2] = rs := by
  refine filter_eq_self.mpr fun l hl => ?_
  have := mem_due.mp (h.valid l hl).1
  simp
  omega

theorem Plan.cancel_paid (h : Plan S ss rs) (e : Realized S ds) :
    ((cancel rs ds).map Leaf.deficit ++ ds).Perm (Finset.Icc 0 (3*T S)).toList := by
  have nd := (cancel_sublist rs ds).map Leaf.deficit
  have nd' := nd.nodup (h.paid.symm.nodup (Finset.nodup_toList _))
  have dis : Disjoint ((cancel rs ds).map Leaf.deficit) ds := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hj
    exact (mem_cancel.mp hl).2
  apply (perm_ext_iff_of_nodup (nodup_append.mpr ⟨nd',e.clean,fun _ ha _ hb eq =>
    dis ha (eq.symm ▸ hb)⟩)
    (Finset.nodup_toList _)).mpr
  intro j
  rw [mem_append,Finset.mem_toList,Finset.mem_Icc]
  constructor
  · rintro (hj|hj)
    · obtain ⟨l,hl,rfl⟩ := mem_map.mp hj
      have := mem_due.mp (h.valid l (mem_cancel.mp hl).1).1
      omega
    · exact e.range j hj
  · intro hj
    by_cases hit : j ∈ ds
    · exact .inr hit
    have x : j ≠ 0 := by rintro rfl; exact hit e.start
    have y : j ≠ 2 := by rintro rfl; exact hit e.next
    have due' : j ∈ (due S).toList := Finset.mem_toList.mpr (mem_due.mpr (by omega))
    obtain ⟨l,hl,rfl⟩ := mem_map.mp (h.paid.mem_iff.mpr due')
    exact .inl (mem_map_of_mem (mem_cancel.mpr ⟨hl,hit⟩))

theorem Plan.cancel_expanded (h : Plan S ss rs) (e : Realized S ds) :
    (((cancel rs ds).flatMap Leaf.expand).map Leaf.deficit ++ ds.map (2*·)).Perm
      (Finset.Icc 0 (6*T S)).toList := by
  have p := (h.cancel_paid e).flatMap_right pack
  rw [flatMap_append,e.singletons] at p
  have q := pack_interval (i := 0) (j := 3*T S) (by decide) (by unfold T; omega)
  rw [show (2:ℤ)*0 = 0 by rfl,show 2*(3*T S) = 6*T S by omega] at q
  rw [expanded_deficits]
  exact p.trans q

theorem Plan.actual_payments (h : Plan S ss rs) :
    ((rs.flatMap Leaf.expand).map Leaf.deficit ++ [0,4]).Perm
      (Finset.Icc 0 (6*T S)).toList := by
  have p := h.cancel_expanded (Realized.path h.large)
  rw [h.cancel_path] at p
  exact p

theorem reflect_interval (P d : ℤ) :
    ((Finset.Icc 0 d).toList.map (P-·)).Perm (Finset.Icc (P-d) P).toList := by
  refine (perm_ext_iff_of_nodup ((Finset.nodup_toList _).map
    (fun _ _ h => sub_right_injective h)) (Finset.nodup_toList _)).mpr ?_
  intro j
  rw [mem_map,Finset.mem_toList,Finset.mem_Icc]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rw [Finset.mem_toList,Finset.mem_Icc] at hk
    change P-d ≤ P-k ∧ P-k ≤ P
    omega
  · intro le
    exact ⟨P-j,Finset.mem_toList.mpr (Finset.mem_Icc.mpr (by omega)),sub_sub_cancel _ _⟩

theorem Plan.cancel_lengths (h : Plan S ss rs) (e : Realized S ds) (room : 6*T S ≤ P) :
    (((cancel rs ds).flatMap Leaf.expand).map (Leaf.pay P) ++ ds.map (fun d => P-2*d)).Perm
      (Finset.Icc (P-6*T S) P).toList := by
  have p := (h.cancel_expanded e).map (P-·)
  rw [map_append,map_map,map_map] at p
  rw [map_congr_left (f := Leaf.pay P) (g := (P-·) ∘ Leaf.deficit)
    (fun _ hl => h.actual_pay (cancel_sublist rs ds) room hl)]
  exact p.trans (reflect_interval _ _)

#print axioms Plan.cancel_paid
#print axioms Plan.actual_payments
#print axioms Plan.cancel_lengths

end Cut.ScaleHigh
