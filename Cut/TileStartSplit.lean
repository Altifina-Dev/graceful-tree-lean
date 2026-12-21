import Cut.TileStart
import Mathlib.Algebra.Order.Ring.Abs

/-! Discard the rows meeting a missing target. Each column accounts
for at most cap discards. Moving up to q further rows out of the
matching leaves at least q terminals per column. -/

namespace Cut.Tiles
open List

variable {r cap G q : ℕ} {D : Columns} {L A B : List Row}

theorem Distinct.front (hd : Distinct L) (perm : L.Perm (A ++ B)) : Distinct A := by
  intro i
  have p := perm.map (col i)
  rw [map_append] at p
  exact (nodup_append.mp (p.nodup (hd i))).1

private theorem trim_one (input : Targets r cap D) (hd : Distinct L)
    (bound : ∀ a ∈ L, ∀ i, |col i a| ≤ (r : ℤ)) (i : Fin 3) :
    ∃ U V : List Row, L.Perm (U ++ V) ∧ U.map (col i) ⊆ D i ∧ V.length ≤ cap := by
  let f := fun a => decide (col i a ∈ D i)
  let U := L.filter f
  let V := L.filter (fun a => !f a)
  have hc := input.centered i
  have free : ∀ a ∈ V, col i a ∉ D i := by
    intro a ha
    simpa [f] using (mem_filter.mp ha).2
  have distinct : (V.map (col i)).Nodup :=
    (hd i).sublist ((filter_sublist ..).map (col i))
  have ok : Exchange.Centered r (V.map (col i) ++ D i) := by
    refine ⟨distinct.append hc.1 ?_,?_⟩
    · intro t ht
      obtain ⟨a,ha,rfl⟩ := mem_map.mp ht
      exact free a ha
    · intro t ht
      rcases mem_append.mp ht with hv | ha
      · obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
        exact abs_le.mp (bound a (mem_filter.mp ha).1 i)
      · exact hc.2 _ ha
  have size := centered_length ok
  rw [length_append,length_map,input.length i] at size
  refine ⟨U,V,(filter_append_perm f L).symm,?_,by have := input.enough; omega⟩
  intro t ht
  obtain ⟨a,ha,rfl⟩ := mem_map.mp ht
  exact of_decide_eq_true (mem_filter.mp ha).2

private theorem trim_many (input : Targets r cap D) (hd : Distinct L)
    (bound : ∀ a ∈ L, ∀ i, |col i a| ≤ (r : ℤ)) (cs : List (Fin 3)) :
    ∃ A B : List Row, L.Perm (A ++ B) ∧
      (∀ i ∈ cs, A.map (col i) ⊆ D i) ∧ B.length ≤ cs.length*cap := by
  induction cs with
  | nil => exact ⟨L,[],by simp,by simp,by simp⟩
  | cons i cs ih =>
    obtain ⟨A,B,p,sub,small⟩ := ih
    obtain ⟨U,V,e,cover,cost⟩ := trim_one input (hd.front p)
      (fun a ha => bound a (p.mem_iff.mpr (mem_append_left _ ha))) i
    refine ⟨U,V ++ B,?_,?_,?_⟩
    · rw [← append_assoc]
      exact p.trans (e.append_right _)
    · intro j hj
      rcases mem_cons.mp hj with rfl | hj
      · exact cover
      · exact fun _ hx => sub j hj ((e.map (col j)).mem_iff.mpr
          (by rw [map_append]; exact mem_append_left _ hx))
    · rw [length_cons,Nat.succ_mul,length_append]
      omega

/-- All the dropped rows are accounted for in the permutation.
The parameter q can be chosen to meet the minimum batch size. -/
theorem start (input : Targets r cap D) (hd : Distinct L)
    (bound : ∀ a ∈ L, ∀ i, |col i a| ≤ (r : ℤ))
    (dense : 2*r+1 ≤ L.length+G) (hq : q ≤ (D 0).length) :
    ∃ (alive deleted : List Row) (term : Columns),
      L.Perm (alive ++ deleted) ∧ deleted.length ≤ 3*cap+q ∧
      (∀ i, (D i).Perm (term i ++ alive.map (col i))) ∧
      ∀ i, q ≤ (term i).length ∧ (term i).length ≤ G+3*cap+q := by
  obtain ⟨A,B,p,sub,small⟩ := trim_many input hd bound [0,1,2]
  change B.length ≤ 3*cap at small
  have sub' (i : Fin 3) : A.map (col i) ⊆ D i := by
    apply sub
    rcases col_cases i with rfl | rfl | rfl <;> decide
  let alive := A.drop q
  let deleted := A.take q ++ B
  have e : L.Perm (alive ++ deleted) := by
    unfold alive deleted
    rw [← append_assoc]
    exact p.trans (((Perm.of_eq (take_append_drop q A).symm).trans
      perm_append_comm).append_right B)
  have cost : deleted.length ≤ 3*cap+q := by
    unfold deleted
    rw [length_append,length_take]
    omega
  have rem (i : Fin 3) : ∃ t, (D i).Perm (t ++ alive.map (col i)) := by
    have incl : alive.map (col i) ⊆ D i :=
      fun _ hx => sub' i (map_subset (col i) (drop_subset q A) hx)
    obtain ⟨s,hp,hs⟩ := subperm_of_subset (hd.front e i) incl
    obtain ⟨t,ht⟩ := hs.exists_perm_append
    exact ⟨t,(ht.trans (hp.append_right t)).trans perm_append_comm⟩
  choose term cover using rem
  refine ⟨alive,deleted,term,e,cost,cover,?_⟩
  intro i
  have sz := (cover i).length_eq
  rw [length_append,length_map] at sz
  have pre := (subperm_of_subset (hd.front p i) (sub' i)).length_le
  rw [length_map] at pre
  have post := e.length_eq
  rw [length_append] at post
  have len : alive.length = A.length-q := length_drop
  have hi := centered_length (input.centered i)
  have := input.length i
  omega

theorem start_two (input : Targets r cap D) (hd : Distinct L)
    (bound : ∀ a ∈ L, ∀ i, |col i a| ≤ (r : ℤ))
    (dense : 2*r+1 ≤ L.length+G) (hq : 2 ≤ (D 0).length) :
    ∃ (alive deleted : List Row) (term : Columns),
      L.Perm (alive ++ deleted) ∧ deleted.length ≤ 3*cap+2 ∧
      (∀ i, (D i).Perm (term i ++ alive.map (col i))) ∧
      ∀ i, 2 ≤ (term i).length ∧ (term i).length ≤ G+3*cap+2 :=
  start input hd bound dense hq

#print axioms start
#print axioms start_two

end Cut.Tiles
