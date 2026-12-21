import Cut.MixRepairTags

/-!
Index each designated row by its one designation. A new row uses
distinct designations and hence opens distinct ordinary rows. Each
of those rows contributes all its entries except the designation.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

def rest (path : Bool) (z : Port) (f : Pot) := (ports path f).erase z
def exposed (path : Bool) (owner : Port → Pot) (tickets : List Port) :=
  tickets.flatMap (fun z => rest path z (owner z))

def Own (path : Bool) (owner : Port → Pot) (pool : List Port) :=
  ∀ z ∈ pool, z ∈ ports path (owner z)

variable {path : Bool} {z : Port} {f : Pot} {owner : Port → Pot} {pool tickets : List Port}

theorem mem_rest {x : Port} : z ∈ rest path x f ↔ z ∈ ports path f ∧ z ≠ x := by
  rw [rest,(ports_nd path f).mem_erase_iff]
  tauto

theorem rest_size (h : z ∈ ports path f) : (rest path z f).length ≤ 5 := by
  have p := (perm_cons_erase h).length_eq
  have n : (ports path f).length ≤ 6 := by rw [ports,length_map]; exact edges_le _
  rw [length_cons] at p
  unfold rest
  omega

theorem rest_unique (path : Bool) (z : Port) (f : Pot) : (rest path z f).Nodup :=
  (ports_nd _ _).erase _

theorem Own.sub (h : Own path owner pool) (sub : tickets ⊆ pool) :
    Own path owner tickets := fun _ hz => h _ (sub hz)

theorem Own.size (h : Own path owner tickets) :
    (exposed path owner tickets).length ≤ 5*tickets.length := by
  unfold exposed
  induction tickets with
  | nil => simp
  | cons z zs ih =>
    rw [flatMap_cons,length_append,length_cons]
    have := rest_size (h z mem_cons_self)
    specialize ih (h.sub (subset_cons_of_subset _ (Subset.refl _)))
    omega

theorem Own.split (h : Own path owner tickets) :
    (contents path (tickets.map owner)).Perm (tickets ++ exposed path owner tickets) := by
  have local_perm :
      (contents path (tickets.map owner)).Perm
        (tickets.flatMap (fun z => [z] ++ rest path z (owner z))) := by
    rw [contents,flatMap_map]
    exact Perm.flatMap_left _ (fun z hz => perm_cons_erase (h z hz))
  have g := (flatMap_append_perm tickets (fun z => [z])
    (fun z => rest path z (owner z))).symm
  rw [← map_eq_flatMap,show (fun z : Port => z) = id by rfl,map_id] at g
  exact local_perm.trans g

theorem take_tickets (clean : tickets.Nodup) (sub : tickets ⊆ pool) :
    ∃ left, pool.Perm (tickets ++ left) := by
  obtain ⟨z,p,hz⟩ := subperm_iff.mp (subperm_of_subset clean sub)
  obtain ⟨left,q⟩ := hz.exists_perm_append
  exact ⟨left,p.symm.trans q⟩

theorem open_row (h : Own path owner pool)
    (through : z ∈ ports path f) (can : rest path z f ⊆ pool) :
    ∃ left, pool.Perm (rest path z f ++ left) ∧
      (z :: contents path (pool.map owner)).Perm
        (ports path f ++ (exposed path owner (rest path z f) ++ contents path (left.map owner))) := by
  obtain ⟨left,p⟩ := take_tickets (rest_unique _ _ _) can
  refine ⟨left,p,?_⟩
  have split := (p.map owner).flatMap_right (ports path)
  rw [map_append,flatMap_append] at split
  refine (split.cons z).trans ?_
  refine (((h.sub can).split.append_right _).cons z).trans ?_
  rw [append_assoc,← cons_append]
  exact (perm_cons_erase through).symm.append_right _

#print axioms open_row
#print axioms Own.size

end Cut.MixRepair
