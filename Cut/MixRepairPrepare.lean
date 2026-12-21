import Cut.MixRepairAssign

/-!
For each omitted physical asset form one new row through it,
using only designated entries of as yet unopened rows. Already
chosen tickets are excluded. The new omissions have the fixed
gap and fit every applicable column.
-/

namespace Cut.MixRepair
open Rotation List

structure FirstRow (path : Bool) (M : ℤ) (a : Asset) (u : Row) (ts : List Port) : Prop where
  use : (u.assets path).Perm (a :: ts.map (actual path M))
  unique : ts.Nodup
  size : ∀ z ∈ ts, 100*|z.2| ≤ 49*M

def FirstChoices (path : Bool) (M : ℤ) (pool : List Port) (n : ℕ) :=
  ∀ a : Asset, a.Allowed path M → ∀ banned : List Port, banned.length ≤ n →
    ∃ u ts, FirstRow path M a u ts ∧ ts ⊆ pool ∧ ts.Disjoint banned

def ordinaryAssets (path : Bool) (M : ℤ) (owner : Port → Pot) (tickets : List Port) :=
  inventory path ((tickets.map owner).map (realize path M))

variable {path : Bool} {M K : ℤ} {owner : Port → Pot} {pool ts us vs : List Port}
  {a : Asset} {u : Row} {raw : List Asset} {n : ℕ}

theorem FirstRow.length (h : FirstRow path M a u ts) : ts.length ≤ 5 := by
  have p := h.use.length_eq
  rw [length_cons,length_map] at p
  cases path <;> simp [Row.assets] at p <;> omega

theorem ordinary_contents (path : Bool) (M : ℤ) (owner : Port → Pot) (ts : List Port) :
    (contents path (ts.map owner)).map (actual path M) = ordinaryAssets path M owner ts :=
  actual_contents ..

theorem ordinary_split (p : pool.Perm (us ++ vs)) (path : Bool) (M : ℤ) (owner : Port → Pot) :
    (ordinaryAssets path M owner pool).Perm
      (ordinaryAssets path M owner us ++ ordinaryAssets path M owner vs) := by
  have q := ((p.map owner).map (realize path M)).flatMap_right (Row.assets path)
  rw [map_append,map_append,flatMap_append] at q
  exact q

theorem inventory_append (path : Bool) (xs ys : List Row) :
    inventory path (xs ++ ys) = inventory path xs ++ inventory path ys := flatMap_append

private theorem first_choices (h : FirstChoices path M pool n)
    (allowed : ∀ a ∈ raw, a.Allowed path M) (size : 5*raw.length ≤ n) :
    ∃ ts done, ts.Nodup ∧ ts ⊆ pool ∧ ts.length ≤ 5*raw.length ∧
      (inventory path done).Perm (raw ++ ts.map (actual path M)) ∧
      ∀ z ∈ ts, 100*|z.2| ≤ 49*M := by
  induction raw with
  | nil => exact ⟨[],[],nodup_nil,by simp,le_rfl,Perm.refl _,by simp⟩
  | cons a raw ih =>
    rw [length_cons] at size
    obtain ⟨ok,sub⟩ := forall_mem_cons.mp allowed
    obtain ⟨ts,done,nd,b,small,p,good⟩ := ih sub (by omega)
    obtain ⟨u,us,r,m,d⟩ := h a ok ts (by omega)
    refine ⟨us ++ ts,u :: done,nodup_append.mpr ⟨r.unique,nd,fun _ hu _ hv eq => d hu (eq ▸ hv)⟩,
      append_subset.mpr ⟨m,b⟩,?_,?_,forall_mem_append.mpr ⟨r.size,good⟩⟩
    · have := r.length
      rw [length_append,length_cons]
      omega
    · rw [inventory,flatMap_cons,map_append]
      refine (r.use.append p).trans ?_
      rw [cons_append,cons_append]
      exact (perm_append_comm_assoc ..).cons _

theorem prepare (h : 10000 ≤ M) (tiny : 100*K ≤ M)
    (o : Ordinary path K (Good path M) owner pool)
    (supply : FirstChoices path M pool n)
    (allowed : ∀ a ∈ raw, a.Allowed path M) (law : Law path raw) (size : 5*raw.length ≤ n) :
    ∃ ts left done js, pool.Perm (ts ++ left) ∧ ts.length ≤ 5*raw.length ∧
      js.length ≤ 25*raw.length ∧ EqualCounts path js ∧
      (∀ z ∈ js, Good path M z) ∧ CorrectParity path js ∧
      (raw ++ ordinaryAssets path M owner ts).Perm
        (inventory path done ++ js.map (actual path M)) := by
  obtain ⟨ts,done,nd,sub,small,p,good⟩ := first_choices supply allowed size
  obtain ⟨left,per⟩ := take_tickets nd sub
  let xs := (exposed path owner ts).map (actual path M)
  have own := o.own.sub sub
  have cut : (raw ++ ordinaryAssets path M owner ts).Perm (inventory path done ++ xs) := by
    have q := own.split.map (actual path M)
    rw [ordinary_contents,map_append] at q
    refine (q.append_left raw).trans ?_
    rw [← append_assoc]
    exact p.symm.append_right _
  have law' : Law path xs :=
    (((law.append (law_inventory ..)).perm cut).perm perm_append_comm).cancel (law_inventory ..)
  have mov : ∀ a ∈ xs, Movable path M a := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_map.mp ha
    obtain ⟨z,hz,hv'⟩ := mem_flatMap.mp hv
    exact ready_remaining h tiny (o z (sub hz)) (good z hz) hv'
  obtain ⟨js,eq,valid,perm,par⟩ := assign law' mov
  refine ⟨ts,left,done,js,per,small,?_,eq,valid,par,cut.trans (perm.symm.append_left _)⟩
  have count := perm.length_eq
  rw [length_map] at count
  rw [count]
  unfold xs
  rw [length_map]
  exact own.size.trans (by omega)

#print axioms prepare

end Cut.MixRepair
