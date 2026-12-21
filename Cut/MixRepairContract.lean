import Cut.MixRepairShrink

/-!
Run the openings to completion. The budget counts both spent rows
and final terminals, so it also bounds the port demand. Each call
sees exactly the unspent ordinary rows.
-/

namespace Cut.MixRepair
open Rotation List

def CanContract (path : Bool) (K : ℤ) (legal : Port → Prop)
    (owner : Port → Pot) (js : List Port) (n : ℕ) :=
  ∀ pool, Ordinary path K legal owner pool → Choices path K legal pool n →
    ∃ (used left small : List Port) (done : List Pot),
      pool.Perm (used ++ left) ∧ used.length+small.length ≤ n ∧
      (js ++ contents path (used.map owner)).Perm (contents path done ++ small) ∧
      ∀ z ∈ small, legal z ∧ Within K z.2

variable {path : Bool} {K : ℤ} {d n m : ℕ} {legal : Port → Prop}
  {owner : Port → Pot} {js us vs : List Port}

theorem shuffle {α : Type*} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [append_assoc] using (perm_append_comm_assoc b c d).append_left a

theorem contents_append (path : Bool) (fs gs : List Pot) :
    contents path (fs ++ gs) = contents path fs ++ contents path gs :=
  flatMap_append

theorem CanContract.combine (a : CanContract path K legal owner us n)
    (b : CanContract path K legal owner vs m) :
    CanContract path K legal owner (us ++ vs) (n+m) := by
  intro pool o h
  obtain ⟨used,left,small,done,p,r,perm,good⟩ := a pool o (h.weaken (by omega))
  obtain ⟨u,l,s,f,q,t,sort,valid⟩ := b left (o.remaining p) (h.after p (by omega))
  refine ⟨used ++ u,l,small ++ s,done ++ f,?_,?_,?_,forall_mem_append.mpr ⟨good,valid⟩⟩
  · rw [append_assoc]
    exact p.trans (q.append_left _)
  · rw [length_append,length_append]
    omega
  · rw [map_append,contents_append,contents_append]
    exact (shuffle ..).trans ((perm.append sort).trans (shuffle ..))

private theorem contract_list (each : ∀ z ∈ js, CanContract path K legal owner [z] n) :
    CanContract path K legal owner js (n*js.length) := by
  induction js with
  | nil =>
    intro pool _ _
    exact ⟨[],pool,[],[],Perm.refl _,by simp,Perm.refl _,by simp⟩
  | cons z js ih =>
    rw [length_cons,Nat.mul_succ,Nat.add_comm]
    exact (each _ mem_cons_self).combine (ih fun _ m => each _ (mem_cons_of_mem _ m))

private theorem central {z : Port} (good : legal z) (near : Within K z.2) (d : ℕ) :
    CanContract path K legal owner [z] (cost d) := by
  intro pool _ _
  refine ⟨[],pool,[z],[],Perm.refl _,?_,Perm.refl _,?_⟩
  · have := cost_pos d
    simp only [length_nil,length_cons]
    omega
  · intro u hu
    rw [mem_singleton] at hu
    exact hu.symm ▸ And.intro good near

theorem contract (hk : 0 ≤ K) (legal : Port → Prop) (owner : Port → Pot)
    (js : List Port) (bound : ∀ z ∈ js, legal z ∧ Reach K d z.2) :
    CanContract path K legal owner js (cost d * js.length) := by
  induction d generalizing js with
  | zero =>
    exact contract_list fun _ hz => central (bound _ hz).1 (bound _ hz).2.zero _
  | succ d ih =>
    refine contract_list (fun z hz => ?_)
    obtain ⟨good,r⟩ := bound z hz
    by_cases close : Within K z.2
    · exact central good close _
    intro pool o h
    obtain ⟨f,tickets,children,left,p,cost1,count,per,range⟩ := first_open hk o h good r close
    have le : tickets.length+cost d*children.length ≤ cost (d+1) := by
      have := Nat.mul_le_mul_left (cost d) count
      have := cost_pos d
      rw [cost_step]
      omega
    obtain ⟨u,l,s,gs,q,spent,eq,b⟩ := ih children range left (o.remaining p) (h.after p le)
    refine ⟨tickets ++ u,l,s,f::gs,?_,?_,?_,b⟩
    · rw [append_assoc]
      exact p.trans (q.append_left _)
    · rw [length_append]
      omega
    · rw [map_append,contents_append,← append_assoc]
      refine (per.append_right _).trans ?_
      rw [append_assoc,show contents path (f::gs) = ports path f ++ contents path gs by
        simp only [contents,flatMap_cons],append_assoc]
      exact eq.append_left _

#print axioms contract

end Cut.MixRepair
