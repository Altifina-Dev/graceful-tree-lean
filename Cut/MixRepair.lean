import Cut.MixRepairBudget

/-!
Repairing the omissions in either type of window. All tests are on
the surviving ordinary rows and intact active packets. The target
may also contain any number of rows which need no further work.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

variable {path : Bool} {M K : ℤ} {owner : Port → Pot} {pool intact : List Port}
  {n d : ℕ} {raw target : List Asset} {kept : List Row}

theorem repair (h : 10000 ≤ M) (hk : 10 ≤ K) (small : 100*K ≤ M)
    (ratio : 25*M ≤ (d:ℤ)*K)
    (s : Supply path M K owner pool intact n) (size : budget d raw.length ≤ n)
    (allowed : ∀ a ∈ raw, a.Allowed path M) (law : Law path raw) :
    ∃ out, (inventory path out).Perm
      ((raw ++ ordinaryAssets path M owner pool) ++ packetAssets path M K intact) := by
  have cap : 5*raw.length ≤ n := by unfold budget at size; omega
  obtain ⟨ts,left,done,js,split,spent,count,eq,valid,par,per⟩ :=
    prepare h small s.rows s.start allowed law cap
  have bound := budget_spend size count
  have rows := s.rows.remaining split
  obtain ⟨us,rest,add,p,costed,added,bal⟩ := signs h small rows
    (s.odd.after split (by omega)) (s.pairs.after split (by omega)) valid eq par
  have all := forall_mem_append.mpr ⟨valid,added.good⟩
  have depth : ∀ z ∈ js ++ add, Good path M z ∧ Reach K d z.2 :=
    fun z hz => ⟨all z hz,(all z hz).depth hk ratio⟩
  let m := cost d * (js ++ add).length
  have pay : ts.length + (us.length + m) ≤ n := by
    have le : m ≤ cost d * (js.length + 6*signCost js.length) := by
      unfold m
      have := added.size
      rw [length_append]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have choices := (s.contract.after split pay).after p le_rfl
  obtain ⟨out,finish⟩ := signed_repair hk depth (fun _ hz => hz.1) bal
    (rows.remaining p) le_rfl choices (rich_weaken s.central (by omega)) M
  refine ⟨done ++ out,?_⟩
  rw [inventory_append]
  have entry := added.assets
  rw [ordinary_contents] at entry
  have both := ordinary_join p (entry.symm.append_left (js.map (actual path M)))
  rw [← map_append] at both
  have head := ordinary_join split per
  rw [append_assoc] at head
  have full := (head.trans (both.append_left _)).append_right (packetAssets path M K intact)
  rw [append_assoc (inventory path done)] at full
  exact ((finish.append_left _).trans full.symm)

theorem complete (h : 10000 ≤ M) (hk : 10 ≤ K) (small : 100*K ≤ M)
    (ratio : 25*M ≤ (d:ℤ)*K)
    (s : Supply path M K owner pool intact n) (size : budget d raw.length ≤ n)
    (legal : Legal path M target) (law : Law path target)
    (parts : target.Perm (inventory path kept ++
      ((raw ++ ordinaryAssets path M owner pool) ++ packetAssets path M K intact))) :
    ∃ out, (inventory path out).Perm target ∧ ∀ u ∈ out, u.Valid path M := by
  have rawLaw : Law path raw := by
    have a := ((law.perm parts).perm perm_append_comm).cancel (law_inventory ..)
    exact (a.cancel (law_inventory ..)).cancel (law_inventory ..)
  have allowed : ∀ a ∈ raw, a.Allowed path M :=
    fun a ha => (legal.perm parts).allowed a
      (mem_append_right _ (mem_append_left _ (mem_append_left _ ha)))
  obtain ⟨out,p⟩ := repair h hk small ratio s size allowed rawLaw
  have hit : (inventory path (kept ++ out)).Perm target := by
    rw [inventory_append]
    exact (p.append_left _).trans parts.symm
  exact ⟨_,hit,(legal.perm hit.symm).valid⟩

#print axioms repair
#print axioms complete

end Cut.MixRepair
