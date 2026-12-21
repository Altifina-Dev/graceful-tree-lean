import Cut.MixRepairStock

/-!
Repairing an edited set of marks. Each removed asset spoils at
most one complete batch, of at most 72 assets. Extra marks and
new assets can all be left for the initial opening.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

variable {path : Bool} {M K : ℤ} {owner : Port → Pot} {pool active : Finset Port}
  {extras xs ys : List Asset} {marked target : Finset Asset} {n b d : ℕ}

private theorem remaining (p : marked.toList.Perm (xs ++ ys)) (ok : ∀ a ∈ ys, a ∈ target) :
    ∃ raw : List Asset, target.toList.Perm (raw ++ ys) ∧
      raw.length ≤ xs.length + (target \ marked).card := by
  have nd := (nodup_append.mp (p.nodup (Finset.nodup_toList marked))).2.1
  have sub : ys ⊆ target.toList := fun _ h => Finset.mem_toList.mpr (ok _ h)
  obtain ⟨z,perm,hz⟩ := subperm_iff.mp (subperm_of_subset nd sub)
  obtain ⟨raw,q⟩ := hz.exists_perm_append
  have full := perm.symm.trans (q.trans perm_append_comm)
  refine ⟨raw,full,?_⟩
  have a := full.length_eq
  have c := p.length_eq
  rw [Finset.length_toList,length_append] at a c
  have := Finset.le_card_sdiff (s := marked) (t := target)
  omega

private theorem combine (target : Finset Asset) (parts : marked.toList.Perm
    ((extras ++ pool.toList.flatMap (ordinaryBatch path M owner)) ++
      active.toList.flatMap (packetBatch path M K)))
    (edit : (marked \ target).card + (target \ marked).card ≤ b) :
    ∃ (ts ps : List Port) (raw : List Asset), ts ⊆ pool.toList ∧
      (pool \ ts.toFinset).card ≤ b ∧ (active \ ps.toFinset).card ≤ b ∧
      raw.length ≤ extras.length + 73*b ∧
      target.toList.Perm ((raw ++ ordinaryAssets path M owner ts) ++ packetAssets path M K ps) := by
  let f := ordinaryBatch path M owner
  let g := packetBatch path M K
  obtain ⟨us,ts,u,lostU,chargeU,keepU⟩ := divide_batches target f pool
  obtain ⟨vs,ps,v,lostV,chargeV,keepV⟩ := divide_batches target g active
  have pu := u.flatMap_right f
  have pv := v.flatMap_right g
  rw [flatMap_append] at pu pv
  let xs := (extras ++ us.flatMap f) ++ vs.flatMap g
  let ys := ts.flatMap f ++ ps.flatMap g
  have p : marked.toList.Perm (xs ++ ys) := by
    refine parts.trans (((pu.append_left extras).append pv).trans ?_)
    rw [← append_assoc extras]
    exact shuffle ..
  have charge : us.length + vs.length ≤ (marked \ target).card := by
    have e : (absent target marked.toList).length = (absent target (xs ++ ys)).length :=
      (p.filter _).length_eq
    rw [absent_size] at e
    unfold xs at e
    simp only [absent_append,length_append] at e
    omega
  obtain ⟨raw,full,small⟩ :=
    remaining p (forall_mem_append.mpr ⟨keepU,keepV⟩)
  refine ⟨ts,ps,raw,fun _ m => u.symm.subset (mem_append_right _ m),by omega,by omega,?_,?_⟩
  · have one := batch_size f (ordinary_size path M owner) us
    have two := batch_size g (packet_size path M K) vs
    simp only [xs,length_append] at small
    omega
  · rw [append_assoc,ordinary_batch,packet_batch]
    exact full

theorem Stock.edit (st : Stock path M K owner pool active extras marked n)
    (hk : 100000 ≤ K) (hm : 100*K ≤ M) (ratio : 25*M ≤ (d:ℤ)*K)
    (edit : (marked \ target).card + (target \ marked).card ≤ b)
    (room : budget d (extras.length+73*b)+b ≤ n)
    (legal : Legal path M target.toList) (law : Law path target.toList) :
    ∃ out, (inventory path out).Perm target.toList ∧ ∀ u ∈ out, u.Valid path M := by
  have parts := st.parts
  rw [ordinary_batch,packet_batch] at parts
  obtain ⟨ts,ps,raw,sub,loss,damage,small,per⟩ := combine target parts edit
  let m := budget d (extras.length+73*b)
  have pay : (pool \ ts.toFinset).card + m ≤ n := by unfold m; omega
  have cost : (active \ ps.toFinset).card + m ≤ n := by unfold m; omega
  have rich := rich_after (by omega : 0 ≤ K) st.central cost
  have s := st.supply.supply hk hm pay (st.rows.sub sub) rich
  exact complete (kept := []) (by omega) (by omega) hm ratio s (budget_mono small d) legal law per

#print axioms Stock.edit

end Cut.MixRepair
