import Cut.MixRepairRich

/-!
The initial marks are partitioned into ordinary rows, active packets
and individual extras. A single removed entry spoils its own batch.
We charge a spoiled batch to all its missing entries, so we never
need a separate choice of a representative entry.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

structure Stock (path : Bool) (M K : ℤ) (owner : Port → Pot) (pool active : Finset Port)
    (extras : List Asset) (marked : Finset Asset) (n : ℕ) : Prop where
  rows : Ordinary path K (Good path M) owner pool.toList
  parts : marked.toList.Perm ((extras ++ ordinaryAssets path M owner pool.toList) ++
    packetAssets path M K active.toList)
  supply : Abundant path M K pool n
  central : Rich (6*n+3) K (edges path) (fun e x => (e,x) ∈ active)

def ordinaryBatch (path : Bool) (M : ℤ) (owner : Port → Pot) (z : Port) :=
  (realize path M (owner z)).assets path

def packetBatch (path : Bool) (M K : ℤ) (z : Port) :=
  inventory path (MixMark.packetRows path K M z)

def absent (target : Finset Asset) (xs : List Asset) :=
  xs.filter (fun x => decide (x ∉ target))

variable {path : Bool} {M K : ℤ} {owner : Port → Pot} {pool active : Finset Port}
  {extras xs ys : List Asset} {marked target : Finset Asset} {n : ℕ}

theorem ordinary_batch (path : Bool) (M : ℤ) (owner : Port → Pot) (ts : List Port) :
    ordinaryAssets path M owner ts = ts.flatMap (ordinaryBatch path M owner) := by
  simp only [ordinaryAssets,inventory,flatMap_map]
  rfl

theorem packet_batch (path : Bool) (M K : ℤ) (ts : List Port) :
    packetAssets path M K ts = ts.flatMap (packetBatch path M K) := by
  simp only [packetAssets,inventory,packets,map_flatMap,flatMap_assoc]
  rfl

theorem batch_size (f : Port → List Asset) (a : ∀ z, (f z).length ≤ 72) (ts : List Port) :
    (ts.flatMap f).length ≤ 72*ts.length := by
  induction ts with
  | nil => simp
  | cons z zs ih =>
    rw [flatMap_cons,length_append,length_cons]
    have := a z
    omega

theorem ordinary_size (path : Bool) (M : ℤ) (owner : Port → Pot) (z : Port) :
    (ordinaryBatch path M owner z).length ≤ 72 := by
  cases path <;> simp [ordinaryBatch,Row.assets]

theorem packet_size (path : Bool) (M K : ℤ) (z : Port) :
    (packetBatch path M K z).length ≤ 72 := by
  have count (us : List Row) : (inventory path us).length ≤ 6*us.length := by
    induction us with
    | nil => simp [inventory]
    | cons u us ih =>
      have : (u.assets path).length ≤ 6 := by cases path <;> simp [Row.assets]
      rw [inventory,flatMap_cons,length_append,length_cons]
      unfold inventory at ih
      omega
  exact (count _).trans (Nat.mul_le_mul_left 6 (MixMark.small_packet ..))

theorem absent_append (target : Finset Asset) (xs ys : List Asset) :
    absent target (xs ++ ys) = absent target xs ++ absent target ys := filter_append _ _

theorem absent_size (target marked : Finset Asset) :
    (absent target marked.toList).length = (marked \ target).card := by
  have eq : (absent target marked.toList).toFinset = marked \ target := by
    ext x
    simp [absent]
  have nd : (absent target marked.toList).Nodup := (Finset.nodup_toList _).filter _
  rw [← eq,toFinset_card_of_nodup nd]

theorem divide_batches (target : Finset Asset) (f : Port → List Asset) (whole : Finset Port) :
    ∃ lost kept, whole.toList.Perm (lost ++ kept) ∧
      (whole \ kept.toFinset).card ≤ lost.length ∧
      lost.length ≤ (absent target (lost.flatMap f)).length ∧
      ∀ a ∈ kept.flatMap f, a ∈ target := by
  classical
  let broken (z : Port) := decide (∃ a ∈ f z, a ∉ target)
  let lost := whole.toList.filter broken
  let kept := whole.toList.filter (fun z => !broken z)
  have cut : whole.toList.Perm (lost ++ kept) := (filter_append_perm broken _).symm
  refine ⟨lost,kept,cut,?_,?_,?_⟩
  · refine le_trans (Finset.card_le_card ?_) (toFinset_card_le lost)
    intro z hz
    obtain ⟨m,no⟩ := Finset.mem_sdiff.mp hz
    exact mem_toFinset.mpr ((mem_append.mp (cut.subset (Finset.mem_toList.mpr m))).resolve_right
      (fun h => no (mem_toFinset.mpr h)))
  · have each : ∀ z ∈ lost, 1 ≤ (absent target (f z)).length := by
      intro z hz
      obtain ⟨a,ma,no⟩ := of_decide_eq_true (show broken z = true from (mem_filter.mp hz).2)
      exact length_pos_of_mem (show a ∈ absent target (f z) from
        mem_filter.mpr ⟨ma,decide_eq_true no⟩)
    clear cut
    generalize lost = us at each ⊢
    induction us with
    | nil => simp
    | cons z zs ih =>
      rw [length_cons,flatMap_cons,absent_append,length_append]
      obtain ⟨one,rest⟩ := forall_mem_cons.mp each
      specialize ih rest
      omega
  · intro a ha
    obtain ⟨z,hz,h⟩ := mem_flatMap.mp ha
    have no : ¬∃ x ∈ f z, x ∉ target := by
      simpa [broken] using (mem_filter.mp hz).2
    exact by_contra (fun bad => no ⟨a,h,bad⟩)

#print axioms divide_batches
#print axioms packet_batch

end Cut.MixRepair
