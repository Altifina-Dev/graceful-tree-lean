import Cut.MixMarkOwner

/-!
The selected entries are indexed by their actual ports. Replacing
row indices with those ports is a permutation in both lists.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset Rotation
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r)) (x : p.State c)

def lineup : List p.Batch :=
  (p.tickets c x).toList.map Sum.inl ++ (p.chosen c x).toList.map Sum.inr

theorem once : (p.lineup c x).Nodup := by
  refine List.nodup_append.mpr ⟨(nodup_toList _).map Sum.inl_injective,
    (nodup_toList _).map Sum.inr_injective,?_⟩
  intro i hi j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
  exact Sum.inl_ne_inr

theorem all (i : p.Batch) : i ∈ p.lineup c x ↔ p.pool.store.book.taken c i x := by
  cases i <;> simp [lineup,tickets,chosen,Pool.ready]

theorem line_ord {f : MixRepair.Port → Pot}
    (own : ∀ i ∈ p.tickets c x, f (p.ticket i) = p.potential i) :
    ((p.tickets c x).toList.flatMap (fun i => p.pool.store.assets (.inl i))).Perm
      (ordinaryAssets path M f (p.whole c x).toList) := by
  have nd := (p.tickets c x).nodup_toList.map_on (f := p.ticket)
    (fun i hi j hj => p.simple c x (mem_toList.mp hi) (mem_toList.mp hj))
  have perm : ((p.tickets c x).toList.map p.ticket).Perm (p.whole c x).toList := by
    rw [List.perm_ext_iff_of_nodup nd (nodup_toList _)]
    simp [whole]
  refine List.Perm.trans ?_ (((perm.map f).map (realize path M)).flatMap_right (Row.assets path))
  simp only [List.flatMap_map]
  apply List.Perm.flatMap_left
  intro i hi
  change (inventory path [candidate path M i.1.val i.2.val]).Perm
    ((realize path M (f (p.ticket i))).assets path)
  rw [own i (mem_toList.mp hi)]
  simp [inventory,candidate,potential,ticket]

theorem line_pkt :
    ((p.chosen c x).toList.flatMap (fun i => p.pool.store.assets (.inr i))).Perm
      (packetAssets path M K (p.active c x).toList) := by
  have perm : ((p.chosen c x).toList.map Subtype.val).Perm (p.active c x).toList := by
    rw [List.perm_ext_iff_of_nodup ((nodup_toList _).map Subtype.val_injective) (nodup_toList _)]
    simp [active]
  unfold packetAssets packets inventory
  refine List.Perm.trans ?_ (((perm.flatMap_right _).map _).flatMap_right _)
  simp only [List.flatMap_map,List.flatMap_assoc]
  apply List.Perm.flatMap_left
  intro i _
  change (inventory path (packetRows path K M i.val)).Perm _
  rw [packetRows,inventory,List.flatMap_map]

theorem decompose :
    ∃ f, Ordinary path K (Good path M) f (p.whole c x).toList ∧
      (p.pool.store.marked c x).toList.Perm
        (((p.pool.store.bonus c x).toList ++ ordinaryAssets path M f (p.whole c x).toList)
          ++ packetAssets path M K (p.active c x).toList) := by
  obtain ⟨f,own,valid⟩ := p.assigned c x
  have h := p.pool.store.split_marks c x _ (p.once c x) (p.all c x)
    (fun i => distinct_assets (p.legal i))
  rw [lineup,List.flatMap_append,List.flatMap_map,List.flatMap_map] at h
  refine ⟨f,valid,?_⟩
  rw [List.append_assoc]
  exact h.trans (((p.line_ord c x own).append (p.line_pkt c x)).append_left _)

#print axioms decompose

end
end Cut.MixMark.Library
