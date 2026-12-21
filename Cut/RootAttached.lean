import Cut.RootIssued

/-!
Insert a batch with small labels and fill its short forests at once.
The remaining forests will be filled together at the end.
-/

namespace Cut.Root

open G57 List

namespace Rows

variable {V : Type*} {p : V → V} {a : V → Forest V} {us rs xs : Rows V}
    {F n g : ℕ}

theorem Issued.fill (h : Issued p a F rs xs)
    (fr : Fresh (book rs xs) (values us))
    (ok : ∀ x ∈ keys us, (a x).under p x ∧ (a x).shallow 41)
    (high : ∀ x ∈ values us, factor*g < x ∧ Sized F x)
    (cap : (book rs xs).length + us.length + weight a (keys us) + 1 ≤ 100*g) :
    ∃ ys, Issued p a F (us ++ rs) ys ∧
      (book (us ++ rs) ys).length = (book rs xs).length + us.length + weight a (keys us) := by
  let bs := values us ++ book rs xs
  have nd : bs.Nodup := fr.joint h.nd
  let n := bs.length + weight a (keys us)
  have size : n + 1 ≤ 100*g := by
    simpa [n,bs,values,Nat.add_comm, Nat.add_left_comm,Nat.add_assoc] using cap
  have pending : Pending p a us bs n (10000*F) := by
    intro z hz
    obtain ⟨hu,hd⟩ := ok _ (mem_map_of_mem hz)
    have hm : z.2 ∈ values us := mem_map_of_mem hz
    have hh := high _ hm
    exact ⟨hu,hd,hh.2.2.1,nd,mem_append_left _ hm,Hold.fresh hm (by decide)
      hh.2.1 fr,le_rfl,(Forest.threshold_full size).trans hh.1.le,hh.2.2.2⟩

  obtain ⟨ys,e⟩ := expand nd fr.inside pending le_rfl
  have pm : (values ys ++ bs).Perm (book (us ++ rs) (ys ++ xs)) := by
    rw [book,values_append,values_append]
    simpa [bs,book] using perm_append_comm_assoc (values ys) (values us ++ values rs) (values xs)
  refine ⟨ys ++ xs,⟨pm.nodup e.distinct,?_,?_,?_⟩,?_⟩
  · rw [values_append]
    exact forall_mem_append.mpr ⟨fun _ hy => (high _ hy).2,h.labels⟩
  · rw [values_append]
    exact forall_mem_append.mpr ⟨e.range,h.extra⟩
  · obtain ⟨t,z,q,b,sep,r⟩ := h.split
    refine ⟨t,us ++ z,(q.append_left us).trans (perm_append_comm_assoc ..),
      e.toBeneath.append b,sep,?_⟩
    intro w hw
    have mem : w ∈ book rs xs := by
      have g : (values (t ++ z)).Perm (values rs) := q.symm.map _
      rw [values_append] at g
      exact mem_append_left _ (g.subset (mem_append_left _ hw))
    refine ⟨(r w hw).1,(e.hold w (mem_append_right _ mem)
      ((r w hw).2.transfer (by decide) fr mem) ?_).mono pm.symm.subset⟩
    exact fun _ hy => (fr.clear _ hy w mem).symm
  · rw [← pm.length_eq,length_append,e.toBeneath.count]
    simp only [bs,length_append,values,length_map]
    omega

variable [Fintype V] {R : Rooting V} {vs : List V}

theorem Issued.finish (h : Issued R.parent a (factor*Fintype.card V) rs xs)
    (att : Attached R vs a) (kv : (keys rs).Perm vs)
    (pay : ∀ f, f R.root = 0 → fits rs f →
      ((keys rs).map (due R.parent f)).Perm (values rs)) :
    ∃ f, Realizes R f := by
  obtain ⟨t,z,q,b,sep,r⟩ := h.split
  have pm : (keys t ++ keys z).Perm vs := by
    rw [← keys_append]
    exact (q.symm.map _).trans kv
  have val : (values t ++ values z).Perm (values rs) := by
    rw [← values_append]
    exact q.symm.map _
  have bound : (book rs xs).length + weight a (keys t) + 1 = Fintype.card V := by
    have hc := att.account
    rw [← kv.length_eq,← weight_perm _ pm,weight_append] at hc
    rw [book,length_append,b.count]
    simp only [keys,values,length_map] at hc ⊢
    omega
  have pending : Pending R.parent a t (book rs xs) (Fintype.card V) (Λ*Fintype.card V) := by
    intro w hw
    have hv : w.2 ∈ values t := mem_map_of_mem hw
    have mv := val.subset (mem_append_left _ hv)
    obtain ⟨hu,hd⟩ := att.grow _ (pm.subset (mem_append_left _ (mem_map_of_mem hw)))
    have hh := h.labels _ mv
    refine ⟨hu,hd,by rw [limit]; exact hh.2.1,h.nd,mem_append_left _ mv,(r _ hv).2,le_rfl,
      (Forest.threshold_full ?_).trans (r _ hv).1.le,hh.2.2⟩
    omega

  obtain ⟨ys,e⟩ := expand h.nd sep pending (by omega)
  have rearrange : (values ys ++ book rs xs).Perm (values rs ++ values (ys ++ xs)) := by
    rw [book,values_append]
    exact perm_append_comm_assoc ..
  have good : ∀ i ∈ values rs ++ values (ys ++ xs), 0 < i ∧ i ≤ Λ*Fintype.card V := by
    intro i hi
    rcases mem_append.mp (rearrange.symm.subset hi) with hi | hi
    · exact e.range i hi
    rw [limit]
    rcases mem_append.mp hi with hi | hi
    · exact ⟨(h.labels _ hi).1,(h.labels _ hi).2.1⟩
    · exact h.extra _ hi
  exact att.finish kv ((e.toBeneath.append b).permute q.symm)
    (nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (good _ hm).1,rearrange.nodup e.distinct⟩)
    (fun _ hm => (good _ hm).2) pay

#print axioms Issued.fill
#print axioms Issued.finish

end Rows
end Cut.Root
