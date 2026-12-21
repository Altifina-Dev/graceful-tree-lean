import Cut.MixCloseDemand

/-!
The anchor labels all lie on placed vertices. Keeping just the
surviving anchors therefore cannot conflict with any unused label.
The two lists of unused resources have no internal repetitions.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree} {B : Board T} {path : Bool} {W : Finset (Window T)} {X S M : ℕ}
  {marked : Finset Asset}

theorem mem_head {v : Asset} :
    v ∈ headList B path W ↔ v ∈ anchors B path W := by simp [headList,anchors]

theorem Pending.legal_heads (a : Pending B path W) (h : B.Sound X S M)
    (legal : Legal path M marked.toList) (marks : anchors B path W ⊆ marked) :
    Legal path M (headList B path W) := by
  have nd := (List.nodup_map_iff_inj_on W.nodup_toList).mpr
    (show Set.InjOn (Window.anchor B path) {v | v ∈ W.toList} from
      fun _ hu _ hv => a.inj h (mem_toList.mp hu) (mem_toList.mp hv))
  have sub : headList B path W ⊆ marked.toList :=
    fun _ m => mem_toList.mpr (marks (mem_head.mp m))
  obtain ⟨_,p,s⟩ := List.subperm_iff.mp (List.subperm_of_subset nd sub)
  exact (legal.perm p.symm).sublist s

theorem Pending.on_board (a : Pending B path W) {x : ℤ}
    (m : x ∈ (headList B path W).flatMap (Asset.labels path)) : x ∈ B.labels := by
  obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp m
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_head.mp hv)
  have old := a.waiting w hw
  cases path <;> simp [Window.anchor,Asset.labels] at m
  · exact m.symm ▸ mem_image_of_mem _ old.left
  rcases m with rfl|rfl
  · exact mem_image_of_mem _ old.left
  · exact mem_image_of_mem _ (old.right rfl).1

private theorem empty_map {α β : Type*} (l : List α) :
    l.flatMap (fun _ => ([] : List β)) = [] := by induction l <;> simp_all

theorem demand_labels (B : Board T) (path : Bool) (W : Finset (Window T)) (X S M : ℕ) :
    (demand B path W X S M).flatMap (Asset.labels path) =
      (headList B path W).flatMap (Asset.labels path) ++ (B.labelsLeft X S M).toList := by
  simp [demand,List.flatMap_map,Asset.labels,empty_map]

theorem demand_fees (B : Board T) (path : Bool) (W : Finset (Window T)) (X S M : ℕ) :
    fees (demand B path W X S M) = (B.feesLeft S M).toList := by
  simp [fees,demand,headList,Window.anchor,List.flatMap_map,Asset.lengths,empty_map]

theorem Pending.legal_demand (a : Pending B path W) (h : B.Sound X S M)
    (long : B.Long M) (legal : Legal path M marked.toList) (marks : anchors B path W ⊆ marked) :
    Legal path M (demand B path W X S M) := by
  have ok := a.legal_heads h legal marks
  constructor
  · intro v hv
    have m : v ∈ target B path W X S M := List.mem_toFinset.mpr hv
    rcases mem_target.mp m with t|⟨x,hx,rfl⟩|⟨d,hd,rfl⟩
    · exact ok.allowed _ (mem_head.mpr t)
    · have := h.left_label hx
      cases path <;> simp [Asset.Allowed] <;> omega
    · exact h.left_fee long hd
  · rw [demand_labels]
    refine List.nodup_append.mpr ⟨ok.labels,nodup_toList _,?_⟩
    intro x hx y hy eq
    exact (mem_sdiff.mp (mem_toList.mp hy)).2 (eq ▸ a.on_board hx)
  · change (fees _).Nodup
    rw [demand_fees]
    exact nodup_toList _

theorem Pending.demand_unique (a : Pending B path W) (h : B.Sound X S M) :
    (demand B path W X S M).Nodup := by
  have nd : (headList B path W).Nodup := (List.nodup_map_iff_inj_on W.nodup_toList).mpr
    (fun _ hu _ hv => a.inj h (mem_toList.mp hu) (mem_toList.mp hv))
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nd,
    (nodup_toList _).map (fun _ _ => Asset.label.inj),?_⟩,
    (nodup_toList _).map (fun _ _ => Asset.length.inj),?_⟩
  · intro x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    simp [Window.anchor]
  · intro x hx y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with g|g <;>
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp g <;> simp [Window.anchor]

theorem Pending.target_perm (a : Pending B path W) (h : B.Sound X S M) :
    (target B path W X S M).toList.Perm (demand B path W X S M) := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) (a.demand_unique h)).mpr
  simp [target]

#print axioms Pending.legal_demand
#print axioms Pending.target_perm

end
end Cut.MixClose
