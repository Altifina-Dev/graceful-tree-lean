import Cut.SliceGroups
import Cut.SliceSeparateSet
import Cut.SliceParents
import Cut.EndsDonorsSelect
import Cut.SlotAssign

/-!
Select the groups first, insert the separators next and finally
realize every prescribed position on a different remaining piece.
Each step preserves the capacities of the earlier groups.
-/

namespace Cut.Slice
open G57 Finset ScaleHigh Piles
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {w x : V} {A : Finset V}
    {χ : V → Bool} {S P : ℤ} {t weight : V → ℕ} {u n : ℕ}
    {ss : List Slot} {rows : List Leaf}

theorem gather (p : Small R w x A χ t weight Ends.C Ends.K u) (path : Path R w x χ)
    (chosen : Chosen A.card S) (r : Ends.Ready A.card (Fintype.card V) n P S)
    (pl : Plan S ss rows) :
    ∃ H f tag G c, Placed S R w x A χ true H f ∧ Closed R H ∧ Split R H tag Ends.L ∧
      (H.card : ℤ) ≤ 3*S ∧ Holds S A H f ∧
      Heavy.Covered S A t (Heavy.target Ends.Z*u) H f G c := by
  have a := chosen.large
  have hg := (a.group_bands r.late).1
  obtain ⟨H,f,G,c,placed,old,bud,paid⟩ :=
    path.collect a hg (Heavy.supply_small p chosen r.big)
  obtain ⟨D,tag,bound,split⟩ := split_tree R (componentLimit A.card S).toNat
  have sep := Ends.separators chosen p.size bound
  obtain ⟨xs,nd,sz,valid⟩ := Ends.fixed_list pl
  obtain ⟨limit,tiny⟩ := Ends.closure_count a sz
  obtain ⟨F,g,sub,seen,keep,q,stop,cost⟩ := placed.include_set a old bud D (by omega)
  have split' := split.more seen
  have fc := cost.size
  obtain ⟨B,hB,count,inj⟩ := Ends.distinct_components p chosen split' (by omega) sz
  obtain ⟨l,ok,perm⟩ := q.assign_slots path a stop hB count nd (fun z hz => (valid z).mp hz)
  have onB (v) (hv : v ∈ B) : fixed S (l v) :=
    (valid _).mp (perm.subset (List.mem_map_of_mem (mem_toList.mpr hv)))
  have alone : Set.InjOn tag (((F ∪ B) \ F : Finset V) : Set V) := by
    have sel : (F ∪ B) \ F ⊆ B := fun i hi =>
      (mem_union.mp (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2
    exact fun _ a _ b => inj (sel a) (sel b)
  obtain ⟨J,steps,closed⟩ := close_slots stop split'.parts
    (show F ⊆ F ∪ B from subset_union_left) alone
  obtain ⟨h,k,e,z,s⟩ := q.final_stage.batch a path.proper hB ok
    (fun v hv => .inr ⟨rfl,onB v hv⟩) steps (by decide) cost (by omega)
  have subF : F ⊆ J := subset_union_left.trans steps.sub
  have subB : B ⊆ J := subset_union_right.trans steps.sub
  have done := split'.more subF
  have size := s.size
  refine ⟨J,h,tag,G,c,z,closed,⟨done.parts,fun v => (done.size v).trans r.block⟩,
    by omega,?_,(paid.mono sub keep).mono subF k⟩
  intro y hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (perm.symm.subset ((valid _).mpr hy))
  have m := mem_toList.mp hv
  exact ⟨v,(side_mem.mp (mem_sdiff.mp (hB m)).1).1,subB m,e m⟩

#print axioms gather

end Cut.Slice
