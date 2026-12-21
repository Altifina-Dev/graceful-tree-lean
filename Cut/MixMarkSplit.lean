import Cut.MixMarkOffer

/-!
Expose the actual marks as complete batches and a remainder.
Only individually accepted entries can enter the remainder.
-/

namespace Cut.MixMark.Store

open MixMenu MixRepair Pick Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {path : Bool} {d : ℕ}
    (p : Store path X d) (c : Rates (volume d)) (x : p.book.State c)

def marked := (univ.biUnion p.book.goods).filter (fun y => p.book.marked c y x)

def bonus := p.marked c x \ (univ.filter (fun i => p.book.taken c i x)).biUnion p.book.goods

theorem mem_marked {y : Asset} :
    y ∈ p.marked c x ↔ p.book.marked c y x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨a,m,_⟩ := h
  exact mem_biUnion.mpr ⟨_,mem_univ _,p.book.subset _ m⟩

theorem mem_chosen (y : Asset) (is : List X)
    (all : ∀ i, i ∈ is ↔ p.book.taken c i x) :
    y ∈ is.flatMap p.assets ↔ y ∈
      (univ.filter (fun i => p.book.taken c i x)).biUnion p.book.goods := by
  simp [all,book]

theorem split_marks (is : List X) (nd : is.Nodup)
    (all : ∀ i, i ∈ is ↔ p.book.taken c i x)
    (within : ∀ i, (p.assets i).Nodup) :
    (p.marked c x).toList.Perm ((p.bonus c x).toList ++ is.flatMap p.assets) := by
  have sub (a : Asset) (m : a ∈ is.flatMap p.assets) : a ∈ p.marked c x := by
    obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp m
    exact (p.mem_marked c x).mpr
      (p.book.taken_mark c ((all i).mp hi) (List.mem_toFinset.mpr ha))
  have simple : (is.flatMap p.assets).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => within i,?_⟩
    refine nd.imp_of_mem fun {i j} hi hj ne a h g => ?_
    have d := p.book.no_overlap c ((all _).mp hi) ((all _).mp hj)
      (fun e => ne (congrArg Sigma.fst e))
    exact p.book.intersect (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr g) d
  have outside : ((p.bonus c x).toList ++ is.flatMap p.assets).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_toList _,simple,?_⟩
    rintro a ha _ hb rfl
    exact (mem_sdiff.mp (mem_toList.mp ha)).2 ((p.mem_chosen c x _ is all).mp hb)
  rw [List.perm_ext_iff_of_nodup (nodup_toList _) outside]
  intro a
  rw [List.mem_append,mem_toList,mem_toList,bonus,mem_sdiff,← p.mem_chosen c x _ is all]
  exact ⟨fun h => or_iff_not_imp_right.mpr (fun e => ⟨h,e⟩),fun h => h.elim And.left (sub a)⟩

#print axioms split_marks

end
end Cut.MixMark.Store
