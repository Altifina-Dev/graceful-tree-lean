import Cut.MixMarkCenters

/-!
A list of assets is safe if all resources are individually legal
and their claims are pairwise disjoint. This includes the extra
length reserved at each leaf anchor.
-/

namespace Cut.MixMark
open MixRepair Rotation List

structure Safe (path : Bool) (M : ℤ) (xs : List Asset) : Prop where
  good : ∀ a ∈ xs, Proper path M a
  apart : xs.Pairwise (fun a b => Disjoint (claim path a) (claim path b))

variable {path : Bool} {M : ℤ} {xs ys : List Asset}

theorem Safe.legal (h : Safe path M xs) : Legal path M xs := by
  refine ⟨fun a m => (h.good a m).allowed,?_,?_⟩
  · apply nodup_flatMap.mpr
    refine ⟨fun a m => (h.good a m).labels,?_⟩
    exact h.apart.imp fun {a b} d _ i j =>
      Finset.disjoint_left.mp d (label.mpr i) (label.mpr j)
  apply nodup_flatMap.mpr
  refine ⟨fun a _ => by cases a <;> simp [Asset.lengths],?_⟩
  exact h.apart.imp fun {a b} d _ i j =>
    Finset.disjoint_left.mp d (length i) (length j)

theorem Safe.perm (h : Safe path M xs) (p : xs.Perm ys) : Safe path M ys :=
  ⟨fun a m => h.good a (p.symm.subset m),p.pairwise h.apart (fun d => d.symm)⟩

theorem Safe.separate (h : Safe path M (xs ++ ys)) :
    Disjoint (useAll path xs) (useAll path ys) := by
  have far := (pairwise_append.mp h.apart).2.2
  refine Finset.disjoint_left.mpr fun r hr hs => ?_
  obtain ⟨a,ma,ha⟩ := mem_useAll.mp hr
  obtain ⟨b,mb,hb⟩ := mem_useAll.mp hs
  exact Finset.disjoint_left.mp (far _ ma _ mb) ha hb

theorem safe_columns {os : Orders} (m : 10000 ≤ M)
    (h : ∀ i ∈ edges path, (os i).Nodup ∧ ∀ x ∈ os i, 10000*|x| ≤ M) :
    Safe path M (entries path M os) := by
  constructor
  · intro a ha
    obtain ⟨i,hi,g⟩ := mem_flatMap.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_map.mp g
    exact central_proper m hi ((h _ hi).2 _ hx)
  apply pairwise_flatMap.mpr
  constructor
  · intro i hi
    apply pairwise_map.mpr
    refine (h i hi).1.imp_of_mem fun {x y} hx hy ne => ?_
    exact Finset.disjoint_left.mpr fun r f g => ne
      (central_inj m hi hi ((h i hi).2 _ hx) ((h i hi).2 _ hy) f g).2
  refine (edges_nodup path).imp_of_mem fun {i j} hi hj ne a ha b hb => ?_
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
  exact Finset.disjoint_left.mpr fun r f g => ne
    (central_inj m hi hj ((h i hi).2 _ hx) ((h j hj).2 _ hy) f g).1

#print axioms safe_columns
#print axioms Safe.legal

end Cut.MixMark
