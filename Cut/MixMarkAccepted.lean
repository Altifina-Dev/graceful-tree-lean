import Cut.MixMarkEditable

/-!
The joint law never places two claims on the same resource,
including the implicit length associated with a leaf anchor.
-/

namespace Cut.MixMark
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ}

theorem separate_members {xs : List Asset} (s : Separate path xs)
    {a b : Asset} (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) :
    Disjoint (claim path a) (claim path b) := by
  induction xs with
  | nil => contradiction
  | cons c xs ih =>
    obtain ⟨hc,t⟩ := List.pairwise_cons.mp s
    rcases List.mem_cons.mp ha with rfl|u <;> rcases List.mem_cons.mp hb with rfl|v
    · contradiction
    · exact hc _ v
    · exact (hc _ u).symm
    · exact ih t u v

namespace Store
variable {X : Type*} [Fintype X] {d : ℕ} (p : Store path X d)
    (c : Rates (volume d))

theorem safe (batches : ∀ i, Safe path M (p.assets i)) (x : p.book.State c) :
    Safe path M (p.marked c x).toList := by
  have src (a) (ha : a ∈ (p.marked c x).toList) :
      ∃ i, a ∈ p.book.issue i ∧ p.book.win c i x :=
    (p.mem_marked c x).mp (mem_toList.mp ha)
  constructor
  · intro a ha
    obtain ⟨i,u,_⟩ := src a ha
    exact (batches i.1).good a (List.mem_toFinset.mp (p.book.subset i u))
  refine (nodup_toList _).imp_of_mem fun {a b} ha hb ne => ?_
  obtain ⟨i,u,hi⟩ := src a ha
  obtain ⟨j,v,hj⟩ := src b hb
  by_cases eq : i = j
  · subst j
    exact separate_members (batches i.1).apart
      (List.mem_toFinset.mp (p.book.subset i u))
      (List.mem_toFinset.mp (p.book.subset i v)) ne
  exact disjoint_left.mpr fun _ h g => disjoint_left.mp (p.book.no_overlap c hi hj eq)
    (mem_biUnion.mpr ⟨a,u,h⟩) (mem_biUnion.mpr ⟨b,v,g⟩)

end Store

namespace Library
variable (p : Library path M K r)

theorem safe_batch (i : p.Batch) : Safe path M (p.pool.store.assets i) := by
  have hk := p.scale.size
  have hm := p.scale.small
  constructor
  · intro a ha
    exact ⟨(p.legal i).allowed a ha,(List.nodup_flatMap.mp (p.legal i).labels).1 a ha⟩
  cases i with
  | inl t =>
    change Separate path (inventory path [candidate path M t.1.val t.2.val])
    simp only [inventory,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact (mem_seeds.mp (p.lib.sub _ t.1.property t.2.property)).2.2.separate
  | inr z => exact (one_packet (by omega) hm z).apart

theorem marked_safe (c : Rates (width r)) (x : p.State c) :
    Safe path M (p.pool.store.marked c x).toList :=
  p.pool.store.safe c p.safe_batch x

#print axioms marked_safe

end Library
end
end Cut.MixMark
