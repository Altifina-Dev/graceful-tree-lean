import Cut.SlotOrder
import Cut.SlotClear

/-!
Prescribe the suppliers and donors at the selected sites. A site
with no neighbor in the closed set may be given a fictitious
neighbor at the high endpoint solely for ordering the sites.
-/

namespace Cut.Slice

open G57 ScaleHigh Piles Finset
open scoped Classical

variable {V : Type*} {R : Rooting V} {w x : V} {A H B : Finset V} {χ : V → Bool}
    {S : ℤ} {f : V → Slot} {slots : List Slot}

theorem Placed.assign_slots (p : Placed S R w x A χ false H f)
    (path : Path R w x χ) (a : Large S) (old : Closed R H)
    (sub : B ⊆ side A χ (χ R.root) \ H) (count : B.card = slots.length)
    (nd : slots.Nodup) (valid : ∀ z ∈ slots, fixed S z) :
    ∃ g : V → Slot, Allowed R H B f g ∧ (B.toList.map g).Perm slots := by
  have ex (i : V) :
      ∃ r : Slot, i ∈ B → Narrow S r ∧ ∀ y ∈ near R H i, f y = r := by
    by_cases h : i ∈ B
    · obtain ⟨m,n⟩ := mem_sdiff.mp (sub h)
      obtain ⟨r,k,d,e⟩ := p.neighbor path old _ m n
      exact ⟨r,fun _ => ⟨⟨k,d⟩,e⟩⟩
    exact ⟨zero,fun h' => (h h').elim⟩
  choose z hz using ex
  obtain ⟨g,perm,order⟩ := ordered_slots B (fun i => (z i).depth) slots count
  have inj : Set.InjOn g (B : Set V) := by
    intro i hi j hj e
    exact (List.nodup_map_iff_inj_on B.nodup_toList).mp (perm.symm.nodup nd)
      i (mem_toList.mpr hi) j (mem_toList.mpr hj) e
  have get (i : V) (m : i ∈ B) : fixed S (g i) :=
    valid _ (perm.subset (List.mem_map_of_mem (mem_toList.mpr m)))
  refine ⟨g,⟨inj,fun i hi => p.fixed_fresh path a (get _ hi),?_,?_⟩,perm⟩
  · intro i hi y hy
    rw [(hz _ hi).2 _ hy]
    exact p.fixed_length path a (get _ hi) (hz _ hi).1
  intro i hi y hy j hj u hu e
  rw [(hz _ hi).2 _ hy,(hz _ hj).2 _ hu] at e
  have eq := ((get _ hi).tiny a).ordered a ((get _ hj).tiny a)
    (hz _ hi).1.1 (hz _ hj).1.1 e (order _ hi _ hj) (order _ hj _ hi)
  have ij := inj hi hj eq
  subst j
  exact ⟨rfl,one_neighbor old (mem_sdiff.mp (sub hi)).2 hy hu⟩

#print axioms Placed.assign_slots

end Cut.Slice
