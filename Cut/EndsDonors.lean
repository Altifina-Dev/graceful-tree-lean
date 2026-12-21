import Cut.SlicePlaced

/-!
Prescribe every supplier in the plan and all signed offsets from
both references. The number of positions fits the allowance used
for the choice of distinct components.
-/

namespace Cut.Ends
open ScaleHigh Finset

def donors (S : ℤ) :=
  ((univ : Finset Bool) ×ˢ Icc (-mu S) (mu S)).image (fun p => reference S p.1 p.2)

variable {S : ℤ} {z : Slot} {ss : List Slot} {rows : List Leaf}

theorem mem_donors : z ∈ donors S ↔ ∃ i, |i| ≤ mu S ∧ z = reference S z.high i := by
  constructor
  · intro h
    obtain ⟨⟨b,i⟩,hp,rfl⟩ := mem_image.mp h
    exact ⟨i,abs_le.mpr (mem_Icc.mp (mem_product.mp hp).2),rfl⟩
  rintro ⟨i,hi,e⟩
  exact mem_image.mpr ⟨(z.high,i),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr
    (abs_le.mp hi)⟩,e.symm⟩

theorem donor_count (a : Large S) : ((donors S).card : ℤ) ≤ 2*(2*mu S+1) := by
  have cmp : (donors S).card ≤ ((univ : Finset Bool) ×ˢ Icc (-mu S) (mu S)).card :=
    card_image_le
  rw [card_product,card_univ,Fintype.card_bool,Int.card_Icc] at cmp
  have := a.mu_min
  omega

theorem fixed_list (plan : Plan S ss rows) :
    ∃ xs : List Slot, xs.Nodup ∧ (xs.length : ℤ) ≤ 5000*mu S ∧
      ∀ z, z ∈ xs ↔ Slice.fixed S z := by
  refine ⟨(ss.toFinset ∪ donors S).toList,nodup_toList _,?_,?_⟩
  · have := plan.slot_count
    have := donor_count plan.large
    have := card_union_le ss.toFinset (donors S)
    have := ss.toFinset_card_le
    rw [length_toList]
    omega
  intro z
  rw [mem_toList,mem_union,List.mem_toFinset,plan.positions,mem_donors]
  rfl

#print axioms fixed_list

end Cut.Ends
