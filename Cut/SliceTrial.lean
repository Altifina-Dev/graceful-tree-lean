import Cut.SliceExtend

/-!
Extra vertices are placed high. A forbidden old length excludes
at most three trials per neighbor, and two neighbors can exclude
their midpoint. This works even if a known neighbor is low.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh
open scoped Classical

def same (t : ℤ) (y z : Slot) := cost ⟨true,t⟩ y = cost ⟨true,t⟩ z

theorem bad_length {t : ℤ} {y z : Slot} (e : cost ⟨true,t⟩ y = z) :
    t ∈ ({y.depth+z.depth,y.depth-z.depth,z.depth-y.depth} : Finset ℤ) := by
  have a := congrArg Slot.depth e
  unfold cost at a
  split at a <;> simp [abs_eq_max_neg] at * <;> omega

theorem midpoint {t : ℤ} {y z : Slot} (ne : y ≠ z) (e : same t y z) :
    t = (y.depth+z.depth)/2 := by
  obtain ⟨a,u⟩ := y
  obtain ⟨b,v⟩ := z
  cases a <;> cases b <;> simp [same,cost,abs_eq_max_neg] at * <;> omega

noncomputable def excluded (Y E : Finset Slot) :=
  Y.biUnion fun y => E.biUnion fun z =>
    ({y.depth+z.depth,y.depth-z.depth,z.depth-y.depth} : Finset ℤ)

noncomputable def middle (Y : Finset Slot) :=
  Y.biUnion fun y => Y.image fun z => (y.depth+z.depth)/2

theorem cost_bound (Y E : Finset Slot) :
    (excluded Y E).card ≤ Y.card * (E.card * 3) := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact (card_insert_le _ _).trans (by rw [card_singleton])

theorem middle_bound (Y : Finset Slot) : (middle Y).card ≤ Y.card * Y.card := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun _ _ => card_image_le)

theorem trial (X Y E : Finset Slot) (D : Finset ℤ)
    (room : X.card + Y.card*(E.card*3) + Y.card*Y.card < D.card) :
    ∃ t ∈ D, (⟨true,t⟩ : Slot) ∉ X ∧
      (∀ y ∈ Y, cost ⟨true,t⟩ y ∉ E) ∧ Set.InjOn (cost ⟨true,t⟩) (Y : Set Slot) := by
  let B := X.image Slot.depth ∪ excluded Y E ∪ middle Y
  have cmp : B.card < D.card := by
    apply lt_of_le_of_lt _ room
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le (cost_bound _ _))) (middle_bound _))
  obtain ⟨t,ht,free⟩ := not_subset.mp (fun h => cmp.not_ge (card_le_card h))
  have ne := not_or.mp (mt mem_union.mpr free)
  have f := not_or.mp (mt mem_union.mpr ne.1)
  refine ⟨t,ht,fun h => f.1 (mem_image_of_mem Slot.depth h),?_,?_⟩
  · intro y hy hz
    exact f.2 (mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨_,hz,bad_length rfl⟩⟩)
  intro y hy z hz e
  by_contra n
  exact ne.2 (mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,hz,(midpoint n e).symm⟩⟩)

end Cut.Slice
