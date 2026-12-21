import Cut.SlotRanges
import Mathlib.Data.List.Sort

/-! Arrange all high slots in decreasing depth, followed by all low
slots in increasing depth. This uses one sorting key for both sides. -/

namespace Cut.Slice
open ScaleHigh List

variable {V : Type*}

private theorem sort_key (v : V → ℤ) (xs : List V) :
    ∃ ys : List V, ys.Perm xs ∧ ys.Pairwise (fun i j => v i ≤ v j) := by
  let le (x y : V) := decide (v x ≤ v y)
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => Int.le_trans
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Int.le_total _ _
  refine ⟨_,mergeSort_perm xs le,?_⟩
  simpa only [le,decide_eq_true_eq] using sorted_mergeSort tr total xs

private theorem realize {xs : List V} (nd : xs.Nodup) {ys : List Slot}
    (len : xs.length = ys.length) : ∃ g : V → Slot, xs.map g = ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    rw [eq_nil_of_length_eq_zero len.symm]
    exact ⟨fun _ => zero,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨no,tail⟩ := nodup_cons.mp nd
      obtain ⟨g,eq⟩ := ih tail (Nat.succ.inj len)
      refine ⟨Function.update g x y,?_⟩
      rw [map_cons,Function.update_self,← eq]
      exact congrArg (List.cons y) (map_inj_left.mpr
        (fun z hz => Function.update_of_ne (by rintro rfl; contradiction) _ _))

private theorem aligned {xs : List V} {v : V → ℤ} {g : V → Slot}
    (i : xs.Pairwise (fun x y => v x ≤ v y))
    (d : xs.Pairwise (fun x y => slotOrder (g x) ≤ slotOrder (g y))) :
    ∀ x ∈ xs, ∀ y ∈ xs, v x < v y → slotOrder (g x) ≤ slotOrder (g y) := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    obtain ⟨a,b⟩ := pairwise_cons.mp i
    obtain ⟨p,q⟩ := pairwise_cons.mp d
    intro x hx y hy e
    rcases mem_cons.mp hx with rfl | m <;> rcases mem_cons.mp hy with rfl | n
    · exact le_rfl
    · exact p y n
    · exact (e.not_ge (a x m)).elim
    exact ih b q x m y n e

theorem ordered_slots (B : Finset V) (v : V → ℤ) (slots : List Slot)
    (len : B.card = slots.length) :
    ∃ g : V → Slot, (B.toList.map g).Perm slots ∧
      ∀ x ∈ B, ∀ y ∈ B, v x < v y → slotOrder (g x) ≤ slotOrder (g y) := by
  obtain ⟨xs,p,h⟩ := sort_key v B.toList
  obtain ⟨ys,q,k⟩ := sort_key slotOrder slots
  obtain ⟨g,e⟩ := realize (ys := ys) (p.symm.nodup B.nodup_toList)
    (by rw [p.length_eq,q.length_eq,Finset.length_toList,len])
  rw [← e,pairwise_map] at k
  rw [← e] at q
  exact ⟨g,(p.symm.map _).trans q,fun x hx y hy =>
    aligned h k x (p.symm.subset (Finset.mem_toList.mpr hx))
      y (p.symm.subset (Finset.mem_toList.mpr hy))⟩

#print axioms ordered_slots

end Cut.Slice
