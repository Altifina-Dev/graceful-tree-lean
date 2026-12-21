import Cut.BoundaryCharge

/-!
A parent p at even half-coordinate receives all physical entries of
one pack. Taking lengths preserves the pack, with a possible reversal.
The parent is charged at most three times.
-/

namespace Cut.Boundary
open ScaleHigh Piles List

def batch (p j : ℤ) := (pack j).map (fun z => (2*p,z))

theorem batch_paid (p j : ℤ) (even : p%2 = 0) (i : Bool) :
    ((batch p j).map (read i)).Perm (pack (if i then j else |j-p|)) := by
  rw [batch,map_map]
  cases i
  · simp only [Bool.false_eq_true,↓reduceIte]
    by_cases le : j ≤ p
    · have eq : ((pack j).map (read false ∘ (fun z => (2*p,z)))) =
          (pack j).map (2*p-·) := by
        apply map_congr_left
        intro z hz
        have lo := pack_range hz
        have top : z ≤ 2*p := by
          by_cases g : j = p
          · rw [g,pack_single even,mem_singleton] at hz
            exact hz.le
          · omega
        change fee (2*p,z) = 2*p-z
        rw [fee_eq]
        change |z-2*p| = 2*p-z
        rw [abs_eq_max_neg]
        omega
      rw [eq,abs_of_nonpos (by omega),neg_sub]
      exact pack_reflect even _
    · have eq : ((pack j).map (read false ∘ (fun z => (2*p,z)))) =
          (pack j).map (2*(-p)+·) := by
        apply map_congr_left
        intro z hz
        have lo := pack_range hz
        change fee (2*p,z) = 2*(-p)+z
        rw [fee_eq]
        change |z-2*p| = 2*(-p)+z
        rw [abs_eq_max_neg]
        omega
      rw [eq,pack_shift (by omega),abs_of_nonneg (by omega),show -p+j=j-p by omega]
  · change ((pack j).map id).Perm (pack j)
    rw [map_id]

variable {α : Type*} {eligible : ℤ → Prop} {n : ℕ} {us : List α}

theorem paid_batches (p j : α → ℤ) (even : ∀ u ∈ us, p u%2 = 0) (i : Bool) :
    ((us.flatMap (fun u => batch (p u) (j u))).map (read i)).Perm
      ((us.map (fun u => if i then j u else |j u-p u|)).flatMap pack) := by
  induction us with
  | nil => exact Perm.refl _
  | cons u us ih =>
    rw [flatMap_cons,map_append,map_cons,flatMap_cons]
    exact (batch_paid _ _ (even u mem_cons_self) i).append
      (ih (fun _ hu => even _ (mem_cons_of_mem u hu)))

private theorem cost_batches (p j : α → ℤ) (us : List α) (z : ℤ) :
    ((us.flatMap (fun u => batch (p u) (j u))).map Prod.fst).count z ≤
      3 * (us.filter (fun u => 2*p u == z)).length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [flatMap_cons,map_append,List.count_append,filter_cons]
    split
    · rw [length_cons]
      have size := @count_le_length ℤ _ z ((batch (p u) (j u)).map Prod.fst)
      rw [length_map,batch,length_map] at size
      have := pack_size (j u)
      unfold batch at *
      omega
    · rename_i e
      have miss : z ∉ (batch (p u) (j u)).map Prod.fst := by
        intro hit
        obtain ⟨r,hr,rfl⟩ := mem_map.mp hit
        obtain ⟨w,_,rfl⟩ := mem_map.mp hr
        exact e (beq_self_eq_true _)
      rw [count_eq_zero_of_not_mem miss,zero_add]
      exact ih

theorem charges_batches (p j : α → ℤ)
    (allowed : ∀ u ∈ us, eligible (2*p u))
    (bound : ∀ u ∈ us, (us.filter (fun v => 2*p v == 2*p u)).length ≤ n) :
    Charges eligible (3*n) (us.flatMap (fun u => batch (p u) (j u))) := by
  constructor
  · intro r hr
    obtain ⟨u,hu,hit⟩ := mem_flatMap.mp hr
    obtain ⟨w,_,rfl⟩ := mem_map.mp hit
    exact allowed _ hu
  · intro z
    apply (cost_batches p j us z).trans
    apply Nat.mul_le_mul_left
    by_cases hit : z ∈ us.map (fun u => 2*p u)
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hit
      exact bound _ hu
    · rw [filter_eq_nil_iff.mpr (fun u hu eq => hit
        (mem_map.mpr ⟨u,hu,beq_iff_eq.mp eq⟩))]
      exact Nat.zero_le _

#print axioms paid_batches
#print axioms charges_batches

end Cut.Boundary
