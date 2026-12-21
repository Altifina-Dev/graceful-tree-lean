import Cut.MixDiffuseBoth
import Cut.MixDiffusePositions

/-!
Each form value specifies a physical resource. Only a bounded
number of batches claim it and each contains at most twelve rows.
This supplies every load bound for the spreading argument.
-/

namespace Cut.MixDiffuse

open Finset MixWeight MixRepair MixMark
open scoped Classical
noncomputable section

variable {path : Bool} {X : Type*} {d : ℕ}

theorem flatten (xs : List X) (r : X → List Row) (f : Row → ℝ) :
    ((xs.flatMap r).map f).sum = (xs.map (fun x => ((r x).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

theorem indicator_le (xs : List Row) (g : Row → ℤ) (c : ℤ) :
    (xs.map (fun x => if g x = c then (1:ℝ) else 0)).sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add ih (by split <;> norm_num)

variable [Fintype X] (p : Store path X d)

def allRows := univ.toList.flatMap p.rows

theorem computed (f : Row → ℝ) :
    ((allRows p).map f).sum = ∑ x : X, ((p.rows x).map f).sum := by
  rw [allRows,flatten,sum_map_toList]

theorem tested (v : Resource) (g : Row → ℤ) (c : ℤ)
    (forces : ∀ r, g r = c → v ∈ useAll path (r.assets path)) :
    ((allRows p).map (fun r => if g r = c then (1:ℝ) else 0)).sum ≤ (d:ℝ)*12 := by
  rw [computed]
  obtain ⟨s,h,cap⟩ := p.incidence.cover v
  let f (r : Row) := if g r = c then (1:ℝ) else 0
  have eq : ∑ x : X, ((p.rows x).map f).sum = ∑ x ∈ s, ((p.rows x).map f).sum := by
    refine (sum_subset (subset_univ s) ?_).symm
    intro x _ no
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    apply if_neg
    intro e
    apply no
    apply cap x
    obtain ⟨y,hy,m⟩ := mem_useAll.mp (forces r e)
    exact mem_useAll.mpr ⟨y,List.mem_flatMap.mpr ⟨r,hr,hy⟩,m⟩
  apply eq.trans_le
  have b (x) (_ : x ∈ s) : ((p.rows x).map f).sum ≤ 12 :=
    (indicator_le (p.rows x) g c).trans (by exact_mod_cast p.size x)
  apply (sum_le_card_nsmul s _ _ b).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem enough (α : ℝ) (pos : 0 ≤ α) :
    Enough ((allRows p).map (tuple path)) α (α * ((d:ℝ)*12)) := by
  intro i j req c
  rw [List.map_map]
  apply mul_le_mul_of_nonneg_left _ pos
  exact tested p (resource i j c) (fun r => form i j (tuple path r)) c
    (fun r e => e ▸ use_form i j r req)

#print axioms enough

end
end Cut.MixDiffuse
