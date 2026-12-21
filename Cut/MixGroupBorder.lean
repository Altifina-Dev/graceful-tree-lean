import Cut.MixGroupGrid

/-!
Only the first few labels of a block can cause a crossing.
We may discard every outcome that uses such a label, even if
the label itself has no contact. This costs one load per label.
-/

namespace Cut.MixSelect
open MixMenu Pick Finset
open scoped Classical
noncomputable section

def border (M W k : ℕ) :=
  (range (M/W+1)).biUnion fun i => Ico ((W:ℤ)*i) ((W:ℤ)*i+k)

variable {M W k : ℕ} {y c : ℤ}

theorem border_size (M W k : ℕ) : (border M W k).card ≤ (M/W+1)*k := by
  unfold border
  refine (card_biUnion_le_card_mul _ _ k ?_).trans_eq (by rw [card_range])
  intro i _
  rw [Int.card_Ico]
  omega

theorem border_small {a : ℕ} (width : 2*a*k ≤ W) (large : W ≤ M) :
    a * (border M W k).card ≤ M := by
  have cmp := Nat.mul_le_mul_right (M/W+1) width
  rw [Nat.mul_add W,Nat.mul_one,Nat.mul_comm W (M/W)] at cmp
  have le := Nat.div_mul_le_self M W
  have twice : 2*(a*((M/W+1)*k)) = 2*a*k*(M/W+1) := by ring
  exact (Nat.mul_le_mul_left a (border_size M W k)).trans (by omega)

theorem same_block (pos : 0 < W) (lo : 0 ≤ c) (high : c ≤ k)
    (low : 0 ≤ y) (le : y ≤ M) (out : y ∉ border M W k) :
    y/W = (y-c)/W := by
  have w : 0 < (W:ℤ) := by exact_mod_cast pos
  have non : 0 ≤ y/W := Int.ediv_nonneg low w.le
  let i := (y/W).toNat
  have eq : (i:ℤ) = y/W := Int.toNat_of_nonneg non
  have left : (W:ℤ)*i ≤ y := by
    rw [eq]
    have := Int.emod_add_mul_ediv y W
    have := Int.emod_nonneg y w.ne'
    omega
  have ok : i ∈ range (M/W+1) := by
    have small : i*W ≤ M := by
      rw [Nat.mul_comm]
      exact_mod_cast left.trans le
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le pos).mpr small))
  have stay : (W:ℤ)*i+k ≤ y :=
    le_of_not_gt fun h => out (mem_biUnion.mpr ⟨i,ok,mem_Ico.mpr ⟨left,h⟩⟩)
  apply le_antisymm
  · rw [← eq,Int.le_ediv_iff_mul_le w,mul_comm]
    omega
  exact Int.ediv_le_ediv (by omega) (by omega)

#print axioms border_small
#print axioms same_block

end
end Cut.MixSelect
