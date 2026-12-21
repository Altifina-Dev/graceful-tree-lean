import Cut.ManyGrid

/-! Fix the high digit plan before taking the full interval large.
The proportion of ordinary high rows can be made arbitrarily close
to one, with all center and reserve constraints satisfied. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

structure Plan (b h D : ℕ) (τ : ℝ) (R S : List Row) : Prop where
  grid : Grid b h R S
  room : R.length*D ≤ h
  fit : h ≤ b
  bulk : (1-τ)*size b ≤ S.length

theorem plan {D N : ℕ} (pd : 0 < D)
    (matchIt : ∀ b, N ≤ b → Exchange.MatchCentered b (b/D))
    (τ : ℝ) (pt : 0 < τ) :
    ∃ b h R S, Plan b h D τ R S := by
  let K := 200+18*D
  let C := 2*K+19
  obtain ⟨l,pl⟩ := exists_nat_gt ((C:ℝ)/τ)
  let L := 4 + N + K + C*D + l
  let b := L^3
  let h := K*L^2
  have large : 4 ≤ L := by unfold L; omega
  have square : 1 ≤ L^2 := by nlinarith
  have lb : L ≤ b := by
    unfold b
    rw [pow_succ]
    exact le_mul_of_one_le_left (Nat.zero_le _) square
  have mid : h ≤ b := by
    unfold b h
    rw [pow_succ,mul_comm K]
    exact Nat.mul_le_mul_left _ (by unfold L; omega)
  obtain ⟨E,base,few⟩ := sparse_basis L h large
    (Nat.mul_le_mul_right _ (show 200 ≤ K by unfold K; omega))
  have small : size h + 6*E.card ≤ C*L^2 := by
    unfold size h C
    rw [add_mul (2*K) 19,mul_assoc 2 K]
    omega
  have cost : C*L^2 ≤ b/D := by
    rw [Nat.le_div_iff_mul_le pd,mul_right_comm,show b = L*L^2 by unfold b; ring]
    exact Nat.mul_le_mul_right _ (by unfold L; omega)
  obtain ⟨R,S,g,cap,num⟩ := grid base (matchIt b (by unfold L at lb; omega)) (small.trans cost)
  refine ⟨b,h,R,S,⟨g,?_,mid,?_⟩⟩
  · have z : R.length ≤ 18*L^2 := by omega
    unfold h K
    rw [add_mul,mul_right_comm 18]
    exact (Nat.mul_le_mul_right D z).trans (Nat.le_add_left _ _)
  have pay : (C:ℝ) ≤ L*τ := by
    apply (div_le_iff₀ pt).mp
    exact pl.le.trans (by exact_mod_cast (show l ≤ L by unfold L; omega))
  have enough : ((C*L^2:ℕ):ℝ) ≤ τ * size b := by
    push_cast
    calc
      _ ≤ (L*τ)*L^2 := mul_le_mul_of_nonneg_right pay (by positivity)
      _ = τ*b := by unfold b; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (show b ≤ size b by unfold size; omega)) pt.le
  have n : (size b:ℝ) ≤ S.length + ((C*L^2:ℕ):ℝ) := by
    exact_mod_cast (show size b ≤ S.length + C*L^2 by unfold b; omega)
  linarith

#print axioms plan
end
end Cut.Many
