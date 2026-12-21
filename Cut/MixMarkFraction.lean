import Cut.MixRepairEdit
import Cut.MixMarkRates

/-!
Each edit costs a bounded number of ordinary rows. Choose a
positive edit fraction after the rate for intact batches, and
before the rate of the additional individual offers.
-/

namespace Cut.MixMark
open MixRepair MixMenu
noncomputable section

def charge (r : ℕ) := 10^8 * (cost (25*r) + 1)

theorem charge_bound (e b r : ℕ) :
    budget (25*r) (e + 73*b) + b + 1 ≤ charge r * (e+b+1) := by
  let k := cost (25*r)
  unfold budget signCost charge
  have aux := Nat.mul_le_mul_left k (show
      25*(e+73*b) + 6*(1+450*(25*(e+73*b)+6)) ≤ 10^8 * (e+b+1) by omega)
  rw [show 10^8 * (cost (25*r) + 1) * (e+b+1) =
    k*(10^8*(e+b+1)) + 10^8*(e+b+1) by unfold k; ring]
  unfold k at aux ⊢
  omega

def fraction (r : ℕ) (θ : ℝ) :=
  θ^24 / (10^7 * ((charge r:ℝ)+1) * ((r:ℝ)+1))

theorem fraction_pos (r : ℕ) {θ : ℝ} (pos : 0 < θ) :
    0 < fraction r θ := by unfold fraction; positivity

theorem fraction_cap (r : ℕ) {θ : ℝ} (pos : 0 < θ)
    {M K : ℕ} (size : M ≤ r*K) :
    10^7 * ((charge r:ℝ)+1) * (fraction r θ * M) ≤ θ^24 * K := by
  have cnt : (M : ℝ) ≤ ((r:ℝ)+1)*K := by
    exact_mod_cast size.trans (Nat.mul_le_mul_right K (Nat.le_succ r))
  have p := fraction_pos r pos
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cnt p.le)
    (by positivity)) ?_
  unfold fraction
  exact le_of_eq (by field_simp)

#print axioms charge_bound
#print axioms fraction_cap

end
end Cut.MixMark
