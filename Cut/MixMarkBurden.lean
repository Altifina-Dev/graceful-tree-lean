import Cut.MixMarkFraction

/-!
The demand on the two lists is linear in the edit count, with
an additive constant. One positive fraction covers both.
-/

namespace Cut.MixMark
open MixRepair MixMenu
noncomputable section

def bill (r e b : ℕ) := budget (25*r) (e + 73*b) + b

theorem bill_le {r e b : ℕ} {u : ℝ} (one : 1 ≤ u)
    (ex : (e:ℝ) ≤ 2*u) (edit : (b:ℝ) ≤ u) :
    (bill r e b:ℝ)+1 ≤ (charge r:ℝ) * (4*u) := by
  have a : (bill r e b:ℝ)+1 ≤ (charge r:ℝ) * ((e:ℝ)+b+1) := by
    unfold bill
    exact_mod_cast charge_bound e b r
  exact a.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem enough {M K n r : ℕ} (size : M ≤ r*K) (c : Rates (width r))
    {err : ℝ} (small : err ≤ fraction r c.θ*M) (one : 1 ≤ fraction r c.θ*M)
    (can : (n:ℝ)+1 ≤ (charge r:ℝ)*(4*(fraction r c.θ*M))) :
    2000*((n:ℝ)+err) < c.θ^6*K ∧ 10*(↑(1008*(6*n+3) : ℕ)+err) < c.θ^24*K := by
  have pos := c.pos.trans_le c.order
  have cap := fraction_cap r pos size
  have six := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one pos.le c.le_one (show 6 ≤ 24 by decide)) (Nat.cast_nonneg (α := ℝ) K)
  have dn := Nat.cast_nonneg (α := ℝ) n
  push_cast
  constructor <;> linarith only [dn,cap,can,small,one,six]

def Limited {r : ℕ} (c : Rates (width r)) :=
  c.ψ * (1000*((width r : ℝ)+1)) ≤ fraction r c.θ

theorem limit_rate (r t : ℕ) {ξ δ : ℝ} (pos : 0 < ξ) (cap : 0 < δ) :
    ∃ ψ : ℝ, ∃ h : 0 < ψ, ∃ s : ψ ≤ amplitude r t ξ,
      ψ ≤ δ ∧ Limited (rates h s) := by
  have p := ample r t pos
  have a := fraction_pos r p
  let ψ := min (amplitude r t ξ)
    (min δ (fraction r (amplitude r t ξ) / (1000*((width r:ℝ)+1))))
  have h : 0 < ψ := by unfold ψ; positivity
  refine ⟨ψ,h,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  exact (le_div_iff₀ (by positivity : 0 < 1000*((width r:ℝ)+1))).mp
    ((min_le_right _ _).trans (min_le_right _ _))

#print axioms enough
#print axioms limit_rate

end
end Cut.MixMark
