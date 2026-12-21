import Cut.ManyDigit

/-! The allowed fraction of low digit holes is fixed after the
number of high digits. It can therefore absorb the full cost of
the contraction without any dependence on the low width. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

def price (b : ℕ) := 36*(8^(b+1)*size b)

theorem charge_room {b r : ℕ} (big : price b ≤ r) :
    12*(8^(b+1)*(2*size b + size b*(r/price b))) ≤ r := by
  have p := size_pos b
  have pos : 0 < price b := by unfold price; positivity
  have le : 1 ≤ r/price b := (Nat.le_div_iff_mul_le pos).mpr (by rwa [one_mul])
  have hot := Nat.mul_le_mul_left (2*size b) le
  rw [mul_one] at hot
  calc
    _ ≤ 12*(8^(b+1)*(2*size b*(r/price b)+size b*(r/price b))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hot le_rfl))
    _ = price b * (r/price b) := by
      generalize r / price b = x
      unfold price
      ring
    _ ≤ r := Nat.mul_div_le _ _

variable {b r : ℕ} {a : ℝ}

theorem gap {n : ℕ} (positive : 0 < a) (big : price b ≤ r)
    (tiny : 33*a*price b ≤ 1) (many : (1-11*a)*size r ≤ n) :
    size r ≤ n + r/price b := by
  have p := size_pos b
  have pos : 0 < price b := by unfold price; positivity
  have large : (size r:ℝ) ≤ 3*r := by
    exact_mod_cast (show size r ≤ 3*r by unfold size; omega)
  have pay : 11*a*size r*price b ≤ (r:ℝ) := by
    calc
      _ ≤ 11*a*(3*r)*price b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left large (by positivity)) (by positivity)
      _ = 33*a*price b*r := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) tiny
  have c : size r * price b ≤ n * price b + r := by
    have d := mul_le_mul_of_nonneg_right many (Nat.cast_nonneg (α:=ℝ) (price b))
    exact_mod_cast (show (size r:ℝ) * price b ≤ (n:ℝ) * price b + r by linarith)
  rw [← Nat.sub_le_iff_le_add', Nat.le_div_iff_mul_le pos,Nat.sub_mul]
  omega

theorem low_budget (b : ℕ) (τ : ℝ) (pt : 0 < τ) (small : τ ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ 12*a ≤ τ ∧ ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      ∃ B, Family r a B ∧ (1-τ)*size r*Real.log (size r) ≤ Real.log B.card ∧
        (∀ L ∈ B, size r ≤ L.length + r/price b) ∧
        12*(8^(b+1)*(2*size b + size b*(r/price b))) ≤ r := by
  have s := size_pos b
  have p : 0 < price b := by unfold price; positivity
  let a := min (τ/12) (1/(33*price b))
  have pos : 0 < a := by unfold a; positivity
  have ta : 12*a ≤ τ := by have : a ≤ τ/12 := min_le_left _ _; linarith
  have tiny : 33*a*price b ≤ 1 := by
    have v : a ≤ 1/(33*price b) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 33*(price b:ℝ))).mp v]
  obtain ⟨N,g⟩ := low a pos (by linarith)
  refine ⟨a,pos,ta,N+price b,?_⟩
  intro r hr
  obtain ⟨B,h,le⟩ := g r (by omega)
  refine ⟨B,h,?_,fun L hl => gap pos (by omega) tiny (h.large L hl),charge_room (by omega)⟩
  have lp : 0 ≤ Real.log (size r) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ size r from size_pos _))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_left ta 1) (Nat.cast_nonneg _)) lp).trans le

#print axioms low_budget
end
end Cut.Many
