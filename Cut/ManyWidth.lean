import Cut.ManyDigit

/-! Round down to a whole number of odd blocks. The exposed end
strips are bounded independently of the order. The logarithm of
the low width loses only an additive constant. -/

namespace Cut.Many
noncomputable section

structure Width (m b r : ℕ) (τ : ℝ) : Prop where
  large : radius r b ≤ m
  extent : m ≤ radius r (b+1)
  margin : size m ≤ size b * size r + 2*size b
  rows : (1-τ)*size m ≤ (size b:ℝ) * size r
  logs : (1-τ)*Real.log (size m) ≤ Real.log (size r)

theorem radius_eq (r b : ℕ) : radius r b = size b*r + b := by
  unfold radius size
  ring

theorem width (b n : ℕ) (τ : ℝ) (pt : 0 < τ) :
    ∃ M, ∀ m : ℕ, M ≤ m → ∃ r : ℕ, n ≤ r ∧ Width m b r τ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(size b:ℝ)/τ)
  obtain ⟨l,hl⟩ := large_log (Real.log (3*(size b:ℝ))/τ)
  refine ⟨radius (n+size b) b+k+l,?_⟩
  intro m hm
  let r := (m-b)/size b
  have p := size_pos b
  have big : size b*(n+size b)+b ≤ m := by rw [radius_eq] at hm; omega
  have nr : n+size b ≤ r := by
    unfold r
    rw [Nat.le_div_iff_mul_le p,mul_comm]
    omega
  have x : size b*r ≤ m-b := Nat.mul_div_le _ _
  have y : m-b < size b*r + size b := by
    rw [← Nat.mul_succ,mul_comm]
    exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have low : radius r b ≤ m := by rw [radius_eq]; omega
  have up : m ≤ radius r (b+1) := by
    have e : radius r (b+1) = radius r b + size r := by unfold radius; ring
    rw [e,radius_eq,show size r = 2*r+1 by rfl]
    omega
  have margin : size m ≤ size b * size r + 2*size b := by
    rw [← size_radius,radius_eq]
    change 2*m+1 ≤ 2*(size b*r+b)+1+2*size b
    omega
  have pay : 2*(size b:ℝ) ≤ size m*τ :=
    (div_le_iff₀ pt).mp (hk.le.trans (by exact_mod_cast (show k ≤ size m by unfold size; omega)))
  have carry : Real.log (3*(size b:ℝ)) ≤ Real.log (size m)*τ :=
    (div_le_iff₀ pt).mp (hl _ (by unfold size; omega))
  refine ⟨r,by omega,low,up,margin,?_,?_⟩
  · have c : (size m:ℝ) ≤ (size b:ℝ)*size r + 2*size b := by exact_mod_cast margin
    linarith
  have c : (size m:ℝ) ≤ (3*(size b:ℝ))*size r := by
    have large : 2*size b ≤ 2*size b*size r :=
      le_mul_of_one_le_right (Nat.zero_le _) (size_pos r)
    exact_mod_cast margin.trans ((Nat.add_le_add le_rfl large).trans_eq (by ring))
  have sp (t) : (0:ℝ) < size t := by exact_mod_cast size_pos t
  have log := Real.log_le_log (sp m) c
  rw [Real.log_mul (mul_pos (by norm_num) (sp b)).ne' (sp r).ne'] at log
  linarith

#print axioms width
end
end Cut.Many
