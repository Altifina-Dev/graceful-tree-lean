import Cut.MixWeightLabels

/-! The supply conditions and cumulative error use only the fixed
exchange type and the displayed finite ratios. -/

noncomputable section
namespace Cut.MixWeight

namespace Case

def factor (T : Case) := 1 + T.e/T.det*T.I.charge + T.b/T.det*T.II.charge

variable {T : Case} {H : ℤ}

private theorem scaled (p : T.Valid) (s n : ℕ) {c : ℝ} (pos : 0 < c)
    (many : 0 < n) (room : 8*(s : ℝ)*c ≤ n*T.det) :
    Fits (s/T.det*c) n := by
  have d := positive p
  refine ⟨by positivity,many,?_⟩
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ d]
  rwa [← mul_assoc]

theorem fits_first (p : T.Valid) (s n : ℕ) (many : 0 < n)
    (room : 8*(s : ℝ)*T.e ≤ n*T.det) : Fits (T.massI s) n :=
  scaled p s n T.coeff.1 many room

theorem fits_second (p : T.Valid) (s n : ℕ) (many : 0 < n)
    (room : 8*(s : ℝ)*T.b ≤ n*T.det) : Fits (T.massII s) n :=
  scaled p s n T.coeff.2 many room

theorem error_bound (p : T.Valid) (h : 0 < H) (d t s : ℕ) :
    T.error H d s ≤ ((d+t+s : ℕ)/(H : ℝ)) * T.factor := by
  have det := positive p
  have x := T.coeff.1
  have y := T.coeff.2
  have a : 0 ≤ T.I.charge := by unfold Deal.charge; positivity
  have b : 0 ≤ T.II.charge := by unfold Deal.charge; positivity
  have u : 0 ≤ T.e/T.det*T.I.charge := by positivity
  have v : 0 ≤ T.b/T.det*T.II.charge := by positivity
  rw [Case.error,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have f : (s : ℝ) ≤ d+(t : ℝ)+s := by
    exact le_add_of_nonneg_left (by positivity)
  have g : (d : ℝ)+s ≤ d+(t : ℝ)+s := by linarith
  apply le_trans _ (le_of_eq (show (d+(t : ℝ)+s) +
    (d+(t : ℝ)+s)*(T.e/T.det*T.I.charge) +
    (d+(t : ℝ)+s)*(T.b/T.det*T.II.charge) = ((d+t+s : ℕ) : ℝ) * T.factor by
    unfold factor
    push_cast
    ring))
  exact le_trans (le_of_eq (by unfold massI massII; ring))
    (add_le_add (add_le_add g (mul_le_mul_of_nonneg_right f u))
      (mul_le_mul_of_nonneg_right f v))

end Case

theorem Scheme.Valid.deviation {H : ℤ} {p : Scheme} (v : p.Valid) (h : 0 < H) :
    p.deviation H ≤ p.beta H * p.T.factor := by
  rw [Scheme.beta,p.size]
  exact Case.error_bound v.ok h p.paired p.contacts p.s

#print axioms Case.fits_first
#print axioms Case.fits_second
#print axioms Scheme.Valid.deviation

end Cut.MixWeight
