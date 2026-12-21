import Cut.MixWeightBase

/-! Exact cumulative masses at each integral threshold k. In folded
coordinates the four denominators are 3, 6, 4 and 12. -/

noncomputable section
namespace Cut.MixWeight

def fold (H c n : ℤ) := |2*c*H-(2*n+1)| / (2*c)

def Test (H k : ℤ) := 0 < H ∧ 0 ≤ k ∧ k ≤ H

variable {H k : ℤ}

private theorem folded (p : Test H k) {c : ℤ}
    (d : c = 3 ∨ c = 6 ∨ c = 4 ∨ c = 12) :
    below H (fold H c) k =
      triangle H (min (6*H) (c*(H+k))) - triangle H (min (6*H) (c*(H-k))) := by
  obtain ⟨_,_,_⟩ := p
  apply interval_mass
  · rcases d with rfl|rfl|rfl|rfl <;> omega
  · rcases d with rfl|rfl|rfl|rfl <;> omega
  intro n _
  rcases d with rfl|rfl|rfl|rfl <;> simp only [fold,abs_eq_max_neg] <;> omega

theorem fold_three (p : Test H k) : below H (fold H 3) k = U H k := by
  rw [folded p (.inl rfl)]
  obtain ⟨h,_,_⟩ := p
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  rw [min_eq_right (by omega),min_eq_right (by omega)]
  unfold triangle U
  push_cast
  field_simp
  ring

theorem fold_six (p : Test H k) : below H (fold H 6) k = U H k + F H k := by
  rw [folded p (.inr (.inl rfl))]
  obtain ⟨h,_,_⟩ := p
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  rw [min_eq_left (by omega),min_eq_right (by omega)]
  unfold triangle F U
  push_cast
  field_simp
  ring

theorem fold_four (p : Test H k) : below H (fold H 4) k = U H k + G H k / 9 := by
  rw [folded p (.inr (.inr (.inl rfl)))]
  obtain ⟨h,_,_⟩ := p
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  rw [min_eq_right (show 4*(H-k) ≤ 6*H by omega)]
  by_cases e : 2*k ≤ H
  · rw [min_eq_right (by omega),G,if_pos e]
    unfold triangle U
    push_cast
    field_simp
    ring
  rw [min_eq_left (by omega),G,if_neg e]
  unfold triangle U
  push_cast
  field_simp
  ring

theorem fold_twelve (p : Test H k) : below H (fold H 12) k = U H k + G H k := by
  rw [folded p (.inr (.inr (.inr rfl)))]
  obtain ⟨h,_,_⟩ := p
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  rw [min_eq_left (by omega)]
  by_cases e : 2*k ≤ H
  · rw [min_eq_left (by omega),G,if_pos e]
    ring
  rw [min_eq_right (by omega),G,if_neg e]
  unfold triangle U
  push_cast
  field_simp
  ring

theorem t_mass (p : Test H k) :
    below H (fun n => n/6) k = U H k - F H k := by
  obtain ⟨h,a,b⟩ := p
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  rw [interval_mass (a := 0) (b := 6*k) le_rfl (by omega)
    (fun n hn => by have := mem_samples.mp hn; omega),
    min_eq_right (by omega),min_eq_right (by omega)]
  unfold triangle F U
  push_cast
  field_simp
  ring

theorem half_mass (p : Test H k) :
    below H (fun n => n/12) k = U H k + G H k - 4*F H k := by
  obtain ⟨h,a,b⟩ := p
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  rw [interval_mass (a := 0) (b := 12*k) le_rfl (by omega)
    (fun n hn => by have := mem_samples.mp hn; omega),
    min_eq_right (show 0 ≤ 6*H by omega)]
  by_cases e : 2*k ≤ H
  · rw [min_eq_right (by omega),G,if_pos e]
    unfold triangle F U
    push_cast
    field_simp
    ring
  rw [min_eq_left (by omega),G,if_neg e]
  unfold triangle F U
  push_cast
  field_simp
  ring

#print axioms fold_four
#print axioms half_mass

end Cut.MixWeight
