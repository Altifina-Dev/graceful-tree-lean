import Cut.Quota

/-!
The four progressions of depths in the donor construction.
Depths are measured relative to `M`. Their midpoint is at relative depth `W`.
-/

namespace Cut.Hall
open Walk

namespace Grid

def num (W i : ℤ) := ((if (W - 2) % 4 = i then W - 2 else W) - i + 3).toNat / 4

def part (M W i : ℤ) := stripSegment (2 * (M + W)) (M + i) (num W i)
def center (M W : ℤ) : Set ℤ := {M + W - 2, M + W, M + W + 2}

variable {M W i j x : ℤ}

private theorem progression (hi : 0 ≤ i) (hi' : i < 4) :
    (∃ k : ℤ, 0 ≤ k ∧ k < num W i ∧ x = i + 4 * k) ↔
      0 ≤ x ∧ x < W ∧ x ≠ W - 2 ∧ x % 4 = i := by
  constructor
  · rintro ⟨k, hk, hk', rfl⟩
    unfold num at hk'
    have hmod : (i + 4 * k) % 4 = i := by omega
    split at hk' <;> omega
  · rintro ⟨hx, hx', hne, hmod⟩
    refine ⟨x / 4, by omega, ?_, by omega⟩
    unfold num
    split <;> omega

theorem mem_part (hi : 0 ≤ i) (hi' : i < 4) :
    x ∈ part M W i ↔
      ∃ t : ℤ, 0 ≤ t ∧ t < W ∧ t ≠ W - 2 ∧ t % 4 = i ∧
        (x = M + t ∨ x = 2 * (M + W) - (M + t)) := by
  constructor
  · rintro ⟨k, hk, hk', he⟩
    have ht := (progression (W := W) (x := i + 4 * k) hi hi').mp ⟨k, hk, hk', rfl⟩
    exact ⟨_, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, by omega⟩
  · rintro ⟨t, ht, ht', hn, hm, he⟩
    obtain ⟨k, hk, hk', e⟩ := (progression hi hi').mpr ⟨ht, ht', hn, hm⟩
    exact ⟨k, hk, hk', by omega⟩

theorem part_disjoint (M W : ℤ) (hi : 0 ≤ i) (hi' : i < 4)
    (hj : 0 ≤ j) (hj' : j < 4) (ne : i ≠ j) : Disjoint (part M W i) (part M W j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u, hu, hu', _, hmu, he⟩ := (mem_part hi hi').mp hx
  obtain ⟨v, hv, hv', _, hmv, he'⟩ := (mem_part hj hj').mp hy
  have : u = v := by omega
  exact ne (hmu.symm.trans ((congrArg (fun t => t % 4) this).trans hmv))

theorem center_disjoint (M W : ℤ) (hi : 0 ≤ i) (hi' : i < 4) :
    Disjoint (center M W) (part M W i) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨t, ht, ht', hn, _, he⟩ := (mem_part hi hi').mp hy
  simp [center] at hx
  omega

theorem cover (M : ℤ) (hw : 2 ≤ W) :
    center M W ∪ part M W 0 ∪ part M W 1 ∪ part M W 2 ∪ part M W 3 =
      Set.Icc M (2 * (M + W) - M) := by
  have sub (i : ℤ) (hi : 0 ≤ i) (hi' : i < 4) :
      part M W i ⊆ Set.Icc M (2 * (M + W) - M) := by
    intro x hx
    obtain ⟨t, ht, ht', _, _, he⟩ := (mem_part hi hi').mp hx
    exact ⟨by omega, by omega⟩
  ext x
  constructor
  · rintro ((((hx | hx) | hx) | hx) | hx)
    · simp [center] at hx
      exact ⟨by omega, by omega⟩
    · exact sub 0 (by decide) (by decide) hx
    · exact sub 1 (by decide) (by decide) hx
    · exact sub 2 (by decide) (by decide) hx
    · exact sub 3 (by decide) (by decide) hx
  · rintro ⟨h₁, h₂⟩
    by_cases hc : x ∈ center M W
    · exact Or.inl (Or.inl (Or.inl (Or.inl hc)))
    simp [center] at hc
    let t := min (x - M) (2 * (M + W) - x - M)
    have hmem : x ∈ part M W (t % 4) := by
      apply (mem_part (by omega) (by omega)).mpr
      unfold t
      exact ⟨_, by omega, by omega, by omega, rfl, by omega⟩
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> rw [h] at hmem
    · exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
    · exact Or.inl (Or.inl (Or.inr hmem))
    · exact Or.inl (Or.inr hmem)
    · exact Or.inr hmem

theorem below_mid (M : ℤ) (hw : 8 ≤ W) (hi : 0 ≤ i) (hi' : i < 4) :
    2 * ((M + i) + 4 * ((num W i : ℤ) - 1)) < 2 * (M + W) := by
  unfold num
  split <;> omega

theorem total_num (hw : 8 ≤ W) :
    ((num W 0 + num W 1 + num W 2 + num W 3 : ℕ) : ℤ) = W - 1 := by
  unfold num
  split_ifs <;> omega

theorem class_space {D μ r : ℕ} (hr : 0 < r) (scale : D ≤ r * μ)
    (large : 10 * baseCost μ r ≤ 2 * W + 1) (hi : 0 ≤ i) (hi' : i < 4) :
    baseCost μ r + (4 * D + 2) ≤ 2 * (num W i : ℤ) := by
  have hr' : 1 ≤ (r : ℤ) ^ 3 := by rw [← Nat.cast_pow]; exact_mod_cast Nat.pow_pos hr
  have hd : (D : ℤ) ≤ μ * (r : ℤ) ^ 3 := by
    have h : D ≤ μ * r ^ 3 := (scale.trans_eq (Nat.mul_comm r μ)).trans
      (Nat.mul_le_mul_left μ (Nat.le_self_pow (by decide) r))
    exact_mod_cast h
  have c : 400000 * D + 200000 ≤ baseCost μ r := by
    rw [baseCost, show (4 * (μ : ℤ) + 2) * (100000 * r ^ 3) =
      400000 * (μ * (r : ℤ) ^ 3) + 200000 * r ^ 3 by ring]
    omega
  unfold num
  split <;> omega

end Grid

#print axioms Grid.cover
#print axioms Grid.total_num

end Cut.Hall
