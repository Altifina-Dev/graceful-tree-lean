import Cut.Depths

/-!
The common free interval in Section 12.
The central positions are assigned first to enforce the two parity conditions.
-/

namespace Cut.Hall
open Finset Walk

namespace Grid

variable {C : Counts} {D μ r : ℕ} {a M W : ℤ}

private theorem singleton_assignment (a Q y d : ℤ) (h : Bool)
    (edge : ((a + y - Placement.parent a Q h d).natAbs : ℤ) = y) :
    ∃ G, Assignment G a Q {y} (if h then row d 1 else col d 1) := by
  let e : Entry := ⟨a + y, y, h, d⟩
  refine ⟨{e}, ?_, ?_, ?_, ?_⟩
  · rw [coe_singleton, Set.image_singleton, Set.bijOn_singleton]
  · rw [coe_singleton, Set.bijOn_singleton]
  · intro f hf
    obtain rfl := mem_singleton.mp hf
    exact edge
  · cases h <;> ext z <;>
      simp [tally, e, col, row, filter_singleton] <;> split_ifs <;> simp <;> omega

def removed (s t : ℤ) := col 0 (3 - s - t) + row 0 t + row 1 s

theorem center_assignment (a : ℤ) (hm : 0 < M) (hw : 8 ≤ W) {s t : ℤ}
    (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
    ∃ G, Assignment G a (2 * (M + W)) (center M W) (removed s t) := by
  let Q := 2 * (M + W)
  let m := M + W
  have large : 2 < m := by unfold m; omega
  have q : Q = 2 * m := rfl
  obtain ⟨L, hl⟩ := singleton_assignment a Q (m - 2) 0 false (by
    simp only [Placement.parent, Bool.false_eq_true, if_false]; omega)
  obtain ⟨Z, hz⟩ := singleton_assignment a Q m 0 (decide (t = 1)) (by
    unfold Placement.parent
    split <;> omega)
  obtain ⟨R, hr⟩ := singleton_assignment a Q (m + 2) s (decide (s = 1)) (by
    unfold Placement.parent
    simp only [decide_eq_true_eq]
    split <;> omega)
  have f := (hl.union hz (by simp)).union hr (by simp; omega)
  have eq : ({m - 2} ∪ {m} ∪ {m + 2} : Set ℤ) = center M W := by
    ext z
    simp [m, center]
    omega
  rw [eq] at f
  refine ⟨L ∪ Z ∪ R, ?_⟩
  convert f using 1
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    ext i <;> simp [removed, col, row] <;> split_ifs <;> omega

/-- Input counts indexed by parent offsets on the two sides. -/
structure Supply (C : Counts) (D μ r : ℕ) (W : ℤ) : Prop where
  positive : 1 ≤ μ
  small : μ ≤ D
  repeat_pos : 0 < r
  scale : D ≤ r * μ
  outside : ∀ i ∉ band D, C.1 i = 0 ∧ C.2 i = 0
  nonneg : ∀ i, 0 ≤ C.1 i ∧ 0 ≤ C.2 i
  donors : ∀ i ∈ band μ, (1000000 : ℤ) * r ^ 3 ≤ C.1 i ∧ (1000000 : ℤ) * r ^ 3 ≤ C.2 i
  quota : total (band D) C = 2 * W + 1

theorem Supply.large (h : Supply C D μ r W) : 10 * baseCost μ r ≤ 2 * W + 1 := by
  rw [← h.quota, ← reserve_sum h.small, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ band μ
  · have := h.donors i hi
    simp only [reserve, if_pos hi]
    omega
  · have := h.nonneg i
    simp only [reserve, if_neg hi]
    omega

theorem Supply.width (h : Supply C D μ r W) : 8 ≤ W := by
  have h₁ : (1 : ℤ) ≤ r ^ 3 := by
    rw [← Nat.cast_pow]
    exact_mod_cast Nat.pow_pos h.repeat_pos
  have h₂ : (0 : ℤ) ≤ μ * (r : ℤ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) (by omega)
  have h₃ := h.large
  rw [baseCost, show (4 * (μ : ℤ) + 2) * (100000 * r ^ 3) =
      400000 * (μ * (r : ℤ) ^ 3) + 200000 * r ^ 3 by ring] at h₃
  omega

private theorem removed_sums (hd : 1 ≤ D) (s t : ℤ) :
    (∑ i ∈ band D, (removed s t).1 i) = 3 - s - t ∧
    (∑ i ∈ band D, (removed s t).2 i) = t + s ∧
    (∑ i ∈ band D, i * ((removed s t).1 i + (removed s t).2 i)) = s := by
  have h₀ : (0 : ℤ) ∈ band D := mem_Icc.mpr (by omega)
  have h₁ : (1 : ℤ) ∈ band D := mem_Icc.mpr (by omega)
  simp only [removed, col, row, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply,
    zero_add, add_zero, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    if_pos h₀, if_pos h₁, zero_mul, one_mul, and_self]

private theorem residual_sums (hd : 1 ≤ D) (C : Counts) (s t : ℤ) :
    (∑ i ∈ band D, (C - removed s t).1 i) = (∑ i ∈ band D, C.1 i) - (3 - s - t) ∧
    (∑ i ∈ band D, (C - removed s t).2 i) = (∑ i ∈ band D, C.2 i) - (t + s) ∧
    (∑ i ∈ band D, i * ((C - removed s t).1 i + (C - removed s t).2 i)) =
      (∑ i ∈ band D, i * (C.1 i + C.2 i)) - s := by
  obtain ⟨ha, hb, hw⟩ := removed_sums hd s t
  have eq (i : ℤ) : i * ((C - removed s t).1 i + (C - removed s t).2 i) =
      i * (C.1 i + C.2 i) - i * ((removed s t).1 i + (removed s t).2 i) := by
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← ha, ← sum_sub_distrib]
    rfl
  · rw [← hb, ← sum_sub_distrib]
    rfl
  · simp only [eq, sum_sub_distrib, hw]

theorem prepare (H : Supply C D μ r W) (a : ℤ) (hm : 0 < M) :
    ∃ s t G, Assignment G a (2 * (M + W)) (center M W) (removed s t) ∧
      Pool (C - removed s t) D μ r 4 (num W 0 + num W 1 + num W 2 + num W 3) := by
  let s := (∑ i ∈ band D, i * (C.1 i + C.2 i)) % 2
  let t := ((∑ i ∈ band D, C.2 i) - s) % 2
  have hs : s = 0 ∨ s = 1 := by unfold s; omega
  have ht : t = 0 ∨ t = 1 := by unfold t; omega
  obtain ⟨G, hg⟩ := center_assignment a hm H.width hs ht
  have hd := H.positive.trans H.small
  obtain ⟨ha, hb, hw⟩ := residual_sums hd C s t
  have quota := H.quota
  rw [total, sum_add_distrib] at quota
  have vanish (i : ℤ) (hi : i ∉ band μ) : (removed s t).1 i = 0 ∧ (removed s t).2 i = 0 := by
    have := H.positive
    rw [band, mem_Icc] at hi
    simp [removed, col, row, show i ≠ 0 by omega, show i ≠ 1 by omega]
  refine ⟨s, t, G, hg, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    have h := H.outside i hi
    have h' := vanish i (fun hm => hi (Class.band_subset H.small hm))
    simp [h, h']
  · intro i
    by_cases hi : i ∈ band μ
    · have h := H.donors i hi
      have hr : (1 : ℤ) ≤ r ^ 3 := by rw [← Nat.cast_pow]; exact_mod_cast Nat.pow_pos H.repeat_pos
      simp only [reserve, if_pos hi, removed, col, row, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      split_ifs <;> omega
    · have h := vanish i hi
      simpa [reserve, hi, h] using H.nonneg i
  · rw [ha]
    unfold t
    omega
  · rw [hb]
    unfold t
    omega
  · rw [hw]
    unfold s
    omega
  · rw [total, sum_add_distrib, ha, hb, total_num H.width]
    omega

theorem fill (H : Supply C D μ r W) (a : ℤ) (hm : 0 < M) :
    ∃ G, Assignment G a (2 * (M + W)) (Set.Icc M (2 * (M + W) - M)) C := by
  obtain ⟨s, t, Z, hz, pool⟩ := prepare H a hm
  have room (i : ℤ) (hi : 0 ≤ i) (hi' : i < 4) :=
    class_space H.repeat_pos H.scale H.large hi hi'
  have space (i : ℤ) (hi : 0 ≤ i) (hi' : i < 4) :
      baseCost μ r ≤ 2 * (num W i : ℤ) := by
    have := room i hi hi'
    omega
  obtain ⟨C₀, C₁, C₂, C₃, eq, h₀, h₁, h₂, h₃⟩ := four_classes
    (H.positive.trans H.small) H.repeat_pos H.scale H.small pool
    (room 0 (by decide) (by decide)) (space 1 (by decide) (by decide))
    (space 2 (by decide) (by decide)) (space 3 (by decide) (by decide))
  have realize (i : ℤ) (hi : 0 ≤ i) (hi' : i < 4) (X : Counts)
      (hx : Class.Demand X D μ r (num W i)) :
      ∃ G, Assignment G a (2 * (M + W)) (part M W i) X :=
    fill_class hx a _ (M + i) (by omega) (below_mid M H.width hi hi')
  obtain ⟨G₀, g₀⟩ := realize 0 (by decide) (by decide) C₀ h₀
  obtain ⟨G₁, g₁⟩ := realize 1 (by decide) (by decide) C₁ h₁
  obtain ⟨G₂, g₂⟩ := realize 2 (by decide) (by decide) C₂ h₂
  obtain ⟨G₃, g₃⟩ := realize 3 (by decide) (by decide) C₃ h₃
  have f₀ := hz.union g₀ (center_disjoint _ _ (by decide) (by decide))
  have f₁ := f₀.union g₁ (by
    rw [Set.disjoint_union_left]
    exact ⟨center_disjoint _ _ (by decide) (by decide),
      part_disjoint _ _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have f₂ := f₁.union g₂ (by
    simp only [Set.disjoint_union_left]
    exact ⟨⟨center_disjoint _ _ (by decide) (by decide),
      part_disjoint _ _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      part_disjoint _ _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have f₃ := f₂.union g₃ (by
    simp only [Set.disjoint_union_left]
    exact ⟨⟨⟨center_disjoint _ _ (by decide) (by decide),
      part_disjoint _ _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      part_disjoint _ _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      part_disjoint _ _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have done : removed s t + C₀ + C₁ + C₂ + C₃ = C := by
    calc
      _ = (C₀ + C₁ + C₂ + C₃) + removed s t := by abel
      _ = C := by rw [eq, sub_add_cancel]
  rw [cover M (show 2 ≤ W from le_trans (by decide) H.width), done] at f₃
  exact ⟨_, f₃⟩

end Grid

/-- Integer form of the ceiling in the donor threshold. -/
def repeats (D μ : ℕ) := (D + μ - 1) / μ

/-- Section 12, the common-interval lemma. The parent offsets are counted in
units of four. The output uses every free label and every free length once. -/
theorem grid {C : Counts} {D μ : ℕ} (a Q M : ℤ)
    (hQ : (4 : ℤ) ∣ Q) (hμ : 64 ≤ μ) (small : μ ≤ D) (hm : 4 * (D : ℤ) < M)
    (outside : ∀ i ∉ band D, C.1 i = 0 ∧ C.2 i = 0)
    (nonneg : ∀ i, 0 ≤ C.1 i ∧ 0 ≤ C.2 i)
    (donors : ∀ i ∈ band μ,
      (1000000 : ℤ) * (repeats D μ : ℤ) ^ 3 ≤ C.1 i ∧
      (1000000 : ℤ) * (repeats D μ : ℤ) ^ 3 ≤ C.2 i)
    (quota : total (band D) C = Q - 2 * M + 1) :
    ∃ G, Assignment G a Q (Set.Icc M (Q - M)) C := by
  have scale : D ≤ repeats D μ * μ := by
    have h := Nat.div_add_mod (D + μ - 1) μ
    have h' := Nat.mod_lt (D + μ - 1) (show 0 < μ by omega)
    unfold repeats
    rw [Nat.mul_comm]
    omega
  have hr : 0 < repeats D μ := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul] at scale
    omega
  let W := Q / 2 - M
  have eq : Q = 2 * (M + W) := by unfold W; omega
  have h : Grid.Supply C D μ (repeats D μ) W :=
    ⟨by omega, small, hr, scale, outside, nonneg, donors, by omega⟩
  rw [eq]
  exact Grid.fill h a (by omega)

#print axioms grid

end Cut.Hall
