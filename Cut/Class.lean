import Cut.Arrows

/-!
One full residue class in Section 12.
The two disjoint distant blocks leave the donor walk exactly the parities,
counts, and remaining segment it needs.
-/

namespace Cut.Hall
open Finset Walk

def band (D : ℕ) := Icc (-(D : ℤ)) (D : ℤ)

variable {D μ r p : ℕ}

namespace Block

variable {ι : Type*} {d : ι → ℤ} {S : Finset ℤ}
variable (A : Block d p D S r μ)

noncomputable def used (h : Bool) := tally A.items (parentHigh h) A.amount

theorem used_opposite [Fintype ι] (h : Bool) (x : ℤ) :
    (A.items.filter fun l => parentHigh h l = h ∧ A.amount l = x).card =
      2 * (univ.filter fun i => d i = x).card := by
  classical
  let t := (univ : Finset Bool) ×ˢ (univ.filter fun i => d i = x)
  have he : (A.items.filter fun l => parentHigh h l = h ∧ A.amount l = x) = t.image Leaf.pair := by
    ext l
    rw [mem_filter, mem_items]
    cases l with
    | pair u =>
      simp only [t, mem_image, mem_product, mem_univ, mem_filter, true_and, Leaf.pair.injEq]
      exact ⟨fun h => ⟨u, h.2.2, rfl⟩, fun ⟨_, e, hh⟩ => hh ▸ ⟨trivial, rfl, e⟩⟩
    | cycle _ => cases h <;> simp [parentHigh]
    | hole _ _ => cases h <;> simp [parentHigh]
  rw [he, card_image_of_injective _ (fun _ _ e => Leaf.pair.inj e)]
  unfold t
  rw [card_product, card_univ, Fintype.card_bool]

theorem used_direct (hr : 0 < r) (h : Bool) (x : ℤ) :
    (A.items.filter fun l => parentHigh h l = (!h) ∧ A.amount l = x).card =
      (A.charges x).card + if x ∈ S then 1 else 0 := by
  classical
  let last : Leaf ι := .cycle (x, Singleton.count r x)
  let T := if x ∈ S then ({last} : Finset (Leaf ι)) else ∅
  have ht (l : Leaf ι) : l ∈ T ↔ x ∈ S ∧ l = last := by
    by_cases h : x ∈ S <;> simp [T, h]
  have hdis : Disjoint (A.charges x) T := by
    apply disjoint_left.mpr
    intro l hl ht'
    rw [A.mem_charges, (ht _).mp ht' |>.2] at hl
    exact (lt_irrefl _ hl.2.1)
  have he : (A.items.filter fun l => parentHigh h l = (!h) ∧ A.amount l = x) = A.charges x ∪ T := by
    ext l
    rw [mem_filter, mem_items, mem_union, A.mem_charges, ht]
    constructor
    · rintro ⟨ha, hp, hx⟩
      by_cases hd : isDonor r l
      · exact Or.inl ⟨ha, hd, hx⟩
      rcases (A.prescribed hr l).mp ⟨ha, hd⟩ with ⟨u, rfl, _⟩ | ⟨z, hz, rfl, eq⟩
      · cases h <;> simp [parentHigh] at hp
      · have : z = x := eq.symm.trans hx
        subst z
        exact Or.inr ⟨hz, rfl⟩
    · rintro (⟨ha, hd, hx⟩ | ⟨hs, rfl⟩)
      · refine ⟨ha, ?_, hx⟩
        cases l
        · exact False.elim hd
        · rfl
        · rfl
      · exact ⟨Singleton.mem_edges.mpr ⟨hs, le_rfl⟩, rfl, Singleton.last_offset hr x⟩
  rw [he, card_union_of_disjoint hdis]
  by_cases hx : x ∈ S <;> simp [T, hx]

theorem used_mem (hr : 0 < r) (scale : D ≤ r * μ) (small : μ ≤ D)
    (bound : ∀ i, d i ∈ band D) (hs : S ⊆ band D) :
    ∀ l ∈ A.items, A.amount l ∈ band D := by
  intro l hl
  have ha := (A.mem_items l).mp hl
  by_cases hd : isDonor r l
  · have h := A.charge_spec hr (fun i hi => by
      have := mem_Icc.mp (hs hi)
      omega) ha hd
    exact mem_Icc.mpr (by omega)
  rcases (A.prescribed hr l).mp ⟨ha, hd⟩ with ⟨u, _, he⟩ | ⟨x, hx, _, he⟩
  · rw [he]
    exact bound u.2
  · rw [he]
    exact hs hx

theorem used_parity [Fintype ι] (size : Fintype.card ι = p)
    (support : ∀ l ∈ A.items, A.amount l ∈ band D) (h : Bool) : Parity (band D) (A.used h) := by
  obtain ⟨ha, hb, hw⟩ := tally_sums (parentHigh h) support
  have hm : (A.items.filter fun l => parentHigh h l = !h).card =
      2 * (2 * D + Singleton.extra r D + 1) := by
    have e : (A.items.filter fun l => parentHigh h l = !h) =
        (A.items.filter fun l => parentHigh h l ≠ h) := by
      ext l
      cases h <;> simp
    rw [e, A.count_direct size]
  have hn := A.count_opposite size h
  unfold used
  constructor
  · rw [ha]
    cases h <;> simp only [Bool.not_false, Bool.not_true] at hm <;> omega
  · rw [hb]
    cases h <;> simp only [Bool.not_false, Bool.not_true] at hm <;> omega
  · rw [hw]
    exact A.even_offset_sum

theorem charge_zero (hr : 0 < r) (scale : D ≤ r * μ) (hs : S ⊆ band D)
    {x : ℤ} (hx : x ∉ band μ) : (A.charges x).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨ha, hd, he⟩ := (A.mem_charges x l).mp hl
  have h := A.charge_spec hr (fun i hi => by
    have := mem_Icc.mp (hs hi)
    omega) ha hd
  exact hx (he ▸ mem_Icc.mpr h)

end Block

namespace Class

def pairs (X : ℤ → ℤ) (D μ : ℕ) : Finset (Σ _ : ℤ, ℕ) :=
  (band D \ band μ).sigma fun i => range ((X i).toNat / 2)

def singles (X : ℤ → ℤ) (D μ : ℕ) :=
  (band D \ band μ).filter fun i => X i % 2 = 1

def index (X : ℤ → ℤ) (D μ : ℕ) (u : pairs X D μ) : ℤ := u.val.1

theorem index_mem (X : ℤ → ℤ) (D μ : ℕ) (u : pairs X D μ) :
    index X D μ u ∈ band D := (mem_sdiff.mp (mem_sigma.mp u.property).1).1

theorem single_mem (X : ℤ → ℤ) (D μ : ℕ) : singles X D μ ⊆ band D :=
  fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1

theorem index_count (X : ℤ → ℤ) (D μ : ℕ) (i : ℤ) :
    (univ.filter fun u => index X D μ u = i).card =
      if i ∈ band D \ band μ then (X i).toNat / 2 else 0 := by
  split
  next hi =>
    rw [← card_range ((X i).toNat / 2)]
    apply card_nbij (fun u : pairs X D μ => u.val.2)
    · intro u hu
      have e : u.val.1 = i := (mem_filter.mp hu).2
      rw [← e]
      exact (mem_sigma.mp u.property).2
    · rintro ⟨⟨x, j⟩, hx⟩ h₁ ⟨⟨y, k⟩, hy⟩ h₂ h
      have hxi : x = i := (mem_filter.mp h₁).2
      have hyi : y = i := (mem_filter.mp h₂).2
      change j = k at h
      subst x y k
      rfl
    · intro j hj
      exact ⟨⟨⟨i, j⟩, mem_sigma.mpr ⟨hi, hj⟩⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  next hi =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro u hu
    have e : u.val.1 = i := (mem_filter.mp hu).2
    exact hi (e ▸ (mem_sigma.mp u.property).1)

abbrev num (X : ℤ → ℤ) (D μ : ℕ) := Fintype.card (pairs X D μ)
abbrev Layout (X Y : ℤ → ℤ) (D μ r : ℕ) :=
  Block (index X D μ) (num X D μ) D (singles Y D μ) r μ

variable {C : Counts} {n : ℕ}

/-- Counts after splitting into residue classes. -/
structure Demand (C : Counts) (D μ r n : ℕ) : Prop where
  positive : 0 < D
  repeat_pos : 0 < r
  scale : D ≤ r * μ
  small : μ ≤ D
  outside : ∀ i ∉ band D, C.1 i = 0 ∧ C.2 i = 0
  nonneg : ∀ i, 0 ≤ C.1 i ∧ 0 ≤ C.2 i
  reserve : ∀ i ∈ band μ, (100000 : ℤ) * r ^ 3 ≤ C.1 i ∧ (100000 : ℤ) * r ^ 3 ≤ C.2 i
  parity : Parity (band D) C
  quota : total (band D) C = 2 * n

theorem band_subset (small : μ ≤ D) : band μ ⊆ band D := by
  intro i hi
  have := mem_Icc.mp hi
  exact mem_Icc.mpr (by omega)

private theorem pair_quota (X : ℤ → ℤ) (small : μ ≤ D)
    (nonneg : ∀ i, 0 ≤ X i)
    (reserve : ∀ i ∈ band μ, (100000 : ℤ) * r ^ 3 ≤ X i) :
    2 * (num X D μ : ℤ) + ((2 * (μ : ℤ) + 1) * (100000 * r ^ 3)) ≤ ∑ i ∈ band D, X i := by
  let k := (100000 : ℤ) * r ^ 3
  let f (i : ℤ) := ((univ.filter fun u => index X D μ u = i).card : ℤ)
  let g (i : ℤ) := if i ∈ band μ then k else 0
  have hf : (∑ i ∈ band D, f i) = num X D μ := by
    have hm : ∀ u ∈ univ, index X D μ u ∈ band D := fun u _ => index_mem X D μ u
    have := card_eq_sum_card_fiberwise hm
    unfold f
    rw [← Nat.cast_sum, ← this, card_univ]
  have hg : (∑ i ∈ band D, g i) = ((2 * (μ : ℤ) + 1) * (100000 * r ^ 3)) := by
    rw [← sum_subset (band_subset small) (fun i _ hi => if_neg hi : ∀ i ∈ band D, i ∉ band μ → g i = 0)]
    have eq : ((band μ).card : ℤ) = 2 * μ + 1 := by rw [band, Int.card_Icc]; omega
    calc
      _ = ∑ _ ∈ band μ, k := sum_congr rfl fun _ hi => if_pos hi
      _ = _ := by rw [sum_const, nsmul_eq_mul, eq]
  rw [← hf, ← hg, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  unfold f g
  rw [index_count]
  by_cases hm : i ∈ band μ
  · have := reserve i hm
    simp only [mem_sdiff, hi, hm, not_true_eq_false, and_false, if_false, if_true, Nat.cast_zero,
      mul_zero, zero_add]
    exact this
  · have := nonneg i
    rw [if_pos (mem_sdiff.mpr ⟨hi, hm⟩), if_neg hm]
    omega

theorem Demand.room (H : Demand C D μ r n) :
    2 * (num C.2 D μ + num C.1 D μ) + (4 * μ + 2) * (100000 * r ^ 3) ≤ 2 * n := by
  have v := pair_quota C.1 H.small (fun i => (H.nonneg i).1) (fun i hi => (H.reserve i hi).1)
  have w := pair_quota C.2 H.small (fun i => (H.nonneg i).2) (fun i hi => (H.reserve i hi).2)
  have quota := H.quota
  rw [total, sum_add_distrib] at quota
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4 * (μ : ℤ) + 2) * (100000 * r ^ 3) =
    2 * ((2 * (μ : ℤ) + 1) * (100000 * r ^ 3)) by ring]
  omega

noncomputable def residual (C : Counts) (A : Layout C.2 C.1 D μ r) (B : Layout C.1 C.2 D μ r) :=
  C - A.used true - B.used false

variable (H : Demand C D μ r n) (A : Layout C.2 C.1 D μ r) (B : Layout C.1 C.2 D μ r)

theorem residual_value (hr : 0 < r) (i : ℤ) :
    (residual C A B).1 i = C.1 i - (A.charges i).card -
      (if i ∈ singles C.1 D μ then 1 else 0) -
      2 * ((univ.filter fun u => index C.1 D μ u = i).card : ℤ) ∧
    (residual C A B).2 i = C.2 i - (B.charges i).card -
      (if i ∈ singles C.2 D μ then 1 else 0) -
      2 * ((univ.filter fun u => index C.2 D μ u = i).card : ℤ) := by
  have ha := A.used_direct hr true i
  have hb := B.used_direct hr false i
  simp only [Bool.not_true, Bool.not_false] at ha hb
  simp only [residual, Block.used, tally, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    ha, hb, A.used_opposite, B.used_opposite, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  split_ifs <;> omega

private theorem remote (X : ℤ → ℤ) (nonneg : ∀ i, 0 ≤ X i)
    (outside : ∀ i ∉ band D, X i = 0) (i : ℤ) (hi : i ∉ band μ) :
    X i - (if i ∈ singles X D μ then 1 else 0) -
      2 * ((univ.filter fun u => index X D μ u = i).card : ℤ) = 0 := by
  rw [index_count]
  by_cases h : i ∈ band D
  · have := nonneg i
    have hd := mem_sdiff.mpr ⟨h, hi⟩
    simp only [singles, mem_filter, hd, true_and, if_true]
    split <;> omega
  · simp [singles, h, outside i h]

include H in
theorem residual_outside (i : ℤ) (hi : i ∉ band μ) :
    (residual C A B).1 i = 0 ∧ (residual C A B).2 i = 0 := by
  obtain ⟨h₁, h₂⟩ := residual_value A B H.repeat_pos i
  rw [h₁, h₂, A.charge_zero H.repeat_pos H.scale (single_mem ..) hi,
    B.charge_zero H.repeat_pos H.scale (single_mem ..) hi, Nat.cast_zero, sub_zero, sub_zero]
  exact ⟨remote C.1 (fun j => (H.nonneg j).1) (fun j hj => (H.outside j hj).1) i hi,
    remote C.2 (fun j => (H.nonneg j).2) (fun j hj => (H.outside j hj).2) i hi⟩

private theorem retained {X Y : ℤ → ℤ} (A : Layout X Y D μ r)
    (hr : 0 < r) (scale : D ≤ r * μ) (i : ℤ) (hi : i ∈ band μ)
    (stock : (100000 : ℤ) * r ^ 3 ≤ Y i) :
    10 ≤ Y i - (A.charges i).card - (if i ∈ singles Y D μ then 1 else 0) -
      2 * ((univ.filter fun u => index Y D μ u = i).card : ℤ) := by
  have cost := A.charge_bound hr (fun j hj => by
    have := mem_Icc.mp (single_mem Y D μ hj)
    omega) i
  have hpos : 0 < r ^ 3 := Nat.pow_pos hr
  rw [← Nat.cast_pow] at stock
  rw [index_count]
  simp [singles, hi]
  omega

include H in
theorem residual_supply (i : ℤ) (hi : i ∈ band μ) :
    10 ≤ (residual C A B).1 i ∧ 10 ≤ (residual C A B).2 i := by
  obtain ⟨h₁, h₂⟩ := residual_value A B H.repeat_pos i
  rw [h₁, h₂]
  exact ⟨retained A H.repeat_pos H.scale i hi (H.reserve i hi).1,
    retained B H.repeat_pos H.scale i hi (H.reserve i hi).2⟩

private theorem restrict_sum (small : μ ≤ D) (f : ℤ → ℤ)
    (outside : ∀ i ∉ band μ, f i = 0) : ∑ i ∈ band μ, f i = ∑ i ∈ band D, f i :=
  sum_subset (band_subset small) fun i _ hi => outside i hi

private theorem restrict_parity (small : μ ≤ D)
    (outside : ∀ i ∉ band μ, C.1 i = 0 ∧ C.2 i = 0)
    (par : Parity (band D) C) : Parity (band μ) C := by
  constructor
  · rw [restrict_sum small _ (fun i hi => (outside i hi).1)]
    exact par.vertical
  · rw [restrict_sum small _ (fun i hi => (outside i hi).2)]
    exact par.horizontal
  · rw [restrict_sum small _ (fun i hi => by
      rw [(outside i hi).1, (outside i hi).2, zero_add, mul_zero])]
    exact par.moment

private theorem total_sub (I : Finset ℤ) (C E : Counts) :
    total I (C - E) = total I C - total I E := by
  simp only [total, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
  abel

def first (C : Counts) (D μ r : ℕ) := width (num C.2 D μ) D r
def second (C : Counts) (D μ r : ℕ) := width (num C.1 D μ) D r
def usedWidth (C : Counts) (D μ r : ℕ) := first C D μ r + second C D μ r

theorem Demand.width_le (H : Demand C D μ r n) : usedWidth C D μ r ≤ n :=
  room_for_blocks H.repeat_pos H.scale H.room

include H in
theorem residual_parity : Parity (band μ) (residual C A B) := by
  apply restrict_parity H.small (residual_outside H A B)
  have sa := A.used_mem H.repeat_pos H.scale H.small (index_mem _ _ _) (single_mem ..)
  have sb := B.used_mem H.repeat_pos H.scale H.small (index_mem _ _ _) (single_mem ..)
  exact (H.parity.sub (A.used_parity rfl sa true)).sub (B.used_parity rfl sb false)

include H in
theorem residual_total : total (band μ) (residual C A B) = 2 * ((n - usedWidth C D μ r : ℕ) : ℤ) := by
  have rest : total (band μ) (residual C A B) = total (band D) (residual C A B) := by
    apply restrict_sum H.small
    intro i hi
    obtain ⟨hl, hh⟩ := residual_outside H A B i hi
    rw [hl, hh, add_zero]
  have sa := A.used_mem H.repeat_pos H.scale H.small (index_mem _ _ _) (single_mem ..)
  have sb := B.used_mem H.repeat_pos H.scale H.small (index_mem _ _ _) (single_mem ..)
  have fit := H.width_le
  rw [rest, residual, total_sub, total_sub, H.quota, Block.used, Block.used,
    tally_total sa, tally_total sb, A.count_items, B.count_items]
  unfold usedWidth first second width at *
  omega

theorem full_class (H : Demand C D μ r n) (a Q start : ℤ) (lower : 0 < start)
    (upper : 2 * (start + 4 * ((n : ℤ) - 1)) < Q) :
    let tail := start + 4 * usedWidth C D μ r
    let rem := n - usedWidth C D μ r
    ∃ (A : Layout C.2 C.1 D μ r) (B : Layout C.1 C.2 D μ r) (G : Finset Arrow),
      A.Fills a Q start true ∧ B.Fills a Q (start + 4 * first C D μ r) false ∧
      A.used true + B.used false + stock G = C ∧
      Set.BijOn (label a Q tail) ↑G ((fun x => a + x) '' stripSegment Q tail rem) ∧
      Set.BijOn (length Q tail) ↑G (stripSegment Q tail rem) ∧
      ∀ e ∈ G,
        ((label a Q tail e - Placement.parent a Q (highParent e) (displacement e)).natAbs : ℤ)
          = length Q tail e := by
  have hs (X : ℤ → ℤ) (x : ℤ) (hx : x ∈ singles X D μ) : x.natAbs ≤ D := by
    have := mem_Icc.mp (single_mem X D μ hx)
    omega
  obtain ⟨_, _, A, B, hA, hB⟩ := two_blocks
    (p := num C.2 D μ) (p' := num C.1 D μ) rfl rfl
    (fun i => mem_Icc.mp (index_mem C.2 D μ i)) (fun i => mem_Icc.mp (index_mem C.1 D μ i))
    (hs C.1) (hs C.2) H.positive H.repeat_pos H.scale H.room a Q start lower upper
  have fit := H.width_le
  obtain ⟨G, hG, gl, gd, ge⟩ := donor_assignment (start := start + 4 * usedWidth C D μ r)
    (Q := Q) (residual_outside H A B) (residual_supply H A B) (residual_parity H A B)
    (residual_total H A B) a (by omega) (by omega)
  exact ⟨A, B, G, hA, hB, by rw [hG, residual]; abel, gl, gd, ge⟩

end Class

#print axioms Class.full_class

end Cut.Hall
