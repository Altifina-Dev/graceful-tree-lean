import Cut.RestoreMargins
import Cut.Leaves

/-!
Translate rank permutations into leaf assignments. A restored vertex of
depth j consumes one label and one length at j. The two sides can differ.
The positions left after this stage form the common interval of Section 12.
-/

namespace Cut.Restore
open Finset
open Cut.Hall (Entry)

def full (T : Finset ℤ) : Profile := fun j => decide (j ∉ T)

def point (Q : ℤ) (side : ℤ → Bool) (j : ℤ) := if side j then Q - j else j

def remainingSide (T : Finset ℤ) (side : ℤ → Bool) (i : ℤ) :=
  if depth i ∈ T then !(side (depth i)) else decide (i % 2 = 1)

def coord (Q : ℤ) (T : Finset ℤ) (side : ℤ → Bool) (i : ℤ) :=
  if remainingSide T side i then Q - depth i else depth i

def outer (I V Q : ℤ) (T : Finset ℤ) (side : ℤ → Bool) :=
  (Set.Icc I (Q - I) \ (point Q side '' (T : Set ℤ))) \ Set.Icc (V + 1) (Q - (V + 1))

variable {T : Finset ℤ} {I V Q : ℤ}

private theorem choose_rank (T : Finset ℤ) (side : ℤ → Bool) {j : ℤ}
    (hj : I ≤ j ∧ j ≤ V) (b : Bool) (free : j ∈ T → b ≠ side j) :
    ∃ i ∈ ranks (full T) (Icc I V), depth i = j ∧ remainingSide T side i = b := by
  by_cases ht : j ∈ T
  · have eq : depth (2 * j) = j := by unfold depth; omega
    refine ⟨2 * j, mem_ranks.mpr ⟨by rw [eq]; exact mem_Icc.mpr hj, Or.inl (by omega)⟩, eq, ?_⟩
    rw [remainingSide, eq, if_pos ht]
    have := free ht
    cases b <;> cases hs : side j <;> simp_all
  · let i := if b then 2 * j + 1 else 2 * j
    have eq : depth i = j := by unfold depth i; split <;> omega
    refine ⟨i, mem_ranks.mpr ⟨by rw [eq]; exact mem_Icc.mpr hj, Or.inr (by simp [full, eq, ht])⟩,
      eq, ?_⟩
    rw [remainingSide, eq, if_neg ht]
    cases b <;> simp [i]

private theorem coordinate_inj (side : ℤ → Bool) (upper : 2 * V < Q) :
    Set.InjOn (coord Q T side) ↑(ranks (full T) (Icc I V)) := by
  intro i hi j hj he
  obtain ⟨hi, hsi⟩ := mem_ranks.mp hi
  obtain ⟨hj, hsj⟩ := mem_ranks.mp hj
  rw [mem_Icc] at hi hj
  unfold coord at he
  have hd : depth i = depth j := by split_ifs at he <;> omega
  have hs : remainingSide T side i = remainingSide T side j := by
    by_contra h
    cases hx : remainingSide T side i <;> cases hy : remainingSide T side j <;>
      simp [hx, hy] at h he <;> omega
  by_cases ht : depth i ∈ T
  · have ht' : depth j ∈ T := hd ▸ ht
    simp [full, ht, ht'] at hsi hsj
    unfold depth at hd
    omega
  · have ht' : depth j ∉ T := hd ▸ ht
    simp [remainingSide, ht, ht'] at hs
    unfold depth at hd
    omega

theorem coordinate_bij (side : ℤ → Bool) (sub : T ⊆ Icc I V) (upper : 2 * V < Q) :
    Set.BijOn (coord Q T side) ↑(ranks (full T) (Icc I V)) (outer I V Q T side) := by
  refine ⟨?_, coordinate_inj side upper, ?_⟩
  · intro i hi
    have hb := mem_Icc.mp (mem_ranks.mp hi).1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold coord
      split <;> exact ⟨by omega, by omega⟩
    · rintro ⟨j, hj, he⟩
      have hb' := mem_Icc.mp (sub hj)
      have hd : depth i = j := by unfold coord point at he; split_ifs at he <;> omega
      unfold coord remainingSide point at he
      rw [hd, if_pos (show j ∈ T from hj)] at he
      cases h : side j <;> simp [h] at he <;> omega
    · rintro ⟨h₁, h₂⟩
      unfold coord at h₁ h₂
      split at h₁ <;> split at h₂ <;> omega
  · rintro x ⟨⟨⟨hx, hx'⟩, hf⟩, hc⟩
    rw [Set.mem_Icc] at hc
    by_cases h : x ≤ V
    · obtain ⟨i, hi, he, hs⟩ := choose_rank T side ⟨hx, h⟩ false (by
        intro ht e
        exact hf ⟨x, ht, by simp [point, ← e]⟩)
      exact ⟨i, hi, by simp [coord, he, hs]⟩
    · obtain ⟨i, hi, he, hs⟩ := choose_rank T side
        (show I ≤ Q - x ∧ Q - x ≤ V by omega) true (by
          intro ht e
          exact hf ⟨Q - x, ht, by simp [point, ← e]⟩)
      exact ⟨i, hi, by simp [coord, he, hs]⟩

def side (T : Finset ℤ) (u v : ℤ → Bool) (σ : ℤ → ℤ) (i : ℤ) :=
  remainingSide T u i != remainingSide T v (σ i)

def change (T : Finset ℤ) (u : ℤ → Bool) (σ : ℤ → ℤ) (i : ℤ) :=
  if remainingSide T u i then (depth (σ i) - depth i) / 4 else (depth i - depth (σ i)) / 4

private theorem arrow (a : ℤ) (u v : ℤ → Bool) (σ : ℤ → ℤ) (i : ℤ)
    (lo : 0 < depth (σ i)) (hi : depth (σ i) < Q)
    (mod : (depth i - depth (σ i)) % 4 = 0) :
    ((a + coord Q T u i - Hall.Placement.parent a Q (side T u v σ i) (change T u σ i)).natAbs : ℤ)
      = coord Q T v (σ i) := by
  cases h₁ : remainingSide T u i <;> cases h₂ : remainingSide T v (σ i) <;>
    simp only [coord, side, change, Hall.Placement.parent, h₁, h₂, bne_iff_ne,
      Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false, not_false_eq_true,
      if_false, if_true] <;> omega

def work (I V : ℤ) (T : Finset ℤ) := ranks (full T) (Icc I V)

def payment (I V : ℤ) (T : Finset ℤ) (u v : ℤ → Bool) (σ : ℤ → ℤ) :=
  Hall.Walk.tally (work I V T) (side T u v σ) (change T u σ)

structure Filling (a Q I V : ℤ) (T : Finset ℤ) (u v : ℤ → Bool)
    (fee : ℕ → ℕ) (σ : ℤ → ℤ) : Prop where
  labels : Set.BijOn (fun i => a + coord Q T u i) ↑(work I V T)
    ((fun x => a + x) '' outer I V Q T u)
  lengths : Set.BijOn (fun i => coord Q T v (σ i)) ↑(work I V T) (outer I V Q T v)
  actual : ∀ i ∈ work I V T,
    ((a + coord Q T u i - Hall.Placement.parent a Q (side T u v σ i) (change T u σ i)).natAbs : ℤ)
      = coord Q T v (σ i)
  paid : ∀ x : ℤ,
    (payment I V T u v σ).1 x + (payment I V T u v σ).2 x ≤ fee (4 * x.natAbs)

theorem realize_plan (a : ℤ) (u v : ℤ → Bool) {fee : ℕ → ℕ} (pos : 0 < I)
    (sub : T ⊆ Icc I V) (upper : 2 * V < Q)
    (plan : Plan (full T) (Icc I V) fee) :
    ∃ σ, Filling a Q I V T u v fee σ := by
  obtain ⟨σ, bij, mod, cost⟩ := plan
  have inj : Set.InjOn (fun x => a + x) (outer I V Q T u) := fun _ _ _ _ h => add_left_cancel h
  refine ⟨σ, inj.bijOn_image.comp (coordinate_bij u sub upper),
    (coordinate_bij v sub upper).comp bij, ?_, ?_⟩
  · intro i hi
    have hb := mem_Icc.mp (mem_ranks.mp (bij.mapsTo hi)).1
    exact arrow a u v σ i (by omega) (by omega) (mod i hi)
  · intro x
    unfold payment
    rw [Hall.Walk.tally_side]
    apply Int.ofNat_le.mpr
    apply le_trans _ (cost (4 * x.natAbs))
    apply card_le_card
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi, ?_⟩
    have h := mod i hi
    unfold gap
    unfold change at he
    split at he <;> omega

theorem work_card (sub : T ⊆ Icc I V) :
    (work I V T).card + T.card = 2 * (Icc I V).card := by
  let F (j : ℤ) := if full T j then ({2 * j, 2 * j + 1} : Finset ℤ) else {2 * j}
  have ds : (Icc I V).toSet.PairwiseDisjoint F := by
    intro x _ y _ h
    apply disjoint_left.mpr
    intro z hx hy
    unfold F at hx hy
    split at hx <;> split at hy <;>
      simp only [mem_insert, mem_singleton] at hx hy <;> omega
  have ht : T.card = ∑ j ∈ Icc I V, if j ∈ T then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, filter_mem_eq_inter,
      inter_eq_right.mpr sub]
  have hf (j : ℤ) : (F j).card + (if j ∈ T then 1 else 0) = 2 := by
    by_cases hj : j ∈ T
    · simp [F, full, hj]
    · simp [F, full, hj]
  change ((Icc I V).biUnion F).card + T.card = _
  rw [card_biUnion ds, ht, ← sum_add_distrib]
  simp only [hf, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

/-- Every group bears six uses per unit, at its own spacing and twice that
spacing. Only the donors also pay for the margins and holes. -/
def fees (P : Finset UnitSlot) (μ q l : ℕ) :=
  donorFee μ (32 * q + 4) l + ∑ u ∈ P, Plan.groupFee (ofLex u).1 l

theorem prepare_restore {Z S b E : ℤ} {μ q : ℕ}
    (P : Finset UnitSlot) (a : ℤ) (pos : 0 < I)
    (upper : 2 * (Z + S) < Q) (hμ : 0 < μ)
    (wide : 4 * (μ : ℤ) ≤ S) (cap : 2 * S ≤ q * (4 * (μ : ℤ)))
    (start : 0 < b) (spread : 0 ≤ E) (span : 8 * (b + E) < S) (res : b % 3 = 1)
    (bounds : ∀ u ∈ P, b ≤ (ofLex u).1 ∧ (ofLex u).1 ≤ b + E ∧ (ofLex u).1 % 3 = 1)
    (room : (bases I Z).card ≤ P.card)
    (few : 16 * E < (μ : ℤ) / 3) (budget : 32 * E ≤ I) :
    ∃ F : Finset ℤ, (F.card : ℤ) ≤ I ∧
      ∀ T : Finset ℤ, T ⊆ Icc I Z → Disjoint F T → ∀ u v : ℤ → Bool,
        ∃ σ, Filling a Q I (Z + S) T u v (fees P μ q) σ := by
  obtain ⟨f, hf, inj, H⟩ := allocate P start spread span res bounds room
  let d (j : ℤ) := (ofLex (f j)).1
  obtain ⟨x, L, size⟩ := protect H wide few budget
  refine ⟨protectedDepths I Z S d x, size, ?_⟩
  intro T sub dis u v
  have sub' : T ⊆ Icc I (Z + S) := by
    intro j hj
    have := mem_Icc.mp (sub hj)
    exact mem_Icc.mpr (by omega)
  have clear (j : ℤ) (hj : j ∈ protectedDepths I Z S d x) : full T j = true :=
    decide_eq_true (fun h => disjoint_left.mp dis hj h)
  apply realize_plan a u v pos sub' upper
  apply (restored_plan H L clear (by omega) cap).mono
  intro l
  apply Nat.add_le_add (le_refl _)
  have eq : ∑ u ∈ (bases I Z).image f, Plan.groupFee (ofLex u).1 l = groups I Z d l :=
    sum_image inj
  change groups I Z d l ≤ _
  rw [← eq]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact hf hi
  · exact fun _ _ _ => Nat.zero_le _

#print axioms prepare_restore

end Cut.Restore
