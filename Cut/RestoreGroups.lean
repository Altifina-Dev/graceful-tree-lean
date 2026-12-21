import Cut.RestoreOrders

/-!
Translate the per-site assumptions to the resource inequality. A spacing
congruent to one modulo three cannot equal twice another spacing. Thus
each offset is charged to at most one group.
-/

namespace Cut.Restore
open Finset
open Cut.Hall (band repeats)
open Cut.Hall.Walk (tally)

def copies (c : ℤ → ℕ) (d : ℤ) := (range (c d)).image fun k => toLex (d,k)
def slots (G : Finset ℤ) (c : ℤ → ℕ) := G.biUnion (copies c)

variable {G : Finset ℤ} {c : ℤ → ℕ} {D μ q n I : ℕ} {S Q b E : ℤ}

private theorem copies_inj (d : ℤ) : Function.Injective (fun k : ℕ => toLex (d,k)) :=
  fun _ _ e => congrArg (fun z : UnitSlot => (ofLex z).2) e

private theorem disjoint_copies (G : Finset ℤ) (c : ℤ → ℕ) :
    (G : Set ℤ).PairwiseDisjoint (copies c) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro z hi hj
  obtain ⟨k, _, rfl⟩ := mem_image.mp hi
  obtain ⟨l, _, e⟩ := mem_image.mp hj
  exact ne (congrArg (fun z : UnitSlot => (ofLex z).1) e.symm)

theorem slots_card (G : Finset ℤ) (c : ℤ → ℕ) :
    (slots G c).card = ∑ d ∈ G, c d := by
  rw [slots, card_biUnion (disjoint_copies _ _)]
  exact sum_congr rfl fun d _ => by rw [copies, card_image_of_injective _ (copies_inj d), card_range]

private theorem slots_fee (G : Finset ℤ) (c : ℤ → ℕ) (i : ℤ) :
    fees (slots G c) μ q (4*i.natAbs) =
      (if i ∈ band μ then 32*q+4 else 0) +
      ∑ d ∈ G, if i.natAbs = d ∨ (i.natAbs : ℤ) = 2*d then 6*c d else 0 := by
  rw [fees, slots, sum_biUnion (disjoint_copies _ _)]
  congr 1
  · simp only [donorFee, band, mem_Icc, Nat.cast_mul, Nat.cast_ofNat]
    split_ifs <;> omega
  · apply sum_congr rfl
    intro d _
    rw [copies, sum_image (copies_inj d).injOn]
    simp only [ofLex_toLex, sum_const, card_range, smul_eq_mul, Plan.groupFee,
      Nat.cast_mul, Nat.cast_ofNat]
    split_ifs <;> omega

private theorem group_cost {i : ℤ} (res : ∀ d ∈ G, d % 3 = 1)
    (value : ∀ d ∈ G, (i.natAbs : ℤ) = d ∨ (i.natAbs : ℤ) = 2*d → 6 * c d ≤ n) :
    (∑ d ∈ G, if (i.natAbs : ℤ) = d ∨ (i.natAbs : ℤ) = 2*d then 6*c d else 0) ≤ n := by
  by_cases h : ∃ d ∈ G, (i.natAbs : ℤ) = d ∨ (i.natAbs : ℤ) = 2*d
  · obtain ⟨d,hd,hi⟩ := h
    rw [sum_eq_single_of_mem d hd, if_pos hi]
    · exact value d hd hi
    · intro j hj ne
      have := res d hd
      have := res j hj
      split <;> omega
  · rw [sum_eq_zero]
    · omega
    · intro d hd
      exact if_neg fun hi => h ⟨d,hd,hi⟩

variable {U : Type*} [Fintype U] {hi : U → Bool} {off : U → ℤ}

def leavesAt (hi : U → Bool) (off : U → ℤ) (side : Bool) (i : ℤ) :=
  (univ.filter fun z => hi z = side ∧ off z = i).card

/-- After the exterior has been filled, each member of group d has at
least six times its capacity left. The two references are both supplied. -/
theorem resources_of_groups (far : (μ : ℤ) < b)
    (bounds : ∀ d ∈ G, b ≤ d ∧ d ≤ b + E ∧ d % 3 = 1)
    (support : ∀ z, off z ∈ band D)
    (donor : ∀ i ∈ band μ, ∀ s, 32*q+4 + 1000000 * repeats D μ ^ 3 ≤ leavesAt hi off s i)
    (group : ∀ d ∈ G, ∀ i : ℤ, (i.natAbs : ℤ) = d ∨ (i.natAbs : ℤ) = 2*d →
      ∀ s, 6 * c d ≤ leavesAt hi off s i) :
    Resources (tally univ hi off) D μ q (slots G c) := by
  have res (d : ℤ) (hd : d ∈ G) := (bounds d hd).2.2
  have supply (i : ℤ) (s : Bool) :
      fees (slots G c) μ q (4*i.natAbs) +
        (if i ∈ band μ then 1000000 * repeats D μ ^ 3 else 0) ≤ leavesAt hi off s i := by
    rw [slots_fee]
    by_cases h : i ∈ band μ
    · have h' := mem_Icc.mp h
      rw [if_pos h, if_pos h, sum_eq_zero]
      · simpa only [add_zero] using donor i h s
      · intro d hd
        have := bounds d hd
        split <;> omega
    · rw [if_neg h, if_neg h, add_zero, zero_add]
      exact group_cost res (fun d hd he => group d hd i he s)
  constructor
  · intro i h
    have hz (s : Bool) : (univ.filter fun z => hi z = s ∧ off z = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      exact h ((mem_filter.mp hz).2.2 ▸ support z)
    simp [tally, hz]
  · intro i
    exact ⟨Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (supply i false)),
      Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (supply i true))⟩
  · intro i h
    have enough (s : Bool) := supply i s
    simp only [if_pos h] at enough
    change _ ≤ (leavesAt hi off false i : ℤ) ∧ _ ≤ (leavesAt hi off true i : ℤ)
    exact ⟨by exact_mod_cast enough false, by exact_mod_cast enough true⟩

namespace Signed

/-- Restoring paths and branches, matching the columns and placing the
remaining leaves, from site-by-site multiplicity bounds. -/
theorem from_groups {rs : List Order} (a : ℤ)
    (valid : ∀ r ∈ rs, r.valid I) (count : nodes rs = n)
    (hQ : (4 : ℤ) ∣ Q) (pos : 0 < I)
    (upper : 2 * (ceiling n I + S) < Q) (hμ : 64 ≤ μ) (small : μ ≤ D)
    (hm : 4 * (D : ℤ) < ceiling n I + S + 1)
    (wide : 4 * (μ : ℤ) ≤ S) (cap : 2 * S ≤ q * (4 * (μ : ℤ)))
    (far : (μ : ℤ) < b) (spread : 0 ≤ E) (span : 8 * (b + E) < S) (res : b % 3 = 1)
    (bounds : ∀ d ∈ G, b ≤ d ∧ d ≤ b + E ∧ d % 3 = 1)
    (room : ceiling n I + 1 ≤ ∑ d ∈ G, (c d : ℤ))
    (few : 16 * E < (μ : ℤ) / 3) (budget : 32 * E ≤ I)
    (support : ∀ z, off z ∈ band D)
    (donor : ∀ i ∈ band μ, ∀ s, 32*q+4 + 1000000 * repeats D μ ^ 3 ≤ leavesAt hi off s i)
    (group : ∀ d ∈ G, ∀ i : ℤ, (i.natAbs : ℤ) = d ∨ (i.natAbs : ℤ) = 2*d →
      ∀ s, 6 * c d ≤ leavesAt hi off s i)
    (quota : (Fintype.card U : ℤ) + n = Q - 2 * (I : ℤ) + 1) :
    ∃ L, Run rs L ∧ L.length = n ∧ L.Nodup ∧ Complete L a Q I hi off := by
  have resources := resources_of_groups far bounds support donor group
  refine restoration (slots G c) a hi off valid count hQ pos upper hμ small hm wide cap
    (by omega) spread span res ?_ ?_ few budget resources quota
  · intro z hz
    obtain ⟨d,hd,hz⟩ := mem_biUnion.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact bounds d hd
  · apply (card_le_card (filter_subset _ _)).trans
    rw [Int.card_Icc, slots_card]
    rw [← Nat.cast_sum] at room
    omega

#print axioms from_groups

end Signed
end Cut.Restore
