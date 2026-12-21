import Cut.RestoreFill

/-!
Interface between Sections 11 and 12. The two sides of each consumed depth
are arbitrary. Charges are subtracted before applying the common-interval lemma.
-/

namespace Cut.Restore
open Finset
open Cut.Hall (Entry Assignment band repeats)
open Cut.Hall.Walk (Counts total tally_total support_tally)

variable {I V Q a : ℤ} {T : Finset ℤ} {u v : ℤ → Bool} {D μ q : ℕ} {P : Finset UnitSlot}

def free (I Q : ℤ) (T : Finset ℤ) (u : ℤ → Bool) :=
  Set.Icc I (Q - I) \ (point Q u '' (T : Set ℤ))

theorem common_interval (sub : T ⊆ Icc I V) (range : I ≤ V) (Q : ℤ) (u : ℤ → Bool) :
    free I Q T u \ outer I V Q T u = Set.Icc (V + 1) (Q - (V + 1)) := by
  have avail : Set.Icc (V + 1) (Q - (V + 1)) ⊆ free I Q T u := by
    rintro x ⟨hl, hh⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro ⟨j, hj, eq⟩
    have := mem_Icc.mp (sub hj)
    unfold point at eq
    split at eq <;> omega
  change free I Q T u \ (free I Q T u \ _) = _
  exact Set.diff_diff_cancel_left avail

/-- Enough leaves for the exchanges and for the final walk. -/
structure Resources (C : Counts) (D μ q : ℕ) (P : Finset UnitSlot) : Prop where
  outside : ∀ i ∉ band D, C.1 i = 0 ∧ C.2 i = 0
  capacity : ∀ i : ℤ, (fees P μ q (4 * i.natAbs) : ℤ) ≤ C.1 i ∧
    (fees P μ q (4 * i.natAbs) : ℤ) ≤ C.2 i
  donors : ∀ i ∈ band μ,
    (fees P μ q (4 * i.natAbs) : ℤ) + 1000000 * (repeats D μ : ℤ) ^ 3 ≤ C.1 i ∧
    (fees P μ q (4 * i.natAbs) : ℤ) + 1000000 * (repeats D μ : ℤ) ^ 3 ≤ C.2 i

variable {C : Counts} {σ : ℤ → ℤ}

private theorem work_total (sub : T ⊆ Icc I V) (range : I ≤ V)
    (support : ∀ i ∉ band D, (payment I V T u v σ).1 i = 0 ∧ (payment I V T u v σ).2 i = 0) :
    total (band D) (payment I V T u v σ) + T.card = 2 * (V - I + 1) := by
  have h := support_tally (S := work I V T) (side := side T u v σ) (d := change T u σ) support
  have card := work_card sub
  rw [Int.card_Icc] at card
  unfold payment
  rw [tally_total h]
  omega

theorem Filling.finish (F : Filling a Q I V T u v (fees P μ q) σ)
    (resources : Resources C D μ q P) (quota : total (band D) C + T.card = Q - 2 * I + 1)
    (sub : T ⊆ Icc I V) (range : I ≤ V) (hQ : (4 : ℤ) ∣ Q)
    (hμ : 64 ≤ μ) (small : μ ≤ D) (hm : 4 * (D : ℤ) < V + 1) :
    ∃ G, Assignment G a Q (Set.Icc (V + 1) (Q - (V + 1))) (C - payment I V T u v σ) := by
  let B := payment I V T u v σ
  have nonneg (i : ℤ) : 0 ≤ B.1 i ∧ 0 ≤ B.2 i := ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  have bound (i : ℤ) : B.1 i ≤ fees P μ q (4 * i.natAbs) ∧ B.2 i ≤ fees P μ q (4 * i.natAbs) := by
    have h₁ := nonneg i
    have h₂ : B.1 i + B.2 i ≤ fees P μ q (4 * i.natAbs) := F.paid i
    omega
  have outside (i : ℤ) (hi : i ∉ band D) : B.1 i = 0 ∧ B.2 i = 0 := by
    have := resources.outside i hi
    have := resources.capacity i
    have := bound i
    have := nonneg i
    omega
  apply Hall.grid a Q (V + 1) hQ hμ small hm
  · intro i hi
    simp [resources.outside i hi, outside i hi, B] at *
  · intro i
    have := resources.capacity i
    have := bound i
    change 0 ≤ C.1 i - B.1 i ∧ 0 ≤ C.2 i - B.2 i
    omega
  · intro i hi
    have := resources.donors i hi
    have := bound i
    change _ ≤ C.1 i - B.1 i ∧ _ ≤ C.2 i - B.2 i
    omega
  · have eq : total (band D) (C - B) = total (band D) C - total (band D) B := by
      simp only [total, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
      abel
    have cnt : total (band D) B + T.card = 2 * (V - I + 1) := work_total sub range outside
    change total (band D) (C - B) = _
    rw [eq]
    omega

/-- Select the forbidden depths before any restoration choices. For every
restoration avoiding them, the outer assignments and the common-interval
assignment together use exactly the available multiplicities. -/
theorem finish_after_restoration {Z S b E : ℤ}
    (P : Finset UnitSlot) (a : ℤ) (hQ : (4 : ℤ) ∣ Q) (pos : 0 < I) (range : I ≤ Z)
    (upper : 2 * (Z + S) < Q) (hμ : 64 ≤ μ) (small : μ ≤ D)
    (hm : 4 * (D : ℤ) < Z + S + 1)
    (wide : 4 * (μ : ℤ) ≤ S) (cap : 2 * S ≤ q * (4 * (μ : ℤ)))
    (start : 0 < b) (spread : 0 ≤ E) (span : 8 * (b + E) < S) (res : b % 3 = 1)
    (bounds : ∀ z ∈ P, b ≤ (ofLex z).1 ∧ (ofLex z).1 ≤ b + E ∧ (ofLex z).1 % 3 = 1)
    (room : (bases I Z).card ≤ P.card)
    (few : 16 * E < (μ : ℤ) / 3) (budget : 32 * E ≤ I) :
    ∃ F : Finset ℤ, (F.card : ℤ) ≤ I ∧
      ∀ T : Finset ℤ, T ⊆ Icc I Z → Disjoint F T → ∀ u v : ℤ → Bool,
      ∀ C : Counts, Resources C D μ q P → total (band D) C + T.card = Q - 2 * I + 1 →
        let V := Z + S
        let R := Set.Icc (V + 1) (Q - (V + 1))
        free I Q T u \ outer I V Q T u = R ∧ free I Q T v \ outer I V Q T v = R ∧
        ∃ σ G, Filling a Q I V T u v (fees P μ q) σ ∧
          Assignment G a Q R (C - payment I V T u v σ) := by
  obtain ⟨F, hf, use⟩ := prepare_restore P a pos upper (by omega : 0 < μ)
    wide cap start spread span res bounds room few budget
  refine ⟨F, hf, ?_⟩
  intro T sub dis u v C resources quota
  have sub' : T ⊆ Icc I (Z + S) := by
    intro j hj
    have := mem_Icc.mp (sub hj)
    exact mem_Icc.mpr (by omega)
  obtain ⟨σ, fill⟩ := use T sub dis u v
  obtain ⟨G, g⟩ := fill.finish resources quota sub' (by omega) hQ hμ small hm
  exact ⟨common_interval sub' (by omega) _ _, common_interval sub' (by omega) _ _, σ, G, fill, g⟩

#print axioms finish_after_restoration

end Cut.Restore
