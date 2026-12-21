import Cut.MixSupplyTree

/-!
For any two degree cutoffs the mass outside the higher cutoff
can be charged to the lower cutoff times the set size, plus the
mass between the two cutoffs.
-/

namespace Cut.MixSupply
open G57 Finset Filter
open scoped Classical

namespace Tree
variable (T : Tree)

noncomputable def high (d : ℕ) := univ.filter (fun v => d < T.G.degree v)

theorem mem_high {x : T.V} {d : ℕ} : x ∈ T.high d ↔ d < T.G.degree x := by simp [high]

theorem mass_mono {s t : Finset T.V} (h : s ⊆ t) : T.mass s ≤ T.mass t :=
  sum_le_sum_of_subset h

theorem mass_bound (s : Finset T.V) (d : ℕ) (h : ∀ x ∈ s, T.G.degree x ≤ d) :
    T.mass s ≤ s.card*d := by
  simpa only [smul_eq_mul] using sum_le_card_nsmul s _ d h

theorem high_count (d : ℕ) : d*(T.high d).card ≤ 2*T.size := by
  have cmp : ∑ _x ∈ T.high d, d ≤ T.mass (T.high d) :=
    sum_le_sum fun _ h => (T.mem_high.mp h).le
  rw [sum_const,smul_eq_mul,mul_comm] at cmp
  exact cmp.trans ((T.mass_mono (subset_univ _)).trans T.edges)

noncomputable def tail (d : ℕ) := T.mass (T.high d)

theorem tail_total (d : ℕ) : T.tail d ≤ 2*T.size :=
  (T.mass_mono (subset_univ _)).trans T.edges

theorem compare {D d : ℕ} (le : D ≤ d) {H : Finset T.V} (sub : T.high d ⊆ H)
    (s : Finset T.V) :
    T.mass (s \ H) + T.tail d ≤ D*s.card + T.tail D := by
  let small := s \ T.high D
  have dis : Disjoint (s \ H) (T.high d) := by
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (sub h')
  have dis' : Disjoint small (T.high D) := by
    exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have cmp : (s \ H) ∪ T.high d ⊆ small ∪ T.high D := by
    intro x hx
    by_cases h : x ∈ T.high D
    · exact mem_union_right _ h
    have low : x ∉ T.high d := fun v => h (T.mem_high.mpr (le.trans_lt (T.mem_high.mp v)))
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp
      ((mem_union.mp hx).resolve_right low)).1,h⟩)
  have bound : T.mass small ≤ D*s.card := by
    rw [mul_comm]
    apply (T.mass_bound small D _).trans
    · exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
    intro x hx
    exact le_of_not_gt fun hit => (mem_sdiff.mp hx).2 (T.mem_high.mpr hit)
  have g := T.mass_mono cmp
  rw [mass,mass,sum_union dis,sum_union dis'] at g
  exact g.trans (Nat.add_le_add bound le_rfl)

end Tree

variable {T : Family} {f : ℕ → ℕ}

theorem high_tiny (a : Mixed T) (g : Grows f) :
    Tiny (orders T) (fun i => ((T i).high (f i)).card) := by
  intro d
  refine ((g (3*d)).and (a.grows 1)).mono ?_
  intro i h
  have cmp := (Nat.mul_le_mul_right _ h.1).trans ((T i).high_count _)
  rw [Nat.mul_assoc] at cmp
  unfold orders at *
  change d*((T i).high (f i)).card < (T i).size
  omega

#print axioms high_tiny
#print axioms Tree.compare

end Cut.MixSupply
