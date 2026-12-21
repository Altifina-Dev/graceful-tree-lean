import Cut.MixMarkParts
import Cut.MixRepairRich

/-!
Many different repair lists are tested at once. Each successful
candidate asks for a small set of entries. To bound changes it
suffices to count how often one given entry is requested.
-/

namespace Cut.MixMark
open MixMenu Finset Pick
open scoped Classical
noncomputable section

variable {A J X I O : Type*}

def tally (u : Finset J) (f : J → Finset A) (s : Finset A) : ℝ :=
  (u.filter (fun j => f j ⊆ s)).card

theorem tally_mean (p : Law X) (u : Finset J) (f : J → Finset A) (s : X → Finset A) :
    p.avg (fun x => tally u f (s x)) = ∑ j ∈ u, prob p (fun x => f j ⊆ s x) := by
  unfold prob
  rw [← Law.avg_sum p u (fun x j => hit (f j ⊆ s x))]
  apply p.avg_congr
  intro x _
  have e (j : J) : hit (f j ⊆ s x) = if f j ⊆ s x then (1:ℝ) else 0 := by
    by_cases h : f j ⊆ s x <;> simp [h,hit]
  simp only [e]
  rw [← sum_filter]
  simp [tally]

theorem tally_lower {p : Law X} {u : Finset J} {f : J → Finset A} {s : X → Finset A}
    {a : ℝ} (h : ∀ j ∈ u, a ≤ prob p (fun x => f j ⊆ s x)) :
    a * u.card ≤ p.avg (fun x => tally u f (s x)) := by
  rw [tally_mean]
  simpa [mul_comm] using sum_le_sum h

def Narrow (d : ℕ) (s : (I → O) → Finset A) :=
  ∀ i, ∃ t : Finset A, t.card ≤ d ∧
    ∀ x y, (∀ k, k ≠ i → x k = y k) → ∀ a, a ∉ t → (a ∈ s x ↔ a ∈ s y)

def Stable (d : ℕ) (f : (I → O) → ℝ) :=
  ∀ i x y, (∀ k, k ≠ i → x k = y k) → |f x - f y| ≤ (d : ℝ)

theorem tally_bound {u : Finset J} {f : J → Finset A} {s t a : Finset A} {h : ℕ}
    (load : ∀ z, Dict.load u f z ≤ h) (g : ∀ z, z ∉ a → z ∈ s → z ∈ t) :
    tally u f s ≤ tally u f t + (a.card : ℝ)*h := by
  let bad (z : A) := u.filter (fun j => z ∈ f j)
  have size := card_biUnion_le_card_mul a bad h (fun z _ => load z)
  have sub : u.filter (fun j => f j ⊆ s) ⊆
      u.filter (fun j => f j ⊆ t) ∪ a.biUnion bad := by
    intro j hj
    obtain ⟨m,sub⟩ := mem_filter.mp hj
    refine mem_union.mpr (or_iff_not_imp_right.mpr fun no => mem_filter.mpr ⟨m,?_⟩)
    intro z hz
    exact g z (fun ha => no (mem_biUnion.mpr ⟨z,ha,mem_filter.mpr ⟨m,hz⟩⟩)) (sub hz)
  have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left size _))
  unfold tally
  exact_mod_cast b

theorem Narrow.tally_stable {d h : ℕ} {s : (I → O) → Finset A} {f : J → Finset A}
    {u : Finset J} (hs : Narrow d s) (load : ∀ z, Dict.load u f z ≤ h) :
    Stable (d*h) (fun x => tally u f (s x)) := by
  intro i x y eq
  obtain ⟨a,small,valid⟩ := hs i
  have cap : (a.card : ℝ)*h ≤ (↑(d*h) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right h small
  have down := tally_bound (s := s x) (t := s y) load (fun z hz => (valid x y eq z hz).mp)
  have up := tally_bound (s := s y) (t := s x) load (fun z hz => (valid x y eq z hz).mpr)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

#print axioms tally_mean
#print axioms Narrow.tally_stable

end
end Cut.MixMark
