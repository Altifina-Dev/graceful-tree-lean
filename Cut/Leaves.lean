import Cut.Grid
import Mathlib.Data.Fintype.EquivFin

/-!
The common-interval lemma for individual leaves.
An equivalence of fibers returns each entry to a leaf at the prescribed parent.
-/

namespace Cut.Hall
open Finset Walk

variable {L : Type*} [Fintype L]

private theorem fiber_size {α : Type*} (hi : α → Bool) (d : α → ℤ)
    (b : Bool) (i : ℤ) (S : Finset α) :
    Fintype.card {u : S // (hi u.val, d u.val) = (b, i)} =
      (S.filter fun x => hi x = b ∧ d x = i).card := by
  rw [Fintype.card_subtype]
  change (S.attach.filter fun u => (hi u.val, d u.val) = (b, i)).card = _
  rw [filter_attach (fun u => (hi u, d u) = (b, i)) S, card_map, card_attach]
  simp only [Prod.mk.injEq]

private theorem assign_fibers {G : Finset Entry} {a Q : ℤ} {R : Set ℤ}
    (hi : L → Bool) (d : L → ℤ) (g : Assignment G a Q R (tally univ hi d)) :
    ∃ e : L ≃ G, ∀ u, ((e u).val.high, (e u).val.d) = (hi u, d u) := by
  let f (u : L) := (hi u, d u)
  let k (v : G) := (v.val.high, v.val.d)
  have hc (z : Bool × ℤ) : Fintype.card {u // f u = z} = Fintype.card {v // k v = z} := by
    obtain ⟨b, i⟩ := z
    rw [Fintype.card_subtype, fiber_size Entry.high Entry.d b i G]
    simp only [f, Prod.mk.injEq]
    cases b
    · exact Int.ofNat_inj.mp (congrArg (fun c : Counts => c.1 i) g.counts.symm)
    · exact Int.ofNat_inj.mp (congrArg (fun c : Counts => c.2 i) g.counts.symm)
  let e (z : Bool × ℤ) := Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- Each named leaf `u` has parent label `a + 4*d u` or `a + Q + 4*d u` according to
`hi u`. The two bijections realize exactly the free label and length intervals. -/
theorem grid_leaves (hi : L → Bool) (d : L → ℤ) {D μ : ℕ} (a Q M : ℤ)
    (hQ : (4 : ℤ) ∣ Q) (hμ : 64 ≤ μ) (small : μ ≤ D) (hm : 4 * (D : ℤ) < M)
    (bounds : ∀ u, -(D : ℤ) ≤ d u ∧ d u ≤ D)
    (donors : ∀ (b : Bool) (i : ℤ), -(μ : ℤ) ≤ i → i ≤ μ →
      1000000 * repeats D μ ^ 3 ≤ (univ.filter fun u => hi u = b ∧ d u = i).card)
    (quota : (Fintype.card L : ℤ) = Q - 2 * M + 1) :
    ∃ (label : L ≃ Set.Icc (a + M) (a + Q - M)) (length : L ≃ Set.Icc M (Q - M)),
      ∀ u, (((label u).val - Placement.parent a Q (hi u) (d u)).natAbs : ℤ) = (length u).val := by
  let C := tally univ hi d
  have outside (i : ℤ) (hx : i ∉ band D) : C.1 i = 0 ∧ C.2 i = 0 := by
    have h (b : Bool) : (univ.filter fun u => hi u = b ∧ d u = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      exact hx ((mem_filter.mp hu).2.2 ▸ mem_Icc.mpr (bounds u))
    simp [C, tally, h]
  have nn (i : ℤ) : 0 ≤ C.1 i ∧ 0 ≤ C.2 i :=
    ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  have hdonor (i : ℤ) (hx : i ∈ band μ) :
      (1000000 : ℤ) * (repeats D μ : ℤ) ^ 3 ≤ C.1 i ∧
      (1000000 : ℤ) * (repeats D μ : ℤ) ^ 3 ≤ C.2 i := by
    obtain ⟨hl, hh⟩ := mem_Icc.mp hx
    simp only [C, tally]
    exact ⟨by exact_mod_cast donors false i hl hh, by exact_mod_cast donors true i hl hh⟩
  have ht : total (band D) C = Q - 2 * M + 1 := by
    unfold C band
    rw [tally_total (fun u _ => mem_Icc.mpr (bounds u)), card_univ, quota]
  obtain ⟨G, g⟩ := grid a Q M hQ hμ small hm outside nn hdonor ht
  obtain ⟨e, he⟩ := assign_fibers hi d g
  have hlabel : Set.BijOn Entry.label ↑G (Set.Icc (a + M) (a + Q - M)) := by
    have eq : (fun y => a + y) '' Set.Icc M (Q - M) = Set.Icc (a + M) (a + Q - M) := by
      ext z
      constructor
      · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
        exact ⟨by dsimp; omega, by dsimp; omega⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨z - a, ⟨by omega, by omega⟩, by dsimp; omega⟩
    rw [← eq]
    exact g.labels
  refine ⟨e.trans (hlabel.equiv _), e.trans (g.lengths.equiv _), ?_⟩
  intro u
  have real := g.actual (e u).val (e u).property
  obtain ⟨hh, hd⟩ := Prod.mk.inj (he u)
  rw [hh, hd] at real
  exact real

#print axioms grid_leaves

end Cut.Hall
