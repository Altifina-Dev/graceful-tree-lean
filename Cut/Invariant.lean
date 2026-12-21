import G57.Rainbow
import G57.Skeleton
import Mathlib.Data.ENat.Basic

/-! The quantitative invariant in Section 1. We count unordered edges,
and retain the same vertex bijection when passing from colors to a cut. -/

namespace Cut
open G57

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev Label (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

/-- The given vertex bijection realizes every length exactly once. -/
def Realizes (f : Label V) : Prop :=
  ∃ d : G.edgeSet ≃ Fin (Fintype.card V - 1),
    ∀ x y (hxy : G.Adj x y), edgeLength f s(x,y) =
      (d ⟨s(x,y), G.mem_edgeSet.mpr hxy⟩).val + 1

theorem graceful_iff : Graceful G ↔ ∃ f, Realizes G f := Iff.rfl

/-- On a tree, it suffices to check no two distinct edges have the same color. -/
theorem realizes_iff (ht : G.IsTree) (f : Label V) :
    Realizes G f ↔ Function.Injective (fun e : G.edgeSet => edgeLength f e.val) := by
  classical
  constructor
  · rintro ⟨d,hd⟩
    have H (e : G.edgeSet) : edgeLength f e.val = (d e).val + 1 := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => exact hd x y (G.mem_edgeSet.mp he)
    intro e e' h
    apply d.injective
    apply Fin.ext
    apply Nat.succ.inj
    exact (H e).symm.trans (h.trans (H e'))
  · intro hi
    have inj : Function.Injective (lengthIndex G f f.injective) := by
      intro e e' h
      apply hi
      change edgeLength f e.val = edgeLength f e'.val
      rw [lengthIndex_spec f f.injective e, lengthIndex_spec f f.injective e', h]
    have hc : Fintype.card G.edgeSet = Fintype.card (Fin (Fintype.card V - 1)) := by
      rw [Fintype.card_fin, ← SimpleGraph.edgeFinset_card]
      have he := ht.card_edgeFinset
      omega
    have bij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, hc⟩
    exact ⟨Equiv.ofBijective _ bij, fun x y h =>
      lengthIndex_spec f f.injective ⟨s(x,y), G.mem_edgeSet.mpr h⟩⟩

/-- The cut follows label j. Equality of the two comparisons means a missed edge. -/
def sameSide (f : Label V) (j : ℕ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => ((f x).val ≤ j ↔ (f y).val ≤ j),
    fun _ _ => propext Iff.comm⟩

@[simp] theorem sameSide_mk (f : Label V) (j : ℕ) (x y : V) :
    sameSide f j s(x,y) ↔ ((f x).val ≤ j ↔ (f y).val ≤ j) := Iff.rfl

variable [DecidableRel G.Adj]

noncomputable def misses (f : Label V) (j : ℕ) : ℕ := by
  classical
  exact (G.edgeFinset.filter (sameSide f j)).card

def Attains (r : ℕ) : Prop :=
  ∃ (f : Label V) (j : ℕ), Realizes G f ∧ j+1 < Fintype.card V ∧ misses G f j = r

/-- The minimum over all labelings and cuts, or infinity if none exist. -/
noncomputable def sigma : ℕ∞ := by
  classical
  exact if h : ∃ r, Attains G r then ↑(Nat.find h) else ⊤

theorem sigma_le_iff (b : ℕ) :
    sigma G ≤ (b : ℕ∞) ↔ ∃ r, Attains G r ∧ r ≤ b := by
  classical
  unfold sigma
  split
  next h =>
    rw [ENat.coe_le_coe]
    exact ⟨fun hle => ⟨_, Nat.find_spec h, hle⟩,
      fun ⟨_, ha, hr⟩ => le_trans (Nat.find_min' h ha) hr⟩
  next h =>
    constructor
    · intro hle
      exact False.elim ((ENat.coe_lt_top b).not_ge hle)
    · rintro ⟨r, hr, _⟩
      exact False.elim (h ⟨r, hr⟩)

theorem attains_of_graceful (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) (h : Graceful G) :
    ∃ r, Attains G r ∧ r ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨f, hf⟩ := (graceful_iff G).mp h
  refine ⟨misses G f 0, ⟨f, 0, hf, hn, rfl⟩, ?_⟩
  rw [← ht.card_edgeFinset]
  exact Finset.card_filter_le _ _

theorem sigma_eq_top_iff (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    sigma G = ⊤ ↔ ¬ Graceful G := by
  constructor
  · intro hs hg
    have hb := (sigma_le_iff G _).mpr (attains_of_graceful G ht hn hg)
    rw [hs] at hb
    exact (ENat.coe_lt_top _).not_ge hb
  · intro h
    have hno : ¬∃ r, Attains G r := by
      rintro ⟨_, f, _, hf, _, _⟩
      exact h ((graceful_iff G).mpr ⟨f,hf⟩)
    simp [sigma, hno]

/-- Alpha-labeling stated directly in terms of every adjacent pair. -/
def Alpha : Prop :=
  ∃ (f : Label V) (j : ℕ), Realizes G f ∧ j+1 < Fintype.card V ∧
    ∀ x y, G.Adj x y → ¬ ((f x).val ≤ j ↔ (f y).val ≤ j)

theorem alpha_iff : Alpha G ↔ Attains G 0 := by
  classical
  have H (f : Label V) (j : ℕ) :
      misses G f j = 0 ↔ ∀ x y, G.Adj x y → ¬ ((f x).val ≤ j ↔ (f y).val ≤ j) := by
    unfold misses
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h x y he
      exact h (show s(x,y) ∈ G.edgeFinset by simpa using he)
    · intro h e he
      induction e using Sym2.ind with
      | _ x y => exact h x y (by simpa using he)
  simp only [Alpha, Attains, H]

theorem sigma_eq_zero : sigma G = 0 ↔ Alpha G := by
  rw [alpha_iff, ← nonpos_iff_eq_zero]
  change sigma G ≤ ((0 : ℕ) : ℕ∞) ↔ _
  rw [sigma_le_iff]
  exact ⟨fun ⟨_,h,hr⟩ => Nat.eq_zero_of_le_zero hr ▸ h,
    fun h => ⟨0,h,le_rfl⟩⟩

end Cut

#print axioms Cut.realizes_iff
#print axioms Cut.sigma_eq_top_iff
#print axioms Cut.sigma_eq_zero
