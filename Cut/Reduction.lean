import Cut.Invariant
import Mathlib.Tactic.Ring

/-! Section 1. The conditional implication below separates the three construction
problems. The denominators of the small constants can be taken to be integers. -/

namespace Cut
open G57

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- With N edges the budget is b/N. Multiplying avoids rounding in the statement. -/
def Budget (b : ℕ) : Prop :=
  ∃ r, Attains G r ∧ r * (Fintype.card V - 1) ≤ b

theorem budget_iff (hn : 2 ≤ Fintype.card V) (b : ℕ) :
    Budget G b ↔ sigma G ≤ ((b / (Fintype.card V - 1) : ℕ) : ℕ∞) := by
  rw [sigma_le_iff]
  simp only [Budget, Nat.le_div_iff_mul_le (show 0 < Fintype.card V - 1 by omega)]

theorem Budget.mono {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (h : Budget G a) (hab : a ≤ b) : Budget G b := by
  obtain ⟨r, hr, ha⟩ := h
  exact ⟨r, hr, ha.trans hab⟩

theorem Budget.graceful {G : SimpleGraph V} [DecidableRel G.Adj] {a : ℕ}
    (h : Budget G a) : Graceful G := by
  obtain ⟨_, ⟨f, _, hf, _, _⟩, _⟩ := h
  exact (graceful_iff G).mpr ⟨f,hf⟩

def LongChains : Prop :=
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card V → A * skeletonEdges G ≤ Fintype.card V - 1 →
      Budget G (B * skeletonEdges G ^ 2)

def FewNonleaves : Prop :=
  ∃ D : ℕ, 0 < D ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card V → D * (Fintype.card V - leaves G) ≤ Fintype.card V - 1 →
      Graceful G

def PositiveFractions : Prop :=
  ∀ d : ℕ, 2 < d → ∃ n₀ : ℕ,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → n₀ ≤ Fintype.card V → Fintype.card V ≤ d * leaves G →
      Fintype.card V ≤ d * (Fintype.card V - leaves G) → Graceful G

def Quantitative : Prop :=
  ∃ C N₀ : ℕ, 0 < C ∧ 0 < N₀ ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → N₀ ≤ Fintype.card V - 1 →
      Budget G (C * skeletonEdges G ^ 2) ∧ C * skeletonEdges G ^ 2 ≤ 4 * C * leaves G ^ 2

theorem skeleton_to_leaves (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) (C : ℕ) :
    C * skeletonEdges G ^ 2 ≤ 4 * C * leaves G ^ 2 := by
  have hm := skeleton_bound ht hn
  calc
    _ ≤ C * (2 * leaves G) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

/-- If the mean chain length is small, every graceful labeling suffices. -/
theorem short_mean (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) (hg : Graceful G)
    {A : ℕ} (hm : Fintype.card V - 1 ≤ A * skeletonEdges G) :
    Budget G (A ^ 2 * skeletonEdges G ^ 2) := by
  obtain ⟨r, hr, hb⟩ := attains_of_graceful G ht hn hg
  refine ⟨r, hr, ?_⟩
  rw [← mul_pow, sq]
  exact Nat.mul_le_mul (hb.trans hm) hm

theorem of_three_constructions (hl : LongChains.{u}) (hf : FewNonleaves.{u})
    (hp : PositiveFractions.{u}) : Quantitative.{u} := by
  obtain ⟨A,B,hA,hB,chains⟩ := hl
  obtain ⟨D,hD,few⟩ := hf
  let d := 2*A + D
  obtain ⟨n₀,both⟩ := hp d (by unfold d; omega)
  refine ⟨max B (A^2), max n₀ 1, by omega, by omega, ?_⟩
  intro V _ G _ ht hN
  have hn : 2 ≤ Fintype.card V := by omega
  refine ⟨?_, skeleton_to_leaves G ht hn _⟩
  by_cases h : A * skeletonEdges G ≤ Fintype.card V - 1
  · exact (chains G ht hn h).mono (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hg : Graceful G := by
    by_cases hq : D * (Fintype.card V - leaves G) ≤ Fintype.card V - 1
    · exact few G ht hn hq
    apply both G ht (by omega)
    · have hm := skeleton_bound ht hn
      calc
        _ ≤ A * skeletonEdges G := by omega
        _ ≤ A * (2 * leaves G) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * A * leaves G := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by unfold d; omega)
    · exact le_trans (show Fintype.card V ≤ D * (Fintype.card V - leaves G) by omega)
        (Nat.mul_le_mul_right _ (by unfold d; omega))
  exact (short_mean G ht hn hg (A := A) (by omega)).mono
    (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem rainbow_large (h : Quantitative.{0}) : LargeOrders := by
  classical
  obtain ⟨_, N₀, _, _, bound⟩ := h
  refine ⟨N₀+1, ?_⟩
  intro n hn S ht
  apply (rainbow_iff_graceful ht).mpr
  exact (bound S ht (by rw [Fintype.card_fin]; omega)).1.graceful

/-- The denominator d corresponds to the constant 1/√d. -/
def SmallLeaves : Prop :=
  ∃ d : ℕ, 0 < d ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card V → d * leaves G ^ 2 ≤ Fintype.card V - 1 → Alpha G

theorem small_leaves (h : Quantitative.{u}) : SmallLeaves.{u} := by
  obtain ⟨C,N₀,_,hN₀,bound⟩ := h
  refine ⟨N₀ + 4*C, by omega, ?_⟩
  intro V _ G _ ht hn hf
  have hl := leaves_ge_two ht hn
  have h1 : N₀ ≤ N₀ * leaves G ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  rw [add_mul] at hf
  obtain ⟨hB,hc⟩ := bound G ht (by omega)
  obtain ⟨r, hr, hc'⟩ := hB.mono hc
  have hz : r = 0 := by
    by_contra hne
    have := Nat.le_mul_of_pos_left (Fintype.card V - 1) (show 0 < r by omega)
    omega
  exact (alpha_iff G).mpr (hz ▸ hr)

/-- Subdivision preserves the leaf count, which is at most a+1 for an a-edge tree. -/
theorem alpha_of_leaf_count (h : SmallLeaves.{u}) :
    ∃ D : ℕ, 0 < D ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ),
      G.IsTree → 2 ≤ Fintype.card V → leaves G ≤ a+1 →
      D * a ^ 2 ≤ Fintype.card V - 1 → Alpha G := by
  obtain ⟨d,hd,small⟩ := h
  refine ⟨4*d, by omega, ?_⟩
  intro V _ G _ a ht hn hf hb
  apply small G ht hn
  have hl := leaves_ge_two ht hn
  calc
    _ ≤ d * (2*a) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 4*d * a ^ 2 := by ring
    _ ≤ _ := hb

end Cut

#print axioms Cut.budget_iff
#print axioms Cut.of_three_constructions
#print axioms Cut.rainbow_large
#print axioms Cut.small_leaves
#print axioms Cut.alpha_of_leaf_count
