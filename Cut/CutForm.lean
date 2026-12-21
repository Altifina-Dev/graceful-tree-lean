import Cut.CutBounds
import Mathlib.Data.Real.Archimedean

/-!
The uniform theorem for every real positive density follows
from the integer reciprocal form. The same choice of the order
threshold works simultaneously for the two proportions.
-/

namespace Cut
open G57

universe u

theorem PositiveFractions.real (th : PositiveFractions.{u}) (η : ℝ) (p : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → n₀ ≤ Fintype.card V →
      η*Fintype.card V ≤ (leaves G:ℝ) →
      η*Fintype.card V ≤ ((Fintype.card V - leaves G : ℕ):ℝ) → Graceful G := by
  obtain ⟨k,h⟩ := exists_nat_gt (1/η)
  have pay : 1 ≤ ((k+3:ℕ):ℝ)*η :=
    (div_le_iff₀ p).mp (h.le.trans (Nat.cast_le.mpr (by omega)))
  have count {x y : ℕ} (a : η*x ≤ (y:ℝ)) : x ≤ (k+3)*y := by
    have le := mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg x)
    rw [one_mul,mul_assoc] at le
    exact_mod_cast le.trans (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))
  obtain ⟨n₀,bound⟩ := th (k+3) (by omega)
  exact ⟨n₀,fun g _ tree big low high => bound g tree big (count low) (count high)⟩

theorem Quantitative.rainbow (th : Quantitative.{u}) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.IsTree → N₀ ≤ Fintype.card V-1 → Rainbow G := by
  classical
  obtain ⟨_,N₀,_,_,bound⟩ := th
  exact ⟨N₀,fun g tree high =>
    (rainbow_iff_graceful tree).mpr (bound g tree high).1.graceful⟩

#print axioms PositiveFractions.real
#print axioms Quantitative.rainbow

end Cut
