import Cut.FiberPairs
import Cut.TilesBatch

/-! Interface between the residue construction and the repair induction.
Each large terminal in column i can take its two partners in different
columns from two distinct surviving rows. All their entries are smaller. -/

namespace Cut.Fibers
open Tiles

def Smaller (x : ℤ) (a : Row) := ∀ j, 100*|col j a| ≤ 99*|x|

def Spares (m : ℤ) (L : List Row) : Prop :=
  ∀ (B : Finset Row), 2*(B.card : ℤ) ≤ budget m →
  ∀ (i : Fin 3) (x : ℤ), m/500 < |x| → |x| ≤ m →
  ∃ (j k : Fin 3) (a b : Row), a ∈ L ∧ b ∈ L ∧ a ∉ B ∧ b ∉ B ∧ a ≠ b ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x+col j a+col k b = 0 ∧ Smaller x a ∧ Smaller x b

end Cut.Fibers
