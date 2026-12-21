import Cut.EndsConstants
import Cut.EndsDonors
import Cut.SliceSplit

/-!
Select different remaining components for the fixed positions.
The first color still has at least one third of the original
number of sites outside the closed set.
-/

namespace Cut.Ends
open G57 Piles ScaleHigh Finset
open scoped Classical

variable {V : Type*} [Fintype V] {tree : Rooting V} {w x : V}
    {A F : Finset V} {χ : V → Bool} {t weight : V → ℕ}
    {u m c k : ℕ} {S : ℤ} {tag : V → V}

theorem distinct_components (p : Small tree w x A χ t weight c k u)
    (chosen : Chosen A.card S)
    (split : Slice.Split tree F tag (componentLimit A.card S).toNat)
    (few : (F.card : ℤ) ≤ 10000000*mu S) (requests : (m : ℤ) ≤ 5000*mu S) :
    ∃ B : Finset V, B ⊆ side A χ (χ tree.root) \ F ∧ B.card = m ∧
      Set.InjOn tag (B : Set V) := by
  obtain ⟨pos,_,room,_⟩ := chosen.component
  apply split.choose _ (by omega)
  have size := p.many
  have := chosen.outside
  have := (closure_count chosen.large requests).2
  have := le_card_sdiff F (side A χ (χ tree.root))
  have need := mul_le_mul_of_nonneg_right requests pos.le
  have bound : 3 * ((m*(componentLimit A.card S).toNat : ℕ) : ℤ) ≤ A.card := by
    rw [Nat.cast_mul,Int.toNat_of_nonneg pos.le]
    rw [mul_assoc] at room
    omega
  omega

#print axioms distinct_components

end Cut.Ends
