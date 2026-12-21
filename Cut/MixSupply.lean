import Cut.MixSupplyForest
import Cut.MixSupplyCopies
import Cut.MixSupplyPaths
import Cut.MixSupplyUniform

/-!
The three supplies for the positive-fractions case. We test the
number of distinct leaf parents first. If it is linear, removing
the hubs still leaves linearly many such parents. Then the number
of nonleaf component roots distinguishes the other two cases.
-/

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

universe u

theorem alternatives {T : Family.{u}} {H : Sets T} (a : Mixed T) (h : Hubs T H) :
    Copies T H ∨ Forest T H ∨ Paths T := by
  rcases tiny_or_linear (orders T) (fun i => (T i).parents.card) with small|large
  · exact .inr (.inr (paths a small))
  have parents := retain (s := fun i => (T i).parents) (r := H) large h.tiny
  rcases tiny_or_linear (orders T) (fun i => ((T i).roots (H i)).card) with few|many
  · exact .inr (.inl (forest a ⟨h,few,parents⟩))
  exact .inl (copies a h many)

theorem supplies {T : Family.{u}} (a : Mixed T) :
    ∃ (H : Sets T) (f : ℕ → ℕ), Hubs T H ∧ Grows f ∧
      (∀ i, H i = insert (T i).R.root ((T i).high (f i))) ∧
      (Copies T H ∨ Forest T H ∨ Paths T) := by
  obtain ⟨H,f,h,g,e⟩ := hubs a
  exact ⟨H,f,h,g,e,alternatives a h⟩

theorem of_supplies
    (byCopies : ∀ (T : Family.{u}) (H : Sets T), Mixed T → Hubs T H → Copies T H → Solved T)
    (byForest : ∀ (T : Family.{u}) (H : Sets T), Mixed T → Hubs T H → Forest T H → Solved T)
    (byPaths : ∀ T : Family.{u}, Mixed T → Paths T → Solved T) :
    PositiveFractions.{u} := by
  apply uniform
  intro T a
  obtain ⟨H,_,h,_,_,cases⟩ := supplies a
  rcases cases with c|f|p
  · exact byCopies T H a h c
  · exact byForest T H a h f
  exact byPaths T a p

#print axioms alternatives
#print axioms supplies
#print axioms of_supplies

end Cut.MixSupply
