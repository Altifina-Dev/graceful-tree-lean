import Cut.PileTwo
import Cut.DoubleCore

/-!
The one-parent lemma suffices for both concentrated cases.
-/

namespace Cut.Piles

open G57 SimpleGraph

universe u
variable {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y : V}

theorem two_parents (one : Root.Principle.{u}) (ht : T.IsTree) (ne : x ≠ y)
    (q : 1 ≤ Fintype.card V - leaves T)
    (s : 100*Root.Λ*(Fintype.card V - leaves T) ≤ (pile T x).card)
    (t : 100*Root.Λ*(Fintype.card V - leaves T) ≤ (pile T y).card) : Graceful T := by
  apply two_of_core _ ht ne q s t
  intro W _ R a u v D P h e size wide
  exact Double.core one R a h e size wide

theorem single (one : Root.Principle.{u}) (ht : T.IsTree) (hn : 2 ≤ Fintype.card V)
    (size : Root.Λ * (Fintype.card V - (pile T x).card) < Fintype.card V) :
    Graceful T := by
  apply one_parent one ht x _ size
  apply root_not_leaf
  have two : 2 ≤ Root.Λ := by decide
  have := Nat.mul_le_mul_right (Fintype.card V - (pile T x).card) two
  omega

#print axioms two_parents
#print axioms single

end Cut.Piles
