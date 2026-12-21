import Cut.MixCloseBase
import Cut.MixWeightPlan

/-!
The mobile part of the tree and its numerical layout. Both
orientations of a mobile edge have the same cost. A contact uses
the already placed label of its neighbor, which identifies that
neighbor uniquely.
-/

namespace Cut.MixClose
open G57 MixSupply Slice Finset
open scoped Classical
noncomputable section

variable {T : Tree} {J C W : Type*} [Fintype W] {path : Bool}

structure Model (F : Board T) (mobile : Finset T.V)
    (P : MixWeight.Plan ↥mobile J C W path) (M : ℕ) : Prop where
  away : Disjoint mobile F.P
  fixed : MixOpen.fixed T F.P F.p M ⊆ P.fixed.labels
  charges : MixOpen.charges T F.P F.p M ⊆ P.fixed.bills
  edge : ∀ x y : ↥mobile, T.G.Adj x.val y.val ↔ MixWeight.nextTo P.s x y
  touch : ∀ x : ↥mobile, ∀ a : ℤ, MixWeight.Edge.contact x a ∈ P.s ↔
    ∃ y ∈ F.P, T.G.Adj x.val y ∧ F.p y = a
  inside : ∀ w i, ¬MixWeight.retained i →
    ∀ y, T.G.Adj (P.U.slot w i).val y → y ∈ mobile

def selected {mobile : Finset T.V} (P : MixWeight.Plan ↥mobile J C W path) (Q : Finset C) :=
  ((univ : Finset ↥mobile).filter (fun x => P.L.comp x ∈ Q)).image Subtype.val

end
end Cut.MixClose
