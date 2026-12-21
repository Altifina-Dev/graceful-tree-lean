import Cut.MixWeightReadings

/-! Local order and incidence data for the traversal. On a path
there are at most two incident constraints. In the two leaf cases
there is at most one previous mobile neighbor and one contact. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {V J C W : Type*} {L : Layout V J C} {path : Bool}

def nextTo (s : Finset (Edge V)) (x y : V) :=
  Edge.mobile x y ∈ s ∨ Edge.mobile y x ∈ s

theorem nextTo_swap {s : Finset (Edge V)} {x y : V} (h : nextTo s x y) : nextTo s y x :=
  Or.symm h

def verticesAt [Fintype V] (s : Finset (Edge V)) (x : V) :=
  univ.filter (nextTo s x)

def contactsAt (s : Finset (Edge V)) (x : V) :=
  (s.filter (fun e => e.left = x ∧ e.isContact = true)).image Edge.site

theorem mem_contactsAt {s : Finset (Edge V)} {x : V} {a : ℤ} :
    a ∈ contactsAt s x ↔ Edge.contact x a ∈ s := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hs,b,c⟩ := mem_filter.mp he
    cases e with
    | mobile _ _ => contradiction
    | contact u a =>
      change u = x at b
      subst u
      exact hs
  intro h
  exact mem_image.mpr ⟨.contact x a,mem_filter.mpr ⟨h,rfl,rfl⟩,rfl⟩

namespace Windows
variable [Fintype V] [DecidableEq V] (U : Windows L path W)

def previous (s : Finset (Edge V)) (rank : V → ℕ) (x : V) :=
  (verticesAt s x).filter (fun y => rank y < rank x)

structure Traversal (s : Finset (Edge V)) (rank : V → ℕ) : Prop where
  inj : Function.Injective rank
  contact : ∀ x, (contactsAt s x).card ≤ 1
  leaf : path = false → ∀ x, (previous s rank x).card ≤ 1
  parent : path = false → ∀ w (i : Pos path), i.val = 1 →
    rank (U.slot w (Reserve.first path)) < rank (U.slot w i)
  free : ∀ w (i : Pos path), (path = true ∨ i.val = 1) → contactsAt s (U.slot w i) = ∅
  narrow : path = true → ∀ x, (verticesAt s x).card + (contactsAt s x).card ≤ 2
  separate : path = true → ∀ w i j y, ¬ U.Inside y →
    nextTo s (U.slot w i) y → nextTo s (U.slot w j) y → i = j

end Windows

structure Fixed (H R : ℤ) (path : Bool) where
  labels : Finset ℤ
  bills : Finset ℤ
  avoid : path = true → ∀ a : ℤ, 45*(H-1) ≤ 100*a → 100*a ≤ 55*(H-1) → a ∉ labels
  short : 12*R ≤ H
  sparse : 24*(labels.card + 4*bills.card + 6 : ℕ) ≤ H


end Cut.MixWeight
