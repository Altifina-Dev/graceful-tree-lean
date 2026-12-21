import Cut.RootFresh
import G57.SkeletonRoot
import Mathlib.Data.Nat.Dist

/-!
Interface to the one-parent construction. The parent of the root is
the root itself, so both lists include the single zero entry.
-/

namespace Cut.Root

open G57

universe u

def Realizes {V : Type u} [Fintype V] (R : Rooting V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ f R.root = 0 ∧ (∀ x, f x ≤ Λ*Fintype.card V) ∧
  (Finset.univ.toList.map (fun x => Nat.dist (f x) (f (R.parent x)))).Perm
    (Finset.univ.toList.map f)

def Principle : Prop :=
  ∀ {V : Type u} [Fintype V] (R : Rooting V), ∃ f, Realizes R f

end Cut.Root
