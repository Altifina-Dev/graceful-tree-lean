import Cut.RootInterface

/-!
The core labels and the additional leaves at P use exactly the same
list as their lengths, counting the root as a loop of length zero.
-/

namespace Cut.Double

open G57 List Finset

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {a : V → Prop}
    {x y z e w u₀ v : V} {D P t : ℕ} {f : V → ℕ}

def Bare (R : Rooting V) (a : V → Prop) (u v : V) : Prop :=
  ∃ w, R.graph.Adj u w ∧ R.graph.Adj w v ∧
    (∀ x, x ≠ u → x ≠ v → x ≠ w →
      (R.graph.Adj u x ∨ R.graph.Adj v x) ∧
      ∀ z t, R.graph.Adj x z → R.graph.Adj x t → z = t) ∧
    ∀ x, a x → x = u ∨ x = v

def Eligible (R : Rooting V) (a : V → Prop) (u v : V) : Prop :=
  ∀ x, a x → x ≠ u → x ≠ v → ∃ z, R.graph.Adj x z ∧ z ≠ u ∧ z ≠ v

def Restored (R : Rooting V) (a : V → Prop) (u v : V) (D P : ℕ) : Prop :=
  ∃ (f : V → ℕ) (extra : List ℕ),
    f u = 0 ∧ f v = P ∧ Function.Injective f ∧
    (∀ x, a x → f x ≤ D ∨ (P ≤ f x ∧ f x ≤ P+D)) ∧ extra.length ≤ D ∧
    (univ.toList.map f ++ extra).Nodup ∧
    (∀ i ∈ univ.toList.map f ++ extra, i ≤ D ∨ (P-D ≤ i ∧ i ≤ P+D)) ∧
    (univ.toList.map f ++ extra).Perm
      (univ.toList.map (fun x => Nat.dist (f x) (f (R.parent x))) ++ extra.map (Nat.dist P))

end Cut.Double
