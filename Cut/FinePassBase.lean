import Cut.FreePassBase

/-!
The refined family has prescribed exceptional lengths. The endpoints
of the exceptional edges are all distinct, and on each chain the two
sides of the cut have the same number of exceptional edges.
-/

namespace Cut.Join

open List G57

def FineFamily {m : ℕ} (L : ChainLengths m) (p : SkeletonShape m) (N r M : ℕ) : Prop :=
  ∃ (j : ℕ) (g : Option (Fin m) → ℕ) (w : Fin M → Fin m → List Edge),
    (∀ i, Words L p N j r g (w i) ∧
      ((((finRange m).flatMap (w i)).filter (missed j)).map gap).Perm
        ((range r).map Nat.succ) ∧
      ((((finRange m).flatMap (w i)).filter (missed j)).flatMap
        fun e => [e.1,e.2]).Nodup ∧
      ∀ z, (((w i z).filter (missed j)).map
        fun e => if e.1 ≤ j then (1:ℤ) else -1).sum = 0) ∧
    ∀ i i', (∀ e ∈ (finRange m).flatMap (w i), ∃ e' ∈ (finRange m).flatMap (w i'),
      s(e.1,e.2) = s(e'.1,e'.2)) → i = i'

end Cut.Join
