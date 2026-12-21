import Cut.JoinWalks

/-!
Families of walks on a subdivision. The cut and all tip labels are common.
The distinction between two members is visible on the set of unordered
edges in the label interval, hence survives every tree automorphism.
-/

namespace Cut.Join

open List G57

def WordFamily {m : ℕ} (L : ChainLengths m) (p : SkeletonShape m) (N r M : ℕ) : Prop :=
  ∃ (j : ℕ) (g : Option (Fin m) → ℕ) (w : Fin M → Fin m → List Edge),
    (∀ i, Words L p N j r g (w i)) ∧ ∀ i i',
      (∀ e ∈ (finRange m).flatMap (w i), ∃ e' ∈ (finRange m).flatMap (w i'),
        s(e.1,e.2) = s(e'.1,e'.2)) → i = i'

end Cut.Join
