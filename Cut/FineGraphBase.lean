import Cut.CountClass
import Cut.FinePassBase

/-!
The refined conclusion on the given graph. The lower side of the
cut is true. Every skeleton chain lists its edges toward the root.
The vertex list includes the terminal end in addition to the initial
vertices of its edges.
-/

namespace Cut.Count

open List G57

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {m : ℕ}

def lower (f : Label V) (j : ℕ) (x : V) : Bool := decide ((f x).val ≤ j)

noncomputable def chainEdges (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)
    (i : Fin m) : List (V × V) :=
  (finRange ((S.lengths e).len i)).map fun k =>
    (S.vertices e (some ⟨i,k⟩), S.vertices e ((S.lengths e).next (S.shape e) ⟨i,k⟩))

noncomputable def chainVertices (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)
    (i : Fin m) : List V :=
  (chainEdges S e i).map Prod.fst ++ [S.vertices e ((S.lengths e).tip (S.shape e i))]

def FineLabel (T : SimpleGraph V) [DecidableRel T.Adj] (f : Label V) (j r : ℕ) : Prop :=
  (∀ x y, T.Adj x y → (sameSide f j s(x,y) ↔ edgeLength f s(x,y) ≤ r)) ∧
  (∀ x y z, T.Adj x y → T.Adj x z → sameSide f j s(x,y) → sameSide f j s(x,z) → y = z) ∧
  ∃ color : V → Bool,
    (∀ x y, T.Adj x y → color x ≠ color y) ∧
    (∀ x, T.degree x ≠ 2 → color x = lower f j x) ∧
    (∀ b, (Finset.univ.filter fun x => color x = b).card =
      (Finset.univ.filter fun x => lower f j x = b).card) ∧
    ∃ (m : ℕ) (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain), ∀ i,
      ((chainEdges S e i).filter fun z => lower f j z.1 && lower f j z.2).length =
        ((chainEdges S e i).filter fun z => !lower f j z.1 && !lower f j z.2).length ∧
      ∀ b, ((chainVertices S e i).filter fun x => color x == b).length =
        ((chainVertices S e i).filter fun x => lower f j x == b).length

noncomputable def fine_pinned (T : SimpleGraph V) [DecidableRel T.Adj] (j : ℕ)
    (g : V → ℕ) (r : ℕ) :=
  (classes T (fun f => fixes T j g r f ∧ FineLabel T f j r)).card

theorem fine_pinned_le (T : SimpleGraph V) [DecidableRel T.Adj] (j : ℕ) (g : V → ℕ)
    (r : ℕ) : fine_pinned T j g r ≤ pinned T j g r :=
  monotone T fun _ h => h.1

#print axioms fine_pinned_le

end Cut.Count
