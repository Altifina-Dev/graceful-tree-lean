import Cut.MixOpenLend

/-!
The interface of the opening. The label of a placed vertex is
already in local coordinates. Adding X recovers its actual label.
Payment of the first S deficits therefore leaves the length
interval from 1 to M.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Frame (T : Tree) (H P : Finset T.V) (p : T.V → ℤ) (X S M : ℕ) : Prop where
  old : H ⊆ P
  shift : X ≤ S
  labels : Set.InjOn p P
  lengths : Set.InjOn (fee T p) (arcs T.R P)
  range : ∀ x ∈ P, -(X : ℤ) ≤ p x ∧ p x ≤ (M : ℤ) + S - X
  lower : ∀ i : ℤ, -(X : ℤ) ≤ i → i < 0 → i ∈ P.image p
  upper : ∀ i : ℤ, (M : ℤ) < i → i ≤ (M : ℤ)+S-X → i ∈ P.image p
  covers : ∀ i : ℤ, (M : ℤ) < i → i ≤ (M : ℤ)+S →
    i ∈ (arcs T.R P).image (fee T p)

noncomputable def fixed (T : Tree) (P : Finset T.V) (p : T.V → ℤ) (M : ℕ) :=
  (P.image p).filter (fun x => 0 ≤ x ∧ x ≤ (M : ℤ))

noncomputable def charges (T : Tree) (P : Finset T.V) (p : T.V → ℤ) (M : ℕ) :=
  ((arcs T.R P).image (fee T p)).filter (fun x => 1 ≤ x ∧ x ≤ (M : ℤ))

structure Sparse (T : Tree) (P : Finset T.V) (p : T.V → ℤ) (M G b : ℕ) : Prop where
  bills : (charges T P p M).card ≤ b
  low : ∀ r : ℕ, ((fixed T P p M).filter (fun i => i < (r : ℤ))).card ≤ b + 16*(r/G+1)
  high : ∀ r : ℕ, ((fixed T P p M).filter (fun i => (M : ℤ)-r < i)).card ≤ b + 16*(r/G+1)

structure Menu (T : Tree) (P : Finset T.V) (p : T.V → ℤ)
    (M S L : ℕ) (A : ℕ → Finset T.V) (z : ℕ → T.V → ℤ) : Prop where
  many : ∀ j ≤ S/10, S/(200*L) ≤ (A j).card
  free : ∀ j ≤ S/10, ∀ v ∈ A j, v ∉ P
  apart : ∀ i ≤ S/10, ∀ j ≤ S/10, ∀ x ∈ A i, ∀ y ∈ A j, ¬ T.G.Adj x y
  distinct : ∀ j ≤ S/10, Set.InjOn (z j) (A j)
  available : ∀ j ≤ S/10, ∀ v ∈ A j, 0 ≤ z j v ∧ z j v ≤ M ∧ z j v ∉ P.image p
  offer : ∀ j ≤ S/10, ∀ v ∈ A j, ∃ y ∈ P, T.G.Adj v y ∧
    p y - z j v = (M : ℤ)-j ∧ ∀ x ∈ P, T.G.Adj v x → x = y

def Offers (T : Tree) (P : Finset T.V) (p : T.V → ℤ) (M S L : ℕ) :=
  ∃ A z, Menu T P p M S L A z

structure Diagram (X S : ℕ) (A B : Finset ℕ) (E : Finset (ℕ × ℕ)) : Prop where
  lo : X ≤ S
  left : ∀ x ∈ A, x ≤ 2*S
  right : ∀ y ∈ B, y ≤ 2*S
  first : range X ⊆ A
  last : range (S-X) ⊆ B
  incidence : E ⊆ A ×ˢ B
  unique : Set.InjOn (fun e => e.1+e.2) (E : Set (ℕ × ℕ))
  complete : range S ⊆ E.image (fun e => e.1+e.2)

structure Seating (T : Tree) (H : Finset T.V) (p : T.V → ℤ)
    (X : ℕ) (A B : Finset ℕ) (E : Finset (ℕ × ℕ))
    (a b : ℕ → T.V) : Prop where
  left : Set.InjOn a A
  right : Set.InjOn b B
  disjoint : Disjoint (A.image a) (B.image b)
  sites : ∀ x ∈ H, ∃ i ∈ A, a i = x ∧ (i : ℤ)-X = p x
  internal : ∀ x ∈ A.image a, ∀ y ∈ A.image a, T.G.Adj x y → x ∈ H ∧ y ∈ H
  outer : ∀ x ∈ B.image b, ∀ y ∈ B.image b, ¬ T.G.Adj x y
  edges : ∀ i ∈ A, ∀ j ∈ B, T.G.Adj (a i) (b j) ↔ (i,j) ∈ E

end Cut.MixOpen
