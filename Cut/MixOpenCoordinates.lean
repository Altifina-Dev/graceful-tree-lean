import Cut.MixOpenFrame

/-!
Translate the two depth coordinates into local labels. Positions
on opposite sides are separated as soon as the remaining length
range is larger than six opening intervals.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

def firstAt (X i : ℕ) := (i : ℤ)-X
def lastAt (X S M j : ℕ) := (M : ℤ)+S-X-j
def paidAt (S M h : ℕ) := (M : ℤ)+S-h

variable {T : Tree} {H : Finset T.V} {p q : T.V → ℤ}
    {X S M : ℕ} {A B : Finset ℕ} {E : Finset (ℕ × ℕ)} {a b : ℕ → T.V}

theorem first_inj (X : ℕ) : Function.Injective (firstAt X) := by
  intro i j h
  unfold firstAt at h
  omega

theorem last_inj (X S M : ℕ) : Function.Injective (lastAt X S M) := by
  intro i j h
  unfold lastAt at h
  omega

theorem paid_inj (S M : ℕ) : Function.Injective (paidAt S M) := by
  intro i j h
  unfold paidAt at h
  omega

structure Coords (T : Tree) (X S M : ℕ) (A B : Finset ℕ)
    (a b : ℕ → T.V) (q : T.V → ℤ) : Prop where
  left : ∀ i ∈ A, q (a i) = firstAt X i
  right : ∀ i ∈ B, q (b i) = lastAt X S M i

theorem Seating.coords (v : Seating T H p X A B E a b) (S M : ℕ) :
    ∃ q, Coords T X S M A B a b q ∧ Set.EqOn q p H := by
  have l (x) (hx : x ∈ A.image a) := mem_image.mp hx
  have r (x) (hx : x ∈ B.image b) := mem_image.mp hx
  choose! i low ei using l
  choose! j high ej using r
  let q (x) := if x ∈ A.image a then firstAt X (i x) else lastAt X S M (j x)
  have here (t) (ht : t ∈ A) : q (a t) = firstAt X t := by
    have m : a t ∈ A.image a := mem_image_of_mem _ ht
    unfold q
    rw [if_pos m,v.left (low _ m) ht (ei _ m)]
  refine ⟨q,⟨here,?_⟩,?_⟩
  · intro t ht
    have m : b t ∈ B.image b := mem_image_of_mem _ ht
    unfold q
    rw [if_neg (disjoint_right.mp v.disjoint m),v.right (high _ m) ht (ej _ m)]
  intro x hx
  obtain ⟨t,ht,rfl,e⟩ := v.sites x hx
  exact (here _ ht).trans e

theorem Diagram.separated (d : Diagram X S A B E) (room : 6*S < M)
    {i j : ℕ} (a : i ∈ A) (b : j ∈ B) :
    2*(S : ℤ) < lastAt X S M j - firstAt X i := by
  have := d.left _ a
  have := d.right _ b
  unfold lastAt firstAt
  omega

theorem Coords.labels (c : Coords T X S M A B a b q)
    (d : Diagram X S A B E) (room : 6*S < M) :
    Set.InjOn q (A.image a ∪ B.image b : Finset T.V) := by
  intro x hx y hy e
  rcases mem_union.mp hx with l|l <;> rcases mem_union.mp hy with r|r
  · obtain ⟨i,u,rfl⟩ := mem_image.mp l
    obtain ⟨j,v,rfl⟩ := mem_image.mp r
    rw [c.left i u,c.left j v] at e
    exact congrArg a (first_inj X e)
  · obtain ⟨i,u,rfl⟩ := mem_image.mp l
    obtain ⟨j,v,rfl⟩ := mem_image.mp r
    rw [c.left i u,c.right j v] at e
    have := d.separated room u v
    omega
  · obtain ⟨i,u,rfl⟩ := mem_image.mp l
    obtain ⟨j,v,rfl⟩ := mem_image.mp r
    rw [c.right i u,c.left j v] at e
    have := d.separated room v u
    omega
  obtain ⟨i,u,rfl⟩ := mem_image.mp l
  obtain ⟨j,v,rfl⟩ := mem_image.mp r
  rw [c.right i u,c.right j v] at e
  exact congrArg b (last_inj X S M e)

theorem Coords.bound (c : Coords T X S M A B a b q)
    (d : Diagram X S A B E) (room : 6*S < M) :
    ∀ x ∈ A.image a ∪ B.image b, -(X : ℤ) ≤ q x ∧ q x ≤ (M : ℤ) + S - X := by
  intro x hx
  rcases mem_union.mp hx with l|r
  · obtain ⟨i,u,rfl⟩ := mem_image.mp l
    rw [c.left i u,firstAt]
    have := d.left _ u
    omega
  obtain ⟨i,u,rfl⟩ := mem_image.mp r
  rw [c.right i u,lastAt]
  have := d.right _ u
  omega

#print axioms Seating.coords
#print axioms Coords.labels

end Cut.MixOpen
