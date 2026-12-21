import Cut.RootTriples

/-!
Seven labels for a connection. Display each as an affine function
of the trial v, multiplied by two to clear the two denominators.
-/

namespace Cut.Root

open List

def forward (p d H v : ℕ) :=
  let t := v+d
  let A := p+t
  let B := A+v
  let x := B+t
  [A,B,v,t,x,(H+x)/2,(H-x)/2]

def backward (p d H v : ℕ) :=
  let t := v+d
  let A := p-t
  let B := A-v
  let x := B-t
  [t,v,A,B,x,(H+x)/2,(H-x)/2]

def plusForms (p d H : ℕ) : List Line :=
  [(2*p+2*d,2),(2*p+2*d,4),(0,2),(2*d,2),(2*p+4*d,6),
    (H+p+2*d,3),((H:ℤ)-p-2*d,-3)]

def minusForms (p d H : ℕ) : List Line :=
  [(2*d,2),(0,2),(2*(p:ℤ)-2*d,-2),(2*(p:ℤ)-2*d,-4),(2*(p:ℤ)-4*d,-6),
    ((H:ℤ)+p-2*d,-3),((H:ℤ)-p+2*d,3)]

theorem plus_good {p d H : ℕ} (hp : 0 < p) (hd : 0 < d) (hh : 0 < H) (ne : p ≠ d) :
    Line.good (plusForms p d H) := by
  refine ⟨le_rfl,?_,?_⟩
  · simp [plusForms,Line.regular]
  · simp [plusForms,Line.apart,Line.scale]
    omega

theorem minus_good {p d H : ℕ} (hd : 0 < d) (hh : 0 < H) (ne : p ≠ d) :
    Line.good (minusForms p d H) := by
  refine ⟨le_rfl,?_,?_⟩
  · simp [minusForms,Line.regular]
  · simp [minusForms,Line.apart,Line.scale]
    omega

structure Span (F p d H : ℕ) : Prop where
  start : 0 < p
  high : p ≤ 10000*F
  pos : 0 < d
  low : d < 3*F
  debt : p ≠ d
  finish : 9900*F < H
  top : H ≤ 10000*F
  sdiv : modulus ∣ p
  ddiv : modulus ∣ d
  hdiv : modulus ∣ H

structure Parameter (F p H v : ℕ) : Prop where
  low : 1000*F < v
  high : v < 1100*F
  residue : v % (2*modulus) = (p+H) % (2*modulus)

variable {F p d H v : ℕ} (a : Span F p d H) (b : Parameter F p H v)

theorem Parameter.divisibility (x : ℕ) (b : Parameter F p H v)
    (hp : modulus ∣ p) (hH : modulus ∣ H) (he : x % (2*modulus) = (p+v) % (2*modulus))
    (le : x ≤ H) :
    modulus ∣ v ∧ modulus ∣ x ∧ modulus ∣ (H+x)/2 ∧ modulus ∣ (H-x)/2 ∧
    2*((H+x)/2) = H+x ∧ 2*((H-x)/2) = H-x := by
  have := b.residue
  unfold modulus at *
  omega

include a b

theorem plus_eq (hp : p ≤ 5000*F) :
    (plusForms p d H).map (Line.eval v) = (forward p d H v).map Line.twice := by
  have := a.low
  have := a.finish
  have := b.high
  have := b.low
  let x := p+(v+d)+v+(v+d)
  have he : x % (2*modulus) = (p+v) % (2*modulus) := by
    have := a.ddiv
    have := a.sdiv
    have := a.hdiv
    have := b.residue
    unfold x
    unfold modulus at *
    omega
  obtain ⟨_,_,_,_,h₁,h₂⟩ := b.divisibility x a.sdiv a.hdiv he (by unfold x; omega)
  unfold x at h₁ h₂
  simp [plusForms,forward,Line.twice,Line.eval]
  omega

theorem minus_eq (hp : 5000*F < p) :
    (minusForms p d H).map (Line.eval v) = (backward p d H v).map Line.twice := by
  have := a.low
  have := a.high
  have := a.finish
  have := b.high
  have := b.low
  let x := p-(v+d)-v-(v+d)
  have he : x % (2*modulus) = (p+v) % (2*modulus) := by
    have := a.ddiv
    have := a.sdiv
    have := a.hdiv
    have := b.residue
    unfold x
    unfold modulus at *
    omega
  obtain ⟨_,_,_,_,h₁,h₂⟩ := b.divisibility x a.sdiv a.hdiv he (by unfold x; omega)
  unfold x at h₁ h₂
  simp [minusForms,backward,Line.twice,Line.eval]
  omega

#print axioms plus_good
#print axioms minus_good
#print axioms plus_eq
#print axioms minus_eq

end Cut.Root
