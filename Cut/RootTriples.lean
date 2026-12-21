import Cut.RootProgression

/-!
The three-edge operation and the complementary pair of labels
for two siblings. Cutting the last edge of the operation keeps
the same two first lengths.
-/

namespace Cut.Root

open List

def gap (x y : ℕ) := ((x : ℤ)-y).natAbs

def lengths (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => gap a x :: lengths x xs

def triple (h x : ℕ) := [x,h-x,h-2*x]

theorem triple_edges {h x : ℕ} (hi : 2*x < h) :
    lengths h (triple h x) = [h-x,h-2*x,x] := by
  simp [triple,lengths,gap]
  omega

theorem triple_perm {h x : ℕ} (hi : 2*x < h) :
    (lengths h (triple h x)).Perm (triple h x) := by
  rw [triple_edges hi]
  exact perm_append_comm (l₁ := [h-x,h-2*x]) (l₂ := [x])

theorem triple_fresh (us : List ℕ) {G h : ℕ} (space : ample G us) (high : 6*G ≤ h) :
    ∃ x, 2*G < x ∧ x < 3*G ∧ modulus ∣ x ∧ Fresh us (triple h x) := by
  let ls : List Line := [(0,2),(2*h,-2),(2*h,-4)]
  have hp : 0 < G := by unfold ample modulus need at space; omega
  have good : Line.good ls := by
    refine ⟨show 3 ≤ 7 by decide,?_,?_⟩
    · simp [ls,Line.regular]
    · simp [ls,Line.apart,Line.scale]
      omega
  have hm : 0 < modulus := by decide
  unfold ample at space
  have hc : 2*G+modulus*need us ≤ 3*G := by rw [Nat.mul_assoc] at space; omega
  obtain ⟨x,le,lt,e,f⟩ := progression us good hm hc
  refine ⟨x,le,lt,Nat.dvd_of_mod_eq_zero e,f _ ?_⟩
  simp [ls,Line.eval,Line.twice,triple]
  omega

theorem pair_fresh (us : List ℕ) {h d : ℕ} (hd : 0 < d)
    (room : 3*(d*need us)+3 ≤ h) :
    ∃ x, h < 3*x ∧ 3*x < 2*h ∧ d ∣ x ∧ Fresh us [x,h-x] := by
  let ls : List Line := [(0,2),(2*h,-2)]
  have good : Line.good ls := by
    refine ⟨show 2 ≤ 7 by decide,?_,?_⟩
    · simp [ls,Line.regular]
    · simp [ls,Line.apart,Line.scale]
  have hc : h/3+d*need us ≤ 2*h/3 := by omega
  obtain ⟨x,le,lt,e,f⟩ := progression us good hd hc
  refine ⟨x,by omega,by omega,Nat.dvd_of_mod_eq_zero e,f _ ?_⟩
  simp [ls,Line.eval,Line.twice]
  omega

theorem sibling_lengths {x h : ℕ} (lt : x < h) :
    [gap h x,gap h (h-x)] = [h-x,x] := by
  simp [gap]
  omega

#print axioms triple_fresh
#print axioms pair_fresh

end Cut.Root
