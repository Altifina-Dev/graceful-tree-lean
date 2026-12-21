import Cut.BandFit

/-! Each requested sum admits linearly many pairs in the correct
residue classes. Both lists are injective, so each previously used
entry excludes at most one trial in its column. -/

namespace Cut.Fibers

variable {i j c m : ℤ}

def budget (m : ℤ) := m/(10000000*R)

structure Pairs (i j c m x : ℤ) where
  y : ℤ → ℤ
  z : ℤ → ℤ
  injy : Function.Injective y
  injz : Function.Injective z
  total : ∀ u, x+y u+z u = 0
  horizontal : ∀ u, Horiz i (y u)
  vertical : ∀ u, ∃ s, Vert j s ∧ z u = c*s
  near : ∀ u, 0 ≤ u → u ≤ budget m →
    1000000*|2*y u+x| ≤ m ∧ 1000000*|2*z u+x| ≤ m

theorem pairs (x : ℤ) (hi : Index i) (hj : Index j) (mode : Mode c) (big : Large m) :
    Nonempty (Pairs i j c m x) := by
  obtain ⟨s,h⟩ := progression x hi hj mode
  let a := (-x-2*c*s)/(2*c*R)
  let t (u : ℤ) := s+R*(a+u)
  let z (u : ℤ) := c*t u
  let y (u : ℤ) := -x-z u
  have inj : Function.Injective z := by
    intro u v e
    dsimp only [z, t, R,P,Q] at e
    rcases mode with rfl | rfl <;> omega
  refine ⟨y,z,?_,inj,?_,?_,?_,?_⟩
  · intro u v e
    apply inj
    dsimp only [y] at e
    omega
  · intro u
    dsimp only [y]
    omega
  · intro u
    exact (h (a+u)).2
  · intro u
    exact ⟨t u,(h (a+u)).1,rfl⟩
  · intro u hu hb
    have e : |2*z u+x| ≤ 4*R*(1+u) := by
      dsimp only [z,t,a,R,P,Q]
      rcases mode with rfl | rfl <;> rw [abs_eq_max_neg] <;> omega
    rw [show 2*y u+x = -(2*z u+x) by dsimp only [y]; ring, abs_neg]
    unfold Large at big
    unfold budget at hb
    unfold R P Q at *
    omega

end Cut.Fibers

#print axioms Cut.Fibers.pairs
