import Cut.RestRoute

/-!
The aggregate bound on parked paths is all that enters the schedule.
In particular it need not be known which paths will be parked.
-/

namespace Cut.Opening.Prepare.Rest
open List Schedule

structure Funding (W : ℕ → ℤ) (L F z B n P : ℕ) : Prop where
  deep : 100*z ≤ F
  big : 10000 ≤ z
  early : 1000*P ≤ z
  charge : ∀ t r, L ≤ t → t ≤ F → (B+1)*r ≤ 4*t → (B+1)*r ≤ 4*P →
    (t < 2*L → r = 0) →
    8*r ≤ tol (height W t) n ∧
    100*(t*r) ≤ height W t/(2*n)*(height W t/(2*n))
  terminal : ∀ r, (B+1)*r ≤ 4*P → 8*r ≤ tol (height W F) n

structure Credit (L z B P t : ℕ) (xs : List ℕ) : Prop where
  early : ∀ x ∈ xs, 100*x ≤ z
  small : (B+1)*xs.length ≤ 4*P
  rank : (B+1)*xs.length ≤ 4*t
  first : t < 2*L → xs.length = 0

variable {W : ℕ → ℤ} {L F P n z B t u : ℕ} {s : Boundary} {i : Site}
    {xs new live : List ℕ}

theorem Credit.mono (h : Credit L z B P t xs) (le : t ≤ u) : Credit L z B P u xs :=
  ⟨h.early,h.small,h.rank.trans (by omega),fun ht => h.first (by omega)⟩

theorem Credit.few (h : Credit L z B P t xs) (fund : Funding W L F z B n P)
    (len : 4 ≤ B+1) : 1000*xs.length ≤ z := by
  have cmp := (Nat.mul_le_mul_right xs.length len).trans h.small
  have := fund.early
  omega

theorem Credit.hold (h : Credit L z B P t s.held)
    (fund : Funding W L F z B n P) (state : State i s)
    (site : Prefix i) (time : i.t = t) (rank : i.b ≤ t)
    (len : i.l+i.e ≤ t) (allowed : Allowed B (flag L P t) s new live) :
    Credit L z B P t (s.hold new live).held := by
  by_cases direct : t < 2*L ∨ P < t
  · have eq : new = [] ∧ live = s.active := by
      simpa [Allowed,flag,direct] using allowed
    simpa [Boundary.hold,eq.1] using h
  have info : (new ++ live).Perm s.active ∧
      (B+1)*(s.held.length+new.length) ≤ 4*s.y.length := by
    simpa [Allowed,flag,direct] using allowed
  have cap := info.2
  rw [state.y,site.sizeY] at cap
  have size : (s.hold new live).held.length = s.held.length+new.length := length_append
  refine ⟨?_,by rw [size]; omega,by rw [size]; omega,by omega⟩
  intro v hv
  have hit := (state.hold allowed).sub (mem_append_left _ hv)
  have := site.upperX v hit
  have := fund.early
  omega

end Cut.Opening.Prepare.Rest
