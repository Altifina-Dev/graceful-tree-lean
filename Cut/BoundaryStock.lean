import Cut.BoundaryJoin

/-!
Numerical conditions for using the boundary payments. The two
endpoints are 0 and 4P. The reference separation is 4Q₀ and the
width left for restoration starts at depth 8W.
-/

namespace Cut.Boundary
open ScaleHigh BalanceDepth Piles List

structure Space (n W : ℕ) (P S : ℤ) : Prop where
  positive : 1 ≤ n
  endpoint : P = ((n:ℤ)-1)/4
  wide : 2*R S < 4*W
  room : 4*W ≤ Q0 P S

def limit (S : ℤ) (W : ℕ) :=
  (3*allowance.toNat+3) + 2*(4*Reverse.budget W (mu S).toNat) + 3

variable {V C : Type*} {f : Frame V C} {S P : ℤ} {n W : ℕ} {t : V → ℤ}
  {ss : List Slot} {eligible : ℤ → Prop}

structure Parents (eligible : ℤ → Prop) (P S : ℤ) (ss : List Slot)
    (f : Frame V C) (t : V → ℤ) : Prop where
  zero : eligible 0
  suppliers : ∀ w ∈ ss, eligible (2*w.label (2*P))
  donors : ∀ (side : Bool) d, |d| ≤ mu S →
    eligible (4*((if side then b0 P S else a0 S)+d))
  tasks : ∀ x u, f.task x = some u → eligible (4*b0 P S-2*t x)

theorem Space.high (sp : Space n W P S) : 3*T S ≤ 2*P := by
  have := sp.wide
  have := sp.room
  have := depth_cut P S
  omega

theorem Space.donors (sp : Space n W P S) (a : Large S) : 8*(↑(mu S).toNat : ℤ) < 4*Q0 P S := by
  have := sp.wide
  have := sp.room
  have := a.boundary
  have := a.big
  unfold mu radix
  omega

theorem Space.finish (sp : Space n W P S) (a : Large S) {i : Bool} {zs : List ℤ}
    (h : zs.Perm (column P S i (ends S i) ++ column P S i (strip S W))) :
    (zs ++ (tailPay ((n:ℤ)-1)).map (read i) ++ (central P S W i).toList).Perm (line n) := by
  have pos : 0 ≤ (n:ℤ)-1 := by have := sp.positive; omega
  rw [tail_paid pos,append_assoc]
  refine perm_append_comm.append_left _ |>.trans ?_
  rw [← append_assoc]
  have exterior := (h.append_right _).trans (physical_cover a sp.wide sp.room i)
  have tail := excess_append pos
  rw [← sp.endpoint] at tail
  exact (exterior.append_right _).trans (tail.trans (line_perm (by omega)))

theorem limit_le (S : ℤ) {k W : ℕ} (a : Large S) (le : W ≤ k*(mu S).toNat) :
    limit S W ≤ 3*allowance.toNat+6+8*(160*k+1) := by
  have pos := a.mu_min
  have budget := Reverse.budget_bound (W := W) (μ := (mu S).toNat) (by omega)
  have small : Reverse.budget W (mu S).toNat ≤ 160*k+1 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (mu S).toNat by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  unfold limit
  omega

#print axioms Space.finish
#print axioms limit_le

end Cut.Boundary
