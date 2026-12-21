import Cut.WidthRoots

/-!
Applying the square-root estimates with explicit constants for the
separation and band parameters.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}

variable (c : Conditions J B h W Q n R)
include c

include d in
theorem tuning :
    1000000000*(n*n)*J ≤ B ∧ 1000000000*Schedule.speed n*Q ≤ B ∧
    1000000000*Schedule.speed n ≤ B ∧ 1000000000*(n*n) ≤ B := by
  have hj : 0 < J := by have := d.parameters.bands.large; omega
  have hq : 0 < Q := by have := d.parameters.enough; omega
  have hn := Nat.le_mul_of_pos_left (n*n) hq
  have hs := Nat.le_mul_of_pos_right (Schedule.speed n) hq
  have hn' := Nat.le_mul_of_pos_right (n*n) hj
  have hs' := Nat.le_mul_of_pos_right (Q*Schedule.speed n) hj
  have a : 1000000000*(n*n)*J ≤ B := by
    linarith only [c.budget,Nat.mul_le_mul_right J hn,Nat.zero_le (Q*J),
      Nat.zero_le (Q*(n*n)*J),Nat.zero_le (Q*Schedule.speed n*J)]
  have b : 1000000000*Schedule.speed n*Q ≤ B := by
    linarith only [c.budget,hs',Nat.zero_le (Q*J),Nat.zero_le (Q*(n*n)*J),
      Nat.zero_le (Q*Schedule.speed n*J)]
  exact ⟨a,b,by linarith only [hs,b],by linarith only [hn',a]⟩

theorem early_size (low : h*h ≤ t) (high : t ≤ I.top) :
    let w := ht d false t
    0 ≤ square d false t ∧ h ≤ 2*w ∧ t-I.origin ≤ 4096*B*w ∧ B*w ≤ 2*(B*h+(t-I.origin)) := by
  have := d.parameters.bands.large_unit
  have := d.parameters.bands.large
  have := d.parameters.bands.large_height
  obtain ⟨lo,hi⟩ := ready_early d c.windows c.height low high
  exact early_root (by omega) (by omega) lo hi

theorem late_size (low : Late I s t) (high : t ≤ I.finalRank s) :
    let w := ht d s t
    0 ≤ square d s t ∧ I.k ≤ 2*w ∧ w ≤ 2*I.k ∧
      I.k ≤ w+Schedule.unit w n ∧ w ≤ I.k+Schedule.unit w n := by
  have hk : 16*(n*n) ≤ I.k := by
    linarith only [I.lower,c.room,Nat.zero_le (B*m),Nat.zero_le R,Nat.zero_le (n*n)]
  apply late_root c.pos hk
  apply le_trans (mul_le_mul_of_nonneg_left (ready_late d low high) (by positivity))
  have hi := Nat.mul_le_mul_right m (tuning d c).1
  have e : 16*(n*n)*(1024*(m*scale J h B m)) ≤ I.k*I.k := by
    unfold scale
    have hm : 16*(n*n)*(1024*m*J)*64 ≤ I.k := by
      linarith only [hi,I.lower,Nat.zero_le h,Nat.zero_le (n*n*m*J),Nat.zero_le I.k]
    calc
      _ = 16*(n*n)*(1024*m*J)*(h+B*m) := by ring
      _ ≤ 16*(n*n)*(1024*m*J)*(64*I.k) := Nat.mul_le_mul_left _ I.lower
      _ = 16*(n*n)*(1024*m*J)*64*I.k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  exact_mod_cast e

include d in
theorem scarce :
    100000*(n*n)*(m+1) ≤ I.k ∧ 100000*(m+1) ≤ I.k ∧
    100000*Schedule.speed n*m ≤ I.k := by
  have b := tuning d c
  have Bn := b.2.2.2
  have h₁ := Nat.mul_le_mul_right m Bn
  have h₂ := Nat.mul_le_mul_right m b.2.2.1
  have h₃ := c.height
  have a : 100000*(n*n)*(m+1) ≤ I.k := by
    linarith only [h₁,h₃,I.lower,Bn,Nat.zero_le (n*n*m),Nat.zero_le (n*n),Nat.zero_le I.k]
  have pos := c.pos
  exact ⟨a,(Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < n*n by positivity))).trans a,
    by linarith only [h₂,I.lower,Nat.zero_le h,Nat.zero_le (Schedule.speed n*m),Nat.zero_le I.k]⟩

#print axioms early_size
#print axioms late_size
#print axioms scarce

end Cut.Join.Grid.Width
