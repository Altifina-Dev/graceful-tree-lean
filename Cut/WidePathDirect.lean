import Cut.WidePathWidth

/-!
Use the direct cover of the unoccupied part of each opening.
Both parities use the same starting square of width k−2.
-/

namespace Cut.Join.One

open Opening.Prepare Schedule

variable {n D R k F : ℕ}

namespace Spec

variable (s : Spec n D R k F)
include s

theorem space : (Opening.Prepare.first 0 (k-2)).t + 3*n*(Opening.Prepare.first 0 (k-2)).w ≤ F := by
  obtain ⟨_,_,_,_,low,_⟩ := s.room
  have h := s.first
  unfold start at h
  simp [Opening.Prepare.first]
  linarith only [low,h,Nat.mul_le_mul_left (3*n) (Nat.sub_le k 2),
    Nat.zero_le (k-2),Nat.zero_le (n*k)]

theorem profile (b : Bool) :
    Profile (U k F) (V F b) (2*k-1) k (100000000*k) D R 0 (k-2) F (k-1)
      (distance n) n (b.toNat:ℤ) 1 (used k F b).x (used k F b).y
      (used k F b).marks (used k F b).edges := by
  obtain ⟨hk,_,_,_,hl,_⟩ := s.plenty
  refine ⟨s.placed b,s.bottom b,s.top b _,s.spacing b,s.size,le_rfl,by omega,s.space,
    fun _ lo hi => s.width b lo hi,?_⟩
  have lb : (k-2)*(k-2) ≤ F := by have := s.space; simp [Opening.Prepare.first] at this; omega
  obtain ⟨_,lo,_,hi,other⟩ := s.close b lb le_rfl
  have pos : 1 ≤ unit (height (square k F b) F) n := by
    rw [unit,Nat.le_div_iff_mul_le (by have := s.size.large; positivity),Nat.one_mul]
    have := s.plenty.2.2.2.1
    omega
  dsimp only
  have := s.room.1
  cases b <;> simp only [square,U,V,Bool.toNat_false,Bool.toNat_true] at * <;> omega

theorem direct {N n₁ n₂ A h G : ℕ} (u : Layout (2*k-1) N n₁ n₂ A 0)
    (side b : Bool) (x : u.U side = U k F) (y : u.V side = V F b)
    (kh : k ≤ 2*h) (large : 10^7 ≤ G) :
    Direct u side D R (128*G*h) (used k F b) := by
  have pr := s.profile b
  rw [← x,← y] at pr
  have hk := s.plenty.1
  apply scheduled_direct (Z := k) (H := 2*k) pr
  · omega
  · have := Nat.mul_le_mul_right h large
    rw [Nat.mul_assoc 128]
    omega
  · omega
  · have := s.room.2.2.1
    rw [show k*(2*k) = 2*(k*k) by ring]
    omega
  · intro t lo hi
    simp [Opening.Prepare.first] at lo
    exact (s.close b lo hi).2.1
  · exact moment (by omega) b F

end Spec

#print axioms Spec.direct

end Cut.Join.One
