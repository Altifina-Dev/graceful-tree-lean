import Cut.WidePathStart

/-!
Throughout the short interval of direct steps the total contributions
of the at most three prescribed positions and two prescribed sums
are bounded by a constant times n k. Thus the active width stays
within one scheduling unit of k.
-/

namespace Cut.Join.One

open List Opening.Prepare Schedule

variable {n D R k F t : ℕ}

noncomputable abbrev square (k F : ℕ) (b : Bool) :=
  measured (used k F b).x (used k F b).y (used k F b).edges

theorem discrepancy_bound (b : Bool) (k F t : ℕ) :
    discrepancy (used k F b).x (used k F b).y (used k F b).edges t ≤ 8 := by
  have count (xs : List ℕ) : before t xs ≤ xs.length := length_filter_le _ _
  have x := count (used k F b).x
  have y := count (used k F b).y
  have z : before (2*t) ((used k F b).edges.map Opening.Edge.payment) ≤
      (used k F b).edges.length := by
    rw [← length_map (f := Opening.Edge.payment)]
    exact length_filter_le _ _
  have xe : (used k F b).x.length ≤ 2 := by cases b <;> simp [used]
  have ye : (used k F b).y.length ≤ 1 := by cases b <;> simp [used]
  have ze : (used k F b).edges.length ≤ 2 := by cases b <;> simp [used]
  unfold discrepancy
  rw [abs_eq_max_neg,abs_eq_max_neg]
  omega

namespace Spec

variable (s : Spec n D R k F)
include s

theorem deviation (b : Bool) (low : (k-2)*(k-2) ≤ t) (high : t ≤ F) :
    |square k F b t - (k:ℤ)*k| ≤ ↑(100*(n*k):ℕ) := by
  have hk := s.plenty.1
  obtain ⟨hb,hs⟩ := square_id (show 2 ≤ k by omega)
  have he := s.last
  unfold start at he
  rw [Nat.mul_assoc 5] at he
  have le := s.room.1
  have h₀ : k ≤ n*k := Nat.le_mul_of_pos_left _ (by have := s.size.large; omega)
  cases b <;>
    simp [square,measured,used,Opening.capped,Opening.cap,Opening.Edge.payment,mark,abs_le] <;> omega

theorem close (b : Bool) (low : (k-2)*(k-2) ≤ t) (high : t ≤ F) :
    let w := height (square k F b) t
    0 ≤ square k F b t ∧ k ≤ 2*w ∧ w ≤ 2*k ∧ k ≤ w+unit w n ∧ w ≤ k+unit w n := by
  obtain ⟨_,_,_,hn,_,ha,_⟩ := s.plenty
  apply Grid.Width.late_root (by have := s.size.large; omega) hn
  have bound : 16*(n*n)*(100*(n*k)) ≤ k*k := by
    linarith only [Nat.mul_le_mul_right k ha,Nat.zero_le (n*n*n*k)]
  exact (mul_le_mul_of_nonneg_left (s.deviation b low high) (by positivity)).trans (by
    exact_mod_cast bound)

theorem width (b : Bool) (low : (Opening.Prepare.first 0 (k-2)).t ≤ t) (high : t ≤ F) :
    let w := height (square k F b) t
    0 ≤ square k F b t ∧ 100000*n*n+2*R ≤ w ∧ 4*w ≤ t ∧
    80*t ≤ (100000000*k+1)*w ∧
    (speed n:ℤ)*(2*discrepancy (used k F b).x (used k F b).y (used k F b).edges t+1) ≤ w := by
  simp [Opening.Prepare.first] at low
  obtain ⟨_,_,h,_,_,_,hs,_⟩ := s.plenty
  obtain ⟨_,_,span,_,_,deep⟩ := s.room
  obtain ⟨pos,lo,hi,_⟩ := s.close b low high
  refine ⟨pos,by omega,by omega,?_,?_⟩
  · linarith only [span,high,Nat.mul_le_mul_left k lo,Nat.zero_le (height (square k F b) t),
      Nat.zero_le (k*k)]
  · have hm : 2*discrepancy (used k F b).x (used k F b).y (used k F b).edges t+1 ≤ 17 := by
      have := discrepancy_bound b k F t
      omega
    apply (mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg (speed n))).trans
    omega

end Spec

#print axioms Spec.width
#print axioms Spec.close

end Cut.Join.One
