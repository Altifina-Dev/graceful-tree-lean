import Cut.FreePassRun
import Cut.JoinScale

/-!
The transfer budget and the lengths after additional free passes.
At a boundary each affected group uses two ends per packet. Giving
both ends a further 2d edges therefore adds 4d per packet, exactly
the increase in the right hand side of the adjustment equation.
-/

namespace Cut.Transfers

open List Exchange Packets

theorem Adjusted.extend {p P s t M : ℕ} {a b j y len : ℕ → ℕ}
    (adj : Adjusted p P s t M a b j y len) (d : ℕ) :
    Adjusted p (P+d) s t M a b j y (fun z => len z + 2*d) := by
  constructor
  · intro z hz h
    rw [adj.fixed z hz h]
    omega
  · intro i hi
    have hc (f g : ℕ → ℕ) :
        total (fun u => f u + 2*d + (g u + 2*d)) M =
          total (fun u => f u + g u) M + M * (4*d) := by
      have he : (fun u => f u + 2*d + (g u + 2*d)) =
          (fun u => (f u + g u) + 4*d) := funext (fun _ => by omega)
      rw [he,total,Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,total]
    rw [hc (fun u => len (y (j i + u))) (fun u => len (y (t + (j i + u)))),
      ← Nat.add_assoc,adj.exact_length i hi,Nat.mul_add 4,Nat.mul_add M,Nat.add_assoc]

#print axioms Adjusted.extend

end Cut.Transfers

namespace Cut.Join

open List Exchange

variable {F V P C D K N h k s n₁ n₂ v R A B : ℕ}

/-- An allocation with a bound on the transfer rounds. Surplus rounds
can be reassigned to the other outer passes without changing the credits. -/
theorem allocate_bounded (fit : Fit C D K N h k s n₁ n₂)
    (hK : threshold F C D ≤ K) (hk : 3 * V ≤ k)
    (hh : 128 * C * (P + 8) ≤ h) :
    ∃ v R A B, Allocation F V P C D N h k s n₁ n₂ v R A B ∧ 128*R ≤ h+128 := by
  obtain ⟨v,R,A,B,alloc⟩ := allocate fit hK hk hh
  let R' := min R (h/(128*C)+1)
  let A' := 4*(R-R')+A
  have hc := fit.positive
  have eq : 4*R'+A' = 4*R+A := by unfold A' R'; omega
  refine ⟨v,R',A',B,⟨alloc.large,alloc.odd,alloc.width,?_,alloc.room,?_,?_,
    alloc.inner,?_,alloc.innerCredit,alloc.sparse⟩,?_⟩
  · rw [eq]
    exact alloc.size
  · unfold R'
    rw [min_def]
    split
    · exact alloc.enough
    · calc
        _ ≤ weight D * (128*C*(h/(128*C)+1)) :=
          Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ h (show 0 < 128*C by omega)).le
        _ = _ := by unfold reserve; ring
  · unfold A'
    exact alloc.outer.trans (Nat.le_add_left ..)
  · rw [eq]
    exact alloc.outerCredit
  · have hb := (Nat.mul_le_mul_right (h/(128*C)) (show 128 ≤ 128*C by omega)).trans
      (Nat.mul_div_le _ _)
    unfold R'
    omega

theorem Allocation.pass_count (alloc : Allocation F V P C D N h k s n₁ n₂ v R A B) :
    n₁ + n₂ + (2*k-1)*(8*R+4*P+2*((A-P)+(B-P))) = N+1 := by
  have he : 8*R+4*P+2*((A-P)+(B-P)) = 2*(4*R+A)+2*B := by
    have := alloc.outer
    have := alloc.inner
    omega
  rw [he,← alloc.width,← alloc.size]
  ring

#print axioms allocate_bounded
#print axioms Allocation.pass_count

end Cut.Join
