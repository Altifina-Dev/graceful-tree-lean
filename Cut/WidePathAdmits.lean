import Cut.WideInputs
import Cut.WidePathLayout
import Cut.WidePathDirect
import Cut.WidePathPrescribed
import Cut.IntervalFinal

/-!
For any sufficiently large scale h a single chain admits openings
without exceptions. The width can be chosen between h and h+2.
-/

namespace Cut.Join.One

open G57 Opening.Prepare

theorem path_build (G K : ℕ) (large : 10^7 ≤ G) :
    ∃ H, ∀ {N h B : ℕ} (L : ChainLengths 1) (p : SkeletonShape 1),
    p.Rooted → L.order = N+1 → H ≤ h → B ≤ h → Scale.Fits G B 1 N h →
    ∃ k, h ≤ k ∧ k ≤ h+2 ∧
      WideAdmits L p 2 (128*G) K N h k 0 (12000*(h*(h+B*1))) := by
  obtain ⟨D,R,hD,fill⟩ := direct_fills Fibers.interval_principle
  let n := 1000000000+100000000*(D*D)
  have size : Schedule.Size n D := ⟨hD,Nat.le_add_right _ _,Nat.le_add_left _ _⟩
  refine ⟨threshold n R + K + 3,?_⟩
  intro N h B L p root order hh hb fit
  obtain ⟨k,hk,kh,pieces⟩ := choose_k h
  have two : k ≤ 2*h := by omega
  obtain ⟨bound,free,lower⟩ := Grid.scale_bounds fit large (by omega)
    (k := k) (by omega) (by omega)
  rw [Nat.mul_assoc 4] at free
  have sq : h*h ≤ h*(h+B*1) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have space : 100*(h*h) ≤ N := by omega
  have long : K*h ≤ N := (Nat.mul_le_mul_right h (by omega : K ≤ h)).trans (by omega)
  have len : 2 ≤ 128*G*h := by
    have := Nat.mul_le_mul_right h large
    rw [Nat.mul_assoc 128]
    omega
  obtain ⟨b,par⟩ : ∃ b : Bool, N%2 = b.toNat := by
    by_cases hz : N%2 = 0
    · exact ⟨false,hz⟩
    · exact ⟨true,by simp; omega⟩
  obtain ⟨F,J,n₁,n₂,A,u,o,i,x,y,z,w,used⟩ := allocate (R := R) size (by omega) two space b par
  obtain ⟨x₀,es,a⟩ := stem o u false true x y
  obtain ⟨y₀,fs,t⟩ := stem i u true b z w
  have pre := prescribed a t root order par long len
  obtain ⟨ps,ho⟩ := fill (o.direct u false true x y two large)
  obtain ⟨qs,hi⟩ := fill (i.direct u true b z w two large)
  exact ⟨k,hk,kh,pre.wide_admits ho hi pieces bound (by omega) (by omega)⟩

#print axioms path_build

end Cut.Join.One
