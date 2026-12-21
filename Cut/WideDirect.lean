import Cut.WidthJoint
import Cut.WideRank
import Cut.WideTrace

/-!
For wide grids all steps in the outer opening may be direct.
A step in the middle range increases the dyadic rank because its
size is at least the current position divided by 16384 B.
-/

namespace Cut.Join.Grid.Width

open G57 Opening.Prepare Schedule

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)
variable {n R b D T : ℕ}

theorem outer_all_direct (pr : Prepared d false b D R n)
    (c : Conditions J B h W Q n R)
    (budget : 32768*B*(Nat.log 2 I.top + 1) ≤ h)
    (hb : 100000000*h ≤ b) (bound : 2*b+14+8*(3*h+131*h+3) ≤ T) :
    Direct I.u false D R T (d.used false) := by
  let a := 16384*B
  have hh : 0 < h := by have := d.parameters.bands.large_height; omega
  have ha : 0 < a := by
    have := d.parameters.bands.large_unit
    have := d.parameters.bands.large
    unfold a
    omega
  have hk : 0 < I.k := by have := I.wide; omega
  have small : 2*a*(Nat.log 2 I.top + 1) ≤ h := by
    rw [show 2*a = 32768*B by unfold a; omega]
    exact budget
  have span : I.finalRank false ≤ I.k*(131*h) := (late_span d false).trans_eq (by ring)
  obtain ⟨js,checks,count⟩ := pr.data.ranked_checks (Rank.value h a I.k I.top) (by
    intro x y lo hi step
    change (beginAt I false).t ≤ x at lo
    rw [(outer_first I).1] at lo
    change y ≤ I.finalRank false at hi
    have len : 2*ht d false x ≤ y-x := (step.width pr.data.range.scale).1
    have lxy := step.1
    have upper := lxy.le.trans hi
    obtain ⟨one,_,three⟩ := outer_direct d c lo upper
    refine Rank.increases hh ha hk small step.1 ?_ ?_ ?_
    · intro low
      have := one low
      omega
    · intro low high
      have hr : x ≤ a*ht d false x := (high_outer d c low high).1
      have adv : x+ht d false x ≤ y := by omega
      linarith only [hr,Nat.mul_le_mul_left a adv]
    · intro high
      have := three high
      omega)
  have cost := count.trans (Rank.bound hh ha hk small span)
  exact ⟨0,h,b,_,_,_,js,by have := d.parameters.bands.large_height; omega,by omega,
    pr.placed,pr.top,pr.bottom,exact_weight d false,checks,by omega⟩

theorem strips_wide (c : Conditions J B h W Q n R) (size : Schedule.Size n D)
    (gap : 1000000*n*n ≤ g)
    (cost : 10000000000000000*(B*B)*(n*n) ≤ h ∨ 32768*B*(Nat.log 2 I.top + 1) ≤ h)
    (hT : 1280000000*h ≤ T) :
    Strips I.u false D R T (d.used false) ∧ Strips I.u true D R T (d.used true) := by
  have bound := (limit (show 1 ≤ h by have := d.parameters.bands.large_height; omega)).trans hT
  rcases cost with big | budget
  · exact both d c big size gap le_rfl bound
  exact ⟨(outer_all_direct d (prepared d c size gap le_rfl false) c budget le_rfl bound).strips,
    inner d c size gap le_rfl bound⟩

#print axioms outer_all_direct
#print axioms strips_wide

end Cut.Join.Grid.Width
