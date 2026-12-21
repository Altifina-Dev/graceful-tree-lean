import Cut.MixForestSupply

/-!
Forest case. Choose the component cutoff only after the required
site density is known. The off-hub degree bound can then be made
small enough for the final selection.
-/

namespace Cut.MixForest
open G57 MixSupply MixClose MixOpen MixPlace MixInput Slice Finset Filter
open scoped Classical
noncomputable section

universe v

set_option maxHeartbeats 800000 in
theorem forest_of (realize : Realize.{v}) (T : Family.{v}) (B : Sets T)
    (x : Mixed T) (h : Hubs T B) (y : Forest T B) : Solved T := by
  obtain ⟨g,bias,gp,pools⟩ := separated realize x y
  obtain ⟨E,d,par,_⟩ := parity_pool x
  obtain ⟨c,cp,next⟩ := MixPlace.instances.{v} (2*g) bias d
  obtain ⟨l,use⟩ := y.routes (10000*c)
  let L := 2*(1024+l)
  have grid : 1024 ≤ L := by unfold L; omega
  have even : 2 ∣ L := dvd_mul_right _ _
  obtain ⟨D,F,⟨r,many⟩,routes⟩ := use L (by unfold L; omega)
  obtain ⟨z,_,place⟩ := next D
  let a := rosterCost D c z (forestRate D) + 2*r + g*forestRate D + 2*d*forestRate D
  have cheap : rosterCost D c z (forestRate D) ≤ a := by unfold a; omega
  have rate : 2*r ≤ a := by unfold a; omega
  have pay : g*forestRate D ≤ a := by unfold a; omega
  have reserve : 2*d*forestRate D ≤ a := by unfold a; omega
  obtain ⟨t,_,last⟩ := place L (rosterFactor L (6*a))
  obtain ⟨K,items⟩ := sites x h par (show 0 < L by omega) (needSites a L c t)
  obtain ⟨m,mp,go⟩ := last K
  have high := x.grows (needSize a L c d D m + 8*c*(K+K*K) + g*K)
  refine ((pools.and many).and ((items.and high).and (h.degree_div x.grows mp))).mono ?_
  rintro i ⟨⟨⟨order,plenty⟩,supply⟩,⟨⟨H,p,v,parity⟩,bound⟩,off⟩
  change needSize a L c d D m + 8*c*(K+K*K) + g*K ≤ (T i).size at bound
  have scale := roster_scale grid even le_rfl cp par.2.1 cheap
    (show needSize a L c d D m ≤ (T i).size by omega) v.few.le
  exact finite go (h.root i) v parity off scale (routes i) supply rate gp order plenty
    pay reserve (by omega) (by omega)

#print axioms forest_of

end
end Cut.MixForest
