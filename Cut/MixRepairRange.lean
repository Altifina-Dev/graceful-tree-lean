import Cut.MixRepairEligible

/-!
Numerical bounds for the free entries. The direction s,3s changes
any difference by at most 3s. The near-endpoint rule uses one
fifteenth of a displacement and the midpoint rule uses one half.
-/

namespace Cut.MixRepair
open Rotation List

variable {path : Bool} {M K s : ℤ} {z v : Port} {e : Edge}

structure Free (path : Bool) (M K d : ℤ) (v : Port) : Prop where
  range : 1000*|v.2| ≤ 475*M
  anchor : path = true → v.1 = anchorEdge → 1000*|v.2| ≤ 37*M
  shrink : Shrink K d v.2

private theorem bounds (hk : 100000 ≤ K) (hm : 100*K ≤ M) (hs : 1000*s ≤ K)
    (edge : |v.2| *15 ≤ 14*|z.2|+45*s+15 ∧ 1000*|z.2| ≤ 502*M ∨
      |v.2| *2 ≤ |z.2|+6*s+2 ∧ 1000*|z.2| ≤ 810*M)
    (near : path = true → v.1 = anchorEdge →
      15*|v.2| ≤ |z.2|+45*s+15 ∧ 1000*|z.2| ≤ 502*M ∨ |v.2| ≤ 2*s) :
    Free path M K z.2 v := by
  refine ⟨by omega,fun a b => ?_,by unfold Shrink; omega⟩
  have := near a b
  omega

set_option maxHeartbeats 1300000 in
theorem origin_free (hk : 100000 ≤ K) (hm : 100*K ≤ M) (a : eligible path M z)
    (lo : 1 ≤ s) (hi : 1000*s ≤ K) (m : v ∈ rest path z (origin path M z s)) :
    Free path M K z.2 v := by
  obtain ⟨mv,ne⟩ := mem_rest.mp m
  have different : v.1 ≠ z.1 := by
    intro eq
    have one := (mem_ports.mp mv).2
    have two := (mem_ports.mp (origin_through M s a.1)).2
    exact ne (Prod.ext eq (one.symm.trans (eq ▸ two)))
  obtain ⟨e,x⟩ := v
  obtain ⟨d,y⟩ := z
  obtain ⟨he,hx⟩ := mem_ports.mp mv
  change read e _ = x at hx
  subst x
  obtain ⟨hd,size,_⟩ := a
  apply bounds (z := (d,y)) hk hm hi
  all_goals
    cases path <;> simp [edges,three,six] at he hd <;>
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> try exact (different rfl).elim
    all_goals
      simp [Rotation.read,col,origin,offset,midpoint,anchorEdge,xEdge,yEdge,leafEdge,first,
        middle,last,abs_eq_max_neg] at size ⊢ <;> omega

theorem candidate_free (hk : 100000 ≤ K) (hm : 100*K ≤ M) (a : z ∈ tags path M)
    (seed : s ∈ seeds path M K z) (m : v ∈ rest path z (origin path M z s)) :
    Free path M K z.2 v := by
  obtain ⟨lo,hi,_⟩ := mem_seeds.mp seed
  exact origin_free hk hm (mem_tags.mp a) lo hi m

#print axioms candidate_free

end Cut.MixRepair
