import Cut.MixRepairRange

/-!
Physical row checks. Distinct absolute lengths exclude every signed
length equal to the gap, including the middle one. A leaf anchor
also asks for its own value on the length list.
-/

namespace Cut.MixRepair
open Rotation MixMark List

def Separate (path : Bool) (xs : List Asset) :=
  xs.Pairwise (fun a b => Disjoint (claim path a) (claim path b))

variable {path : Bool} {M K s : ℤ} {z v : Port} {f : Pot} {u : Row} {xs ys : List Asset}

theorem Separate.perm (h : Separate path xs) (p : xs.Perm ys) : Separate path ys :=
  (p.pairwise_iff (fun a => a.symm)).mp h

theorem Separate.compatible {ts : List Port} (h : Separate path (ts.map (actual path M))) :
    Dict.Compatible ts.toFinset (system path M K).target := by
  intro a ha b hb ne
  unfold Separate at h
  rw [pairwise_map] at h
  have h₁ := mem_toFinset.mp ha
  have h₂ := mem_toFinset.mp hb
  induction ts with
  | nil => contradiction
  | cons c ts ih =>
    obtain ⟨hc,gt⟩ := pairwise_cons.mp h
    rcases mem_cons.mp h₁ with rfl|u <;> rcases mem_cons.mp h₂ with rfl|v
    · contradiction
    · exact hc _ v
    · exact (hc _ u).symm
    · exact ih gt (mem_toFinset.mpr u) (mem_toFinset.mpr v) u v

theorem Apart.separate (a : Apart path u) : Separate path (u.assets path) := by
  cases path <;> simp [Separate,Row.assets,claim,Apart,Finset.disjoint_left] at a ⊢ <;>
    aesop

theorem Apart.valid (a : Apart path u) (gap : path = true → u.a ≠ u.b)
    (allowed : ∀ b ∈ u.assets path, b.Allowed path M) : u.Valid path M := by
  refine ⟨allowed,?_,?_⟩ <;>
    cases path <;>
    simp [Row.assets,Asset.labels,Asset.lengths,Apart,abs_eq_max_neg] at a gap ⊢ <;> omega

theorem Apart.fee (a : Apart path (realize path M f)) (m : v ∈ ports path f)
    (fee : v.1 ∈ lengths path) :
    signedCenter M v.1+v.2 ≠ 0 ∧ (path = true → signedCenter M v.1+v.2 ≠ gap M) := by
  obtain ⟨e,x⟩ := v
  obtain ⟨_,eq⟩ := mem_ports.mp m
  change read e f = x at eq
  subst x
  cases path <;> simp [lengths] at fee <;>
    rcases fee with rfl|rfl|rfl <;>
    simp [Apart,realize,gap,signedCenter,first,middle,last,Rotation.read,col,abs_eq_max_neg] at a ⊢ <;>
      omega

theorem suitable (hk : 100000 ≤ K) (hm : 100*K ≤ M) (a : z ∈ tags path M)
    (seed : s ∈ seeds path M K z) :
    Suitable path K (Good path M) z (origin path M z s) := by
  refine ⟨origin_through M s (mem_tags.mp a).1,?_⟩
  intro v hv
  have free := candidate_free hk hm a seed hv
  have m := (mem_rest.mp hv).1
  have apart := (mem_seeds.mp seed).2.2
  have sm := free.range
  refine ⟨⟨(mem_ports.mp m).1,by omega,?_,apart.fee m⟩,free.shrink⟩
  intro hp he
  have := free.anchor hp he
  omega

theorem candidate_valid (hk : 100000 ≤ K) (hm : 100*K ≤ M) (a : z ∈ tags path M)
    (seed : s ∈ seeds path M K z) : (candidate path M z s).Valid path M := by
  have h : 10000 ≤ M := by omega
  apply (mem_seeds.mp seed).2.2.valid
  · intro hp
    subst path
    have := gap_neg h
    simp [candidate,realize,gap] at this ⊢
    omega
  · intro b hb
    rcases mem_cons.mp ((candidate_assets M s (mem_tags.mp a).1).subset hb) with rfl|m
    · exact (mem_tags.mp a).2.2.2.1
    obtain ⟨v,hv,rfl⟩ := mem_map.mp m
    exact ((suitable hk hm a seed).2 _ hv).1.allowed h

#print axioms candidate_valid
#print axioms Separate.compatible

end Cut.MixRepair
