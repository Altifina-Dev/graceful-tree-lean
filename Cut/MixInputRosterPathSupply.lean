import Cut.MixInputRosterPathFinite
import Cut.MixPlaceInstances

/-!
When the number of leaf parents is negligible, both leaves
and internal vertices of the long runs supply a fixed fraction
of the order. The separator is chosen after all rate parameters,
including the allowed number of omissions.
-/

namespace Cut.MixInput
open MixSupply MixOpen Finset Filter
open scoped Classical
noncomputable section

universe v

theorem path_scales {T : Family.{v}} (x : Mixed T) (y : Paths T)
    {c L a z t m : ℕ} (cp : 0 < c) (large : 1024 ≤ L)
    (even : 2 ∣ L) (space : c ≤ L) (cheap : rosterCost 0 c z 100 ≤ a) :
    ∃ k : ℕ → ℕ, ∀ᶠ i in U,
      60*supplierGap L c*L^3 ≤ k i ∧
      ∃ H p, PathSites (T i) L (k i) H p ∧ (T i).leaf.card ≤ 3*(T i).stock (k i) ∧
        RosterScale (T i).size H.card L L 3 0 c z 100 a t m := by
  obtain ⟨k,g,start⟩ := path_start x y (show 0 < L by omega)
  have sites := (((y.sites.mul 6).add (x.grows.const 2)) (needSites a L c t))
  refine ⟨k,?_⟩
  refine (((g (60*supplierGap L c*L^3)).and start).and
    ((x.grows (needSize a L c 3 0 m)).and sites)).mono ?_
  rintro i ⟨⟨low,H,p,h,stock⟩,high,few⟩
  exact ⟨low,H,p,h,stock,roster_scale large even space cp (by decide) cheap high
    ((Nat.mul_le_mul_left _ h.few).trans few.le)⟩

theorem paths_of (realize : PathLayouts.{v}) (T : Family.{v}) (x : Mixed T) (y : Paths T) :
    Solved T := by
  obtain ⟨B,bp,many⟩ := (x.leaves.min (y.mobile x)).portion x.grows 100
  obtain ⟨c,cp,next⟩ := MixPlace.instances.{v} (2*B) 8 3
  obtain ⟨z,_,place⟩ := next 0
  let L := 2*(1024+c)
  let a := rosterCost 0 c z 100 + B*100
  obtain ⟨t,_,last⟩ := place L (rosterFactor L (6*a))
  let K := 32*c+B
  obtain ⟨m,_,finish⟩ := last K
  have large : 1024 ≤ L := by unfold L; omega
  have even : 2 ∣ L := dvd_mul_right _ _
  have space : c ≤ L := by unfold L; omega
  have cheap : rosterCost 0 c z 100 ≤ a := Nat.le_add_right _ _
  obtain ⟨k,scale⟩ := path_scales (t := t) (m := m) x y cp large even space cheap
  refine ((many.and (y.slack x.grows (show 32*c ≤ K from Nat.le_add_right _ _))).and
    scale).mono ?_
  rintro i ⟨⟨⟨sup,room⟩,bound⟩,low,H,p,sites,stock,rates⟩
  exact path_instance realize finish bp (Nat.le_add_left _ _) (by unfold K; omega)
    rates bound sup room low sites stock

#print axioms path_scales
#print axioms paths_of

end
end Cut.MixInput
